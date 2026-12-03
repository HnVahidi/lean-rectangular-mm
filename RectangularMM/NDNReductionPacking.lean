module

public import RectangularMM.NDNReductionOracle
public import RectangularMM.ScheduledProtocol
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.Ring
public import RectangularMM.BlockPadding

@[expose] public section

/-! # Padded triple packing for the NDN-to-square reduction

The square side has index type Fin t × Fin d. Its t³ blocks of partial
products are packed into the original n-processor NDN oracle. Unused oracle
rows and columns contain locally known zeros. Real input replicas and needed
diagonal outputs have explicit finite packet labels and proved load bounds.
-/

open scoped BigOperators

namespace RectangularMM.NDNReduction.Packing

abbrev Row (t d : ℕ) := Fin t × Fin d
abbrev Triple (t : ℕ) := Fin t × Fin t × Fin t
abbrev Packed (t d : ℕ) := Triple t × Fin d
abbrev Input (t d : ℕ) := (Packed t d × Fin d) ⊕ (Fin d × Packed t d)
abbrev Original (t d : ℕ) := (Row t d × Row t d) ⊕ (Row t d × Row t d)
abbrev Slot (n d : ℕ) := (Fin n × Fin d) ⊕ (Fin d × Fin n)
abbrev Partial (t d : ℕ) := Triple t × (Fin d × Fin d)

instance inputDecidableEq (t d : ℕ) : DecidableEq (Input t d) :=
  @instDecidableEqSum (Packed t d × Fin d) (Fin d × Packed t d) inferInstance inferInstance

theorem packed_card (t d : ℕ) : Fintype.card (Packed t d) = t ^ 3 * d := by
  simp only [Packed, Triple, Fintype.card_prod, Fintype.card_fin]
  ring

noncomputable def embed {n t d : ℕ} (hpack : t ^ 3 * d ≤ n) (x : Packed t d) : Fin n :=
  Fin.castLE (by simpa only [packed_card] using hpack) (Fintype.equivFin (Packed t d) x)

theorem embed_injective {n t d : ℕ} (hpack : t ^ 3 * d ≤ n) : Function.Injective (embed hpack) := by
  intro x y hxy
  apply (Fintype.equivFin (Packed t d)).injective
  exact Fin.ext (congrArg (fun i : Fin n => i.val) hxy)

noncomputable def left {n t d : ℕ} {S : Type*} [Semiring S]
    (hpack : t ^ 3 * d ≤ n) (A : Matrix (Row t d) (Row t d) S) :
    Matrix (Fin n) (Fin d) S := fun i k =>
  Function.extend (embed hpack) (fun x => packedLeft (R := Fin t) A x k) (fun _ => 0) i

noncomputable def right {n t d : ℕ} {S : Type*} [Semiring S]
    (hpack : t ^ 3 * d ≤ n) (B : Matrix (Row t d) (Row t d) S) :
    Matrix (Fin d) (Fin n) S := fun k j =>
  Function.extend (embed hpack) (fun x => packedRight (P := Fin t) B k x) (fun _ => 0) j

@[simp] theorem left_at {n t d : ℕ} {S : Type*} [Semiring S]
    (hpack : t ^ 3 * d ≤ n) (A : Matrix (Row t d) (Row t d) S) (x : Packed t d) (k : Fin d) :
    left hpack A (embed hpack x) k = packedLeft (R := Fin t) A x k :=
  (embed_injective hpack).extend_apply _ _ x

@[simp] theorem right_at {n t d : ℕ} {S : Type*} [Semiring S]
    (hpack : t ^ 3 * d ≤ n) (B : Matrix (Row t d) (Row t d) S) (x : Packed t d) (k : Fin d) :
    right hpack B k (embed hpack x) = packedRight (P := Fin t) B k x :=
  (embed_injective hpack).extend_apply _ _ x

theorem left_outside {n t d : ℕ} {S : Type*} [Semiring S]
    (hpack : t ^ 3 * d ≤ n) (A : Matrix (Row t d) (Row t d) S) (i : Fin n) (k : Fin d)
    (h : ¬∃ x, embed hpack x = i) : left hpack A i k = 0 :=
  Function.extend_apply' _ _ i h

theorem right_outside {n t d : ℕ} {S : Type*} [Semiring S]
    (hpack : t ^ 3 * d ≤ n) (B : Matrix (Row t d) (Row t d) S) (j : Fin n) (k : Fin d)
    (h : ¬∃ x, embed hpack x = j) : right hpack B k j = 0 :=
  Function.extend_apply' _ _ j h

theorem reconstruction {n t d : ℕ} {S : Type*} [Semiring S]
    (hpack : t ^ 3 * d ≤ n) (A B : Matrix (Row t d) (Row t d) S) (i j : Row t d) :
    (A * B) i j = ∑ q : Fin t, (left hpack A * right hpack B)
      (embed hpack ((i.1, q, j.1), i.2)) (embed hpack ((i.1, q, j.1), j.2)) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, left_at, right_at, packedLeft, packedRight]

def coordinate {t d : ℕ} : Input t d → Original t d
  | .inl ((triple, u), k) => .inl ((triple.1, u), (triple.2.1, k))
  | .inr (k, (triple, v)) => .inr ((triple.2.1, k), (triple.2.2, v))

def replica {t d : ℕ} : Input t d → Fin t
  | .inl ((triple, _), _) => triple.2.2
  | .inr (_, (triple, _)) => triple.1

theorem coordinate_replica_injective (t d : ℕ) :
    Function.Injective (fun p : Input t d => (coordinate p, replica p)) := by
  intro x y hxy
  have hc := congrArg Prod.fst hxy
  have hr := congrArg Prod.snd hxy
  rcases x with ⟨⟨⟨p, q, r⟩, u⟩, k⟩ | ⟨k, ⟨⟨p, q, r⟩, v⟩⟩ <;>
    rcases y with ⟨⟨⟨p', q', r'⟩, u'⟩, k'⟩ | ⟨k', ⟨⟨p', q', r'⟩, v'⟩⟩
  · rcases Prod.mk.inj (Sum.inl.inj hc) with ⟨hpu, hqk⟩
    rcases Prod.mk.inj hpu with ⟨hp, hu⟩
    rcases Prod.mk.inj hqk with ⟨hq, hk⟩
    change r = r' at hr
    dsimp only at hp hq
    subst p'; subst q'; subst r'; subst u'; subst k'
    rfl
  · cases hc
  · cases hc
  · rcases Prod.mk.inj (Sum.inr.inj hc) with ⟨hqk, hrv⟩
    rcases Prod.mk.inj hqk with ⟨hq, hk⟩
    rcases Prod.mk.inj hrv with ⟨hr', hv⟩
    change p = p' at hr
    dsimp only at hq hr'
    subst p'; subst q'; subst r'; subst k'; subst v'
    rfl

theorem fiber_load_by_replicas {Packet Index Rep Node : Type*}
    [Fintype Packet] [Fintype Index] [Fintype Rep] [DecidableEq Node]
    (coordinate : Packet → Index) (replica : Packet → Rep)
    (hinjective : Function.Injective (fun p => (coordinate p, replica p)))
    (owner : Index → Node) (node : Node) :
    (Finset.univ.filter (fun p : Packet => owner (coordinate p) = node)).card ≤
      Fintype.card Rep * (Finset.univ.filter (fun i : Index => owner i = node)).card := by
  classical
  let fiber := Finset.univ.filter (fun p : Packet => owner (coordinate p) = node)
  let owned := Finset.univ.filter (fun i : Index => owner i = node)
  let code : fiber → owned × Rep := fun p =>
    (⟨coordinate p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp p.property).2⟩⟩,
      replica p)
  have hi : Function.Injective code := by
    intro x y hxy
    apply Subtype.ext
    have hc : coordinate x.val = coordinate y.val :=
      congrArg (fun p : owned × Rep => p.1.val) hxy
    have hr : replica x.val = replica y.val := congrArg (fun p : owned × Rep => p.2) hxy
    exact hinjective (Prod.ext hc hr)
  simpa only [Fintype.card_coe, Fintype.card_prod, Nat.mul_comm] using
    Fintype.card_le_of_injective code hi

def originalOwner {n t d : ℕ} (ownerA ownerB : Row t d → Row t d → Fin n) : Original t d → Fin n
  | .inl (i, k) => ownerA i k
  | .inr (k, j) => ownerB k j

def inputSource {n t d : ℕ} (ownerA ownerB : Row t d → Row t d → Fin n) (p : Input t d) : Fin n :=
  originalOwner ownerA ownerB (coordinate p)

theorem input_source_load {n t d κ : ℕ} (ownerA ownerB : Row t d → Row t d → Fin n)
    (hA : ∀ node, (Finset.univ.filter
      (fun ik : Row t d × Row t d => ownerA ik.1 ik.2 = node)).card ≤ κ * d)
    (hB : ∀ node, (Finset.univ.filter
      (fun kj : Row t d × Row t d => ownerB kj.1 kj.2 = node)).card ≤ κ * d)
    (node : Fin n) :
    (Finset.univ.filter (fun p : Input t d => inputSource ownerA ownerB p = node)).card ≤
      2 * κ * t * d := by
  classical
  have hcount :
      (Finset.univ.filter (fun p : Original t d => originalOwner ownerA ownerB p = node)).card =
      (Finset.univ.filter (fun ik : Row t d × Row t d => ownerA ik.1 ik.2 = node)).card +
      (Finset.univ.filter (fun kj : Row t d × Row t d => ownerB kj.1 kj.2 = node)).card := by
    calc
      _ = ∑ p : Original t d, if originalOwner ownerA ownerB p = node then (1 : ℕ) else 0 := by simp
      _ = (∑ ik : Row t d × Row t d, if ownerA ik.1 ik.2 = node then (1 : ℕ) else 0) +
          ∑ kj : Row t d × Row t d, if ownerB kj.1 kj.2 = node then (1 : ℕ) else 0 := by
        simp only [Fintype.sum_sum_type, originalOwner]
        rfl
      _ = _ := by simp
  have htotal : (Finset.univ.filter
      (fun p : Original t d => originalOwner ownerA ownerB p = node)).card ≤ 2 * κ * d := by
    have ha := hA node
    have hb := hB node
    nlinarith only [hcount, ha, hb]
  have hf := fiber_load_by_replicas coordinate replica (coordinate_replica_injective t d)
    (originalOwner ownerA ownerB) node
  simp only [Fintype.card_fin] at hf
  change (Finset.univ.filter (fun p : Input t d => inputSource ownerA ownerB p = node)).card ≤
    t * (Finset.univ.filter (fun p : Original t d => originalOwner ownerA ownerB p = node)).card at hf
  have h := Nat.mul_le_mul_left t htotal
  change (Finset.univ.filter (fun p : Input t d => inputSource ownerA ownerB p = node)).card ≤ _
  nlinarith only [hf, h]

noncomputable def inputIndex {n t d : ℕ} (hpack : t ^ 3 * d ≤ n) : Input t d → Slot n d
  | .inl (x, k) => .inl (embed hpack x, k)
  | .inr (k, x) => .inr (k, embed hpack x)

theorem inputIndex_injective {n t d : ℕ} (hpack : t ^ 3 * d ≤ n) :
    Function.Injective (inputIndex hpack) := by
  intro x y hxy
  rcases x with ⟨x, k⟩ | ⟨k, x⟩ <;> rcases y with ⟨y, k'⟩ | ⟨k', y⟩
  · rcases Prod.mk.inj (Sum.inl.inj hxy) with ⟨he, hk⟩
    have h := embed_injective hpack he
    subst y; subst k'
    rfl
  · cases hxy
  · cases hxy
  · rcases Prod.mk.inj (Sum.inr.inj hxy) with ⟨hk, he⟩
    have h := embed_injective hpack he
    subst y; subst k'
    rfl

def slotOwner {n d : ℕ} (ownerA : Fin n → Fin d → Fin n)
    (ownerB : Fin d → Fin n → Fin n) : Slot n d → Fin n
  | .inl (i, k) => ownerA i k
  | .inr (k, j) => ownerB k j

noncomputable def inputDestination {n t d : ℕ} (hpack : t ^ 3 * d ≤ n)
    (ownerA : Fin n → Fin d → Fin n) (ownerB : Fin d → Fin n → Fin n) (p : Input t d) : Fin n :=
  slotOwner ownerA ownerB (inputIndex hpack p)

theorem input_destination_load {n t d κ : ℕ} (hpack : t ^ 3 * d ≤ n)
    (ownerA : Fin n → Fin d → Fin n) (ownerB : Fin d → Fin n → Fin n)
    (hA : ∀ node, (knownA ownerA node).card ≤ κ * d)
    (hB : ∀ node, (knownB ownerB node).card ≤ κ * d) (node : Fin n) :
    (Finset.univ.filter (fun p : Input t d => inputDestination hpack ownerA ownerB p = node)).card ≤
      2 * κ * d := by
  classical
  have hf := fiber_load_by_replicas (inputIndex hpack) (fun _ => ())
    (fun _ _ h => inputIndex_injective hpack (congrArg Prod.fst h)) (slotOwner ownerA ownerB) node
  have hcount : (Finset.univ.filter (fun p : Slot n d => slotOwner ownerA ownerB p = node)).card =
      (knownA ownerA node).card + (knownB ownerB node).card := by
    calc
      _ = ∑ p : Slot n d, if slotOwner ownerA ownerB p = node then (1 : ℕ) else 0 := by simp
      _ = (∑ ik : Fin n × Fin d, if ownerA ik.1 ik.2 = node then (1 : ℕ) else 0) +
          ∑ kj : Fin d × Fin n, if ownerB kj.1 kj.2 = node then (1 : ℕ) else 0 := by
        simp only [Fintype.sum_sum_type, slotOwner]
        rfl
      _ = _ := by simp [knownA, knownB]
  simp only [Fintype.card_unit, Nat.one_mul] at hf
  change (Finset.univ.filter (fun p : Input t d => inputDestination hpack ownerA ownerB p = node)).card ≤
    (Finset.univ.filter (fun p : Slot n d => slotOwner ownerA ownerB p = node)).card at hf
  have ha := hA node
  have hb := hB node
  change (Finset.univ.filter (fun p : Input t d => inputDestination hpack ownerA ownerB p = node)).card ≤ _
  nlinarith only [hf, hcount, ha, hb]

def inputValue {t d : ℕ} {S : Type*} [Semiring S]
    (A B : Matrix (Row t d) (Row t d) S) : Input t d → S
  | .inl (x, k) => packedLeft (R := Fin t) A x k
  | .inr (k, x) => packedRight (P := Fin t) B k x

noncomputable def partialRow {n t d : ℕ} (hpack : t ^ 3 * d ≤ n) (p : Partial t d) : Fin n :=
  embed hpack (p.1, p.2.1)
noncomputable def partialColumn {n t d : ℕ} (hpack : t ^ 3 * d ≤ n) (p : Partial t d) : Fin n :=
  embed hpack (p.1, p.2.2)

theorem partial_row_injective {n t d : ℕ} (hpack : t ^ 3 * d ≤ n) :
    Function.Injective (fun p : Partial t d => (partialRow hpack p, p.2.2)) := by
  rintro ⟨triple, u, v⟩ ⟨triple', u', v'⟩ h
  have he := embed_injective hpack (congrArg Prod.fst h)
  rcases Prod.mk.inj he with ⟨ht, hu⟩
  have hv := congrArg Prod.snd h
  dsimp only at ht hu hv
  subst triple'; subst u'; subst v'
  rfl

theorem partial_pair_injective {n t d : ℕ} (hpack : t ^ 3 * d ≤ n) :
    Function.Injective (fun p : Partial t d => (partialRow hpack p, partialColumn hpack p)) := by
  intro x y h
  have hc := embed_injective hpack (congrArg Prod.snd h)
  have hr : partialRow hpack x = partialRow hpack y :=
    congrArg (fun p : Fin n × Fin n => p.1) h
  have hv : x.2.2 = y.2.2 := congrArg (fun p : Packed t d => p.2) hc
  exact partial_row_injective hpack (Prod.ext hr hv)

noncomputable def partialSource {n t d : ℕ} (hpack : t ^ 3 * d ≤ n)
    (owner : Fin n → Fin n → Fin n) (p : Partial t d) : Fin n :=
  owner (partialRow hpack p) (partialColumn hpack p)

noncomputable def rowPackets {n t d : ℕ} (hpack : t ^ 3 * d ≤ n)
    (owner : Fin n → Fin n → Fin n) (node row : Fin n) : Finset (Partial t d) :=
  Finset.univ.filter (fun p => partialRow hpack p = row ∧ partialSource hpack owner p = node)

noncomputable def neighbors {n t d : ℕ} (hpack : t ^ 3 * d ≤ n)
    (owner : Fin n → Fin n → Fin n) (node row : Fin n) : Finset (Fin n) :=
  (rowPackets hpack owner node row).image (partialColumn hpack)

theorem neighbors_degree {n t d : ℕ} (hpack : t ^ 3 * d ≤ n)
    (owner : Fin n → Fin n → Fin n) (node row : Fin n) :
    (neighbors hpack owner node row).card ≤ d := by
  classical
  let fiber := Finset.univ.filter (fun p : Partial t d => partialRow hpack p = row)
  let code : fiber → Fin d := fun p => p.val.2.2
  have hi : Function.Injective code := by
    intro x y hxy
    apply Subtype.ext
    exact partial_row_injective hpack (Prod.ext
      ((Finset.mem_filter.mp x.property).2.trans (Finset.mem_filter.mp y.property).2.symm) hxy)
  have hf : fiber.card ≤ d := by
    simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective code hi
  apply Finset.card_image_le.trans
  apply (Finset.card_le_card (show rowPackets hpack owner node row ⊆ fiber from ?_)).trans hf
  intro p hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩

theorem neighbors_owned {n t d : ℕ} (hpack : t ^ 3 * d ≤ n)
    (owner : Fin n → Fin n → Fin n) (node row column : Fin n)
    (h : column ∈ neighbors hpack owner node row) : owner row column = node := by
  obtain ⟨p, hp, he⟩ := Finset.mem_image.mp h
  have hr := (Finset.mem_filter.mp hp).2.1
  have ho := (Finset.mem_filter.mp hp).2.2
  simpa only [partialSource, hr, he] using ho

theorem neighbors_mass {n t d : ℕ} (hpack : t ^ 3 * d ≤ n)
    (owner : Fin n → Fin n → Fin n) (node : Fin n) :
    (∑ i, (neighbors hpack owner node i).card) =
      (Finset.univ.filter (fun p : Partial t d => partialSource hpack owner p = node)).card := by
  classical
  let owned := Finset.univ.filter (fun p : Partial t d => partialSource hpack owner p = node)
  have hrow (i : Fin n) : (neighbors hpack owner node i).card =
      (owned.filter (fun p => partialRow hpack p = i)).card := by
    have hi : Set.InjOn (partialColumn hpack) (rowPackets hpack owner node i) := by
      intro x hx y hy hxy
      apply partial_pair_injective hpack
      exact Prod.ext ((Finset.mem_filter.mp hx).2.1.trans (Finset.mem_filter.mp hy).2.1.symm) hxy
    rw [neighbors, Finset.card_image_of_injOn hi]
    congr 1
    ext p
    simp [owned, rowPackets, and_comm]
  calc
    _ = ∑ i : Fin n, (owned.filter (fun p => partialRow hpack p = i)).card :=
      Finset.sum_congr rfl (fun i _ => hrow i)
    _ = owned.card := by
      simpa using Finset.sum_card_fiberwise_eq_card_filter owned Finset.univ (partialRow hpack)

theorem partial_source_load {n t d time κ : ℕ} {S State Payload : Type*}
    [Semiring S] [Fintype S] [Fintype Payload]
    (oracle : Oracle n d time κ S State Payload) (hpack : t ^ 3 * d ≤ n)
    (hn : 1 < n) (hd : 0 < d) (a b C : ℕ) (ha : 0 < a) (hb : 0 < b)
    (halphabet : n ^ a ≤ Fintype.card S ^ b)
    (hobservation : 1 + n * Fintype.card Payload ≤ n ^ C) (node : Fin n) :
    (Finset.univ.filter (fun p : Partial t d => partialSource hpack oracle.ownerC p = node)).card ≤
      2 * b * C * time + 2 * a * κ * d := by
  have h := oracle.marked_output_bound hn hd a b C ha hb halphabet hobservation node
    (neighbors hpack oracle.ownerC node) (neighbors_degree hpack oracle.ownerC node)
    (neighbors_owned hpack oracle.ownerC node)
  rw [neighbors_mass] at h
  have hmul := Nat.mul_le_mul_right
    (Finset.univ.filter (fun p : Partial t d => partialSource hpack oracle.ownerC p = node)).card
    (show 1 ≤ a by omega)
  nlinarith only [h, hmul]

def outputCoordinate {t d : ℕ} (p : Partial t d) : Row t d × Row t d :=
  ((p.1.1, p.2.1), (p.1.2.2, p.2.2))

theorem output_coordinate_injective (t d : ℕ) :
    Function.Injective (fun p : Partial t d => (outputCoordinate p, p.1.2.1)) := by
  rintro ⟨⟨p, q, r⟩, u, v⟩ ⟨⟨p', q', r'⟩, u', v'⟩ h
  have hc := congrArg Prod.fst h
  have hq := congrArg Prod.snd h
  rcases Prod.mk.inj hc with ⟨hpu, hrv⟩
  rcases Prod.mk.inj hpu with ⟨hp, hu⟩
  rcases Prod.mk.inj hrv with ⟨hr, hv⟩
  dsimp only at hp hq hr hu hv
  subst p'; subst q'; subst r'; subst u'; subst v'
  rfl

def partialDestination {n t d : ℕ} (owner : Row t d → Row t d → Fin n) (p : Partial t d) : Fin n :=
  owner (outputCoordinate p).1 (outputCoordinate p).2

theorem partial_destination_load {n t d : ℕ} (owner : Row t d → Row t d → Fin n)
    (howner : ∀ node, (Finset.univ.filter
      (fun ij : Row t d × Row t d => owner ij.1 ij.2 = node)).card ≤ d) (node : Fin n) :
    (Finset.univ.filter (fun p : Partial t d => partialDestination owner p = node)).card ≤ t * d := by
  have h := fiber_load_by_replicas outputCoordinate (fun p => p.1.2.1)
    (output_coordinate_injective t d) (fun ij => owner ij.1 ij.2) node
  simp only [Fintype.card_fin] at h
  exact h.trans (Nat.mul_le_mul_left t (howner node))

theorem input_card_le {n t d : ℕ} (hpack : t ^ 3 * d ≤ n) : Fintype.card (Input t d) ≤ 2 * n * d := by
  have h := Nat.mul_le_mul_right (2 * d) hpack
  simp only [Input, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  nlinarith only [h]

theorem partial_card_le {n t d : ℕ} (hpack : t ^ 3 * d ≤ n) : Fintype.card (Partial t d) ≤ n * d := by
  have h := Nat.mul_le_mul_right d hpack
  simp only [Partial, Triple, Fintype.card_prod, Fintype.card_fin]
  nlinarith only [h]

/-- Public cyclic ownership gives the exact ceiling-average output balance. -/
noncomputable def balancedOwner {n t d : ℕ} (hn : 0 < n) (i j : Row t d) : Fin n :=
  ⟨(Fintype.equivFin (Row t d × Row t d) (i, j)).val % n, Nat.mod_lt _ hn⟩

theorem balancedOwner_load {n t d : ℕ} (hn : 0 < n) (ht : 0 < t) (hd : 0 < d)
    (node : Fin n) :
    (Finset.univ.filter (fun ij : Row t d × Row t d => balancedOwner hn ij.1 ij.2 = node)).card ≤
      BlockPadding.blockCount ((t * d) * (t * d)) n := by
  classical
  let M := (t * d) * (t * d)
  have hM : 0 < M := Nat.mul_pos (Nat.mul_pos ht hd) (Nat.mul_pos ht hd)
  have hcard : Fintype.card (Row t d × Row t d) = M := by simp [Row, M]
  let fiber := Finset.univ.filter
    (fun ij : Row t d × Row t d => balancedOwner hn ij.1 ij.2 = node)
  let code : fiber → Fin (BlockPadding.blockCount M n) := fun p =>
    ⟨(Fintype.equivFin (Row t d × Row t d) p.val).val / n, by
      apply (Nat.div_lt_iff_lt_mul hn).mpr
      have hp := (Fintype.equivFin (Row t d × Row t d) p.val).isLt
      exact hp.trans_le (hcard.le.trans (BlockPadding.cover_and_size M n hM hn).1)⟩
  have hinj : Function.Injective code := by
    intro x y hxy
    have hquot := congrArg (fun p : Fin (BlockPadding.blockCount M n) => p.val) hxy
    have hmod := congrArg (fun p : Fin n => p.val)
      ((Finset.mem_filter.mp x.property).2.trans (Finset.mem_filter.mp y.property).2.symm)
    apply Subtype.ext
    apply (Fintype.equivFin (Row t d × Row t d)).injective
    apply Fin.ext
    change _ % n = _ % n at hmod
    change _ / n = _ / n at hquot
    rw [← Nat.mod_add_div (Fintype.equivFin (Row t d × Row t d) x.val).val n,
      ← Nat.mod_add_div (Fintype.equivFin (Row t d × Row t d) y.val).val n]
    rw [hmod, hquot]
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective code hinj

theorem square_mass_le {n t d : ℕ} (ht : 0 < t) (hpack : t ^ 3 * d ≤ n) :
    (t * d) * (t * d) ≤ n * d := by
  have h := Nat.mul_le_mul_left (t * t * d * d) (show 1 ≤ t by omega)
  have hp := Nat.mul_le_mul_right d hpack
  nlinarith only [h, hp]

theorem balancedOwner_load_le_d {n t d : ℕ} (hn : 0 < n) (ht : 0 < t) (hd : 0 < d)
    (hpack : t ^ 3 * d ≤ n) (node : Fin n) :
    (Finset.univ.filter (fun ij : Row t d × Row t d => balancedOwner hn ij.1 ij.2 = node)).card ≤ d := by
  apply (balancedOwner_load hn ht hd node).trans
  have hm := square_mass_le ht hpack
  have hm' : (t * d) * (t * d) ≤ d * n := by simpa only [Nat.mul_comm] using hm
  have hpos : 0 < (t * d) * (t * d) := Nat.mul_pos (Nat.mul_pos ht hd) (Nat.mul_pos ht hd)
  have hsub : (t * d) * (t * d) - 1 < d * n := by omega
  have hdiv := (Nat.div_lt_iff_lt_mul hn).mpr hsub
  dsimp [BlockPadding.blockCount]
  omega

end RectangularMM.NDNReduction.Packing
