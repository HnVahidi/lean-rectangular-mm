module

public import RectangularMM.BlockPadding
public import RectangularMM.Simulation
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-! # Padded square groups and physical packet loads for DND multiplication
There are ceil(n/d) square groups with d virtual processors each. Quotient and
remainder place at most two virtual roles on each physical processor. All
ownership maps and packet identities are fixed before any matrix values.
-/

open scoped BigOperators

namespace RectangularMM.DNDUpperLayout

abbrev count (n d : ℕ) := BlockPadding.blockCount n d
abbrev Role (n d : ℕ) := Fin (count n d) × Fin d
abbrev AggregationRole (n d : ℕ) := Fin d × Fin (count n d)
abbrev SquarePacket (d : ℕ) := (Fin d × Fin d) ⊕ (Fin d × Fin d)
abbrev InputPacket (n d : ℕ) := (Fin d × Fin n) ⊕ (Fin n × Fin d)
abbrev RowPacket (n d : ℕ) := Fin (count n d) × (Fin d × Fin d)

theorem count_pos (n d : ℕ) : 0 < count n d := by simp [count, BlockPadding.blockCount]

theorem padded_size {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n) :
    count n d * d ≤ 2 * n := by
  have h := (BlockPadding.cover_and_size n d hn hd).2
  change count n d * d < n + d at h
  omega

def linear {n d : ℕ} (role : Role n d) : Fin (count n d * d) := finProdFinEquiv role

def placement {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n)
    (role : Role n d) : Fin n × Fin 2 :=
  (⟨(linear role).val % n, Nat.mod_lt _ hn⟩,
    ⟨(linear role).val / n, (Nat.div_lt_iff_lt_mul hn).mpr
      ((linear role).isLt.trans_le (by simpa [Nat.mul_comm] using padded_size hn hd hdn))⟩)

theorem placement_injective {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n) :
    Function.Injective (placement hn hd hdn) := by
  intro x y h
  have hm := congrArg (fun v : Fin n × Fin 2 => v.1.val) h
  have hq := congrArg (fun v : Fin n × Fin 2 => v.2.val) h
  change (linear x).val % n = (linear y).val % n at hm
  change (linear x).val / n = (linear y).val / n at hq
  apply finProdFinEquiv.injective
  apply Fin.ext
  change (linear x).val = (linear y).val
  have hx := Nat.mod_add_div (linear x).val n
  have hy := Nat.mod_add_div (linear y).val n
  rw [hm, hq] at hx
  omega

def host {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n) (role : Role n d) : Fin n :=
  (placement hn hd hdn role).1

theorem host_load {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n) (node : Fin n) :
    (Finset.univ.filter (fun role : Role n d => host hn hd hdn role = node)).card ≤ 2 := by
  exact Simulation.fiber_card_le_slots (placement hn hd hdn) (placement_injective hn hd hdn)
    (fun role => role) Function.injective_id node

def rootGroup (n d : ℕ) : Fin (count n d) := ⟨0, count_pos n d⟩

theorem root_host {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n) (i : Fin d) :
    host hn hd hdn (rootGroup n d, i) = Fin.castLE hdn i := by
  apply Fin.ext
  change ((linear (rootGroup n d, i)).val % n) = i.val
  simp [linear, finProdFinEquiv, rootGroup, Nat.mod_eq_of_lt (i.isLt.trans_le hdn)]

def aggregationPlacement {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n)
    (role : AggregationRole n d) : Fin n × Fin 2 := placement hn hd hdn (role.2, role.1)

theorem aggregationPlacement_injective {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n) :
    Function.Injective (aggregationPlacement hn hd hdn) := by
  intro x y h
  have hp := placement_injective hn hd hdn h
  exact Prod.ext (congrArg Prod.snd hp) (congrArg Prod.fst hp)

def innerPoint {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (i : Fin n) : Role n d :=
  finProdFinEquiv.symm (Fin.castLE (BlockPadding.cover_and_size n d hn hd).1 i)

theorem innerPoint_injective {n d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    Function.Injective (innerPoint (d := d) hn hd) := by
  intro i j h
  exact Fin.ext (congrArg (fun x : Fin (count n d * d) => x.val)
    (finProdFinEquiv.symm.injective h))

@[simp] theorem linear_innerPoint {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (i : Fin n) :
    (linear (innerPoint hn hd i)).val = i.val := by
  simp only [linear, innerPoint, Equiv.apply_symm_apply, Fin.val_castLE]

theorem innerPoint_linear {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (role : Role n d) (h : (linear role).val < n) :
    innerPoint hn hd ⟨(linear role).val, h⟩ = role := by
  apply finProdFinEquiv.injective
  simp only [innerPoint, Equiv.apply_symm_apply]
  exact Fin.ext rfl

/-- Uniform fiber bounds compose; no routing algorithm is inferred from them. -/
theorem fiber_comp_bound {A B P : Type*} [Fintype A] [Fintype B]
    [DecidableEq B] [DecidableEq P] (f : A → B) (g : B → P) (D s : ℕ)
    (hf : ∀ b, (Finset.univ.filter (fun a => f a = b)).card ≤ D)
    (hg : ∀ p, (Finset.univ.filter (fun b => g b = p)).card ≤ s) (p : P) :
    (Finset.univ.filter (fun a => g (f a) = p)).card ≤ s * D := by
  classical
  let fiber := Finset.univ.filter (fun b => g b = p)
  have heq : (∑ b ∈ fiber, (Finset.univ.filter (fun a => f a = b)).card) =
      (Finset.univ.filter (fun a => g (f a) = p)).card := by
    simpa only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] using
      Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset A) fiber f
  rw [← heq]
  calc
    _ ≤ ∑ _b ∈ fiber, D := Finset.sum_le_sum (fun b _ => hf b)
    _ = fiber.card * D := by simp
    _ ≤ s * D := Nat.mul_le_mul_right D (hg p)

theorem product_owner_load {G A N : Type*} [Fintype G] [Fintype A]
    [DecidableEq G] [DecidableEq N] (owner : A → N) (D : ℕ)
    (h : ∀ node, (Finset.univ.filter (fun a => owner a = node)).card ≤ D) (role : G × N) :
    (Finset.univ.filter (fun p : G × A => (p.1, owner p.2) = role)).card ≤ D := by
  classical
  apply (Finset.card_le_card_of_injOn (fun p : G × A => p.2) ?_ ?_).trans (h role.2)
  · intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.snd (Finset.mem_filter.mp hp).2⟩
  · intro p hp q hq heq
    apply Prod.ext
    · exact (congrArg Prod.fst (Finset.mem_filter.mp hp).2).trans
        (congrArg Prod.fst (Finset.mem_filter.mp hq).2).symm
    · exact heq

theorem projection_load {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] (a : A) :
    (Finset.univ.filter (fun p : A × B => p.1 = a)).card ≤ Fintype.card B := by
  classical
  have h := Finset.card_le_card_of_injOn (s := Finset.univ.filter (fun p : A × B => p.1 = a))
    (t := Finset.univ) (fun p => p.2) (fun _ _ => Finset.mem_univ _) (by
      intro p hp q hq heq
      exact Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) heq)
  simpa only [Finset.card_univ] using h

def inputSource {n d : ℕ} (ownerA : Fin d → Fin n → Fin n)
    (ownerB : Fin n → Fin d → Fin n) : InputPacket n d → Fin n :=
  Sum.elim (fun p => ownerA p.1 p.2) (fun p => ownerB p.1 p.2)

def squareOwner {d : ℕ} (ownerA ownerB : Fin d → Fin d → Fin d) : SquarePacket d → Fin d :=
  Sum.elim (fun p => ownerA p.1 p.2) (fun p => ownerB p.1 p.2)

theorem sum_owner_load {A B N : Type*} [Fintype A] [Fintype B] [DecidableEq N]
    (f : A → N) (g : B → N) (D : ℕ)
    (hf : ∀ node, (Finset.univ.filter (fun a => f a = node)).card ≤ D)
    (hg : ∀ node, (Finset.univ.filter (fun b => g b = node)).card ≤ D) (node : N) :
    (Finset.univ.filter (fun p : A ⊕ B => Sum.elim f g p = node)).card ≤ 2 * D := by
  classical
  have heq : (Finset.univ.filter (fun p : A ⊕ B => Sum.elim f g p = node)).card =
      (Finset.univ.filter (fun a => f a = node)).card +
      (Finset.univ.filter (fun b => g b = node)).card := by
    calc
      _ = ∑ p : A ⊕ B, if Sum.elim f g p = node then (1 : ℕ) else 0 := by simp
      _ = (∑ a : A, if f a = node then (1 : ℕ) else 0) +
          (∑ b : B, if g b = node then (1 : ℕ) else 0) := by
        rw [Fintype.sum_sum_type]
        rfl
      _ = _ := by simp
  rw [heq]
  have ha := hf node
  have hb := hg node
  omega

def inputCode {n d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    InputPacket n d → Fin (count n d) × SquarePacket d
  | .inl (i, k) => ((innerPoint hn hd k).1, .inl (i, (innerPoint hn hd k).2))
  | .inr (k, j) => ((innerPoint hn hd k).1, .inr ((innerPoint hn hd k).2, j))

theorem inputCode_injective {n d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    Function.Injective (inputCode hn hd) := by
  intro p q h
  have hg := congrArg Prod.fst h
  have hc := congrArg Prod.snd h
  rcases p with ⟨i, k⟩ | ⟨k, j⟩ <;> rcases q with ⟨i', k'⟩ | ⟨k', j'⟩
  · obtain ⟨hi, hoff⟩ := Prod.mk.inj (Sum.inl.inj hc)
    have hk := innerPoint_injective hn hd (Prod.ext hg hoff)
    subst i'; subst k'; rfl
  · cases hc
  · cases hc
  · obtain ⟨hoff, hj⟩ := Prod.mk.inj (Sum.inr.inj hc)
    have hk := innerPoint_injective hn hd (Prod.ext hg hoff)
    subst j'; subst k'; rfl

def inputDestination {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n)
    (ownerA ownerB : Fin d → Fin d → Fin d) (p : InputPacket n d) : Fin n :=
  host hn hd hdn ((inputCode hn hd p).1, squareOwner ownerA ownerB (inputCode hn hd p).2)

theorem input_destination_left {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n)
    (ownerA ownerB : Fin d → Fin d → Fin d) (g : Fin (count n d)) (i k : Fin d)
    (h : (linear (g, k)).val < n) :
    inputDestination hn hd hdn ownerA ownerB (.inl (i, ⟨(linear (g, k)).val, h⟩)) =
      host hn hd hdn (g, ownerA i k) := by
  simp only [inputDestination, inputCode, innerPoint_linear hn hd (g, k) h, squareOwner]
  rfl

theorem input_destination_right {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n)
    (ownerA ownerB : Fin d → Fin d → Fin d) (g : Fin (count n d)) (k j : Fin d)
    (h : (linear (g, k)).val < n) :
    inputDestination hn hd hdn ownerA ownerB (.inr (⟨(linear (g, k)).val, h⟩, j)) =
      host hn hd hdn (g, ownerB k j) := by
  simp only [inputDestination, inputCode, innerPoint_linear hn hd (g, k) h, squareOwner]
  rfl

theorem input_source_load {n d κ : ℕ} (ownerA : Fin d → Fin n → Fin n)
    (ownerB : Fin n → Fin d → Fin n)
    (hA : ∀ node, (Finset.univ.filter (fun p : Fin d × Fin n => ownerA p.1 p.2 = node)).card ≤ κ * d)
    (hB : ∀ node, (Finset.univ.filter (fun p : Fin n × Fin d => ownerB p.1 p.2 = node)).card ≤ κ * d)
    (node : Fin n) :
    (Finset.univ.filter (fun p : InputPacket n d => inputSource ownerA ownerB p = node)).card ≤ 2 * κ * d := by
  classical
  have h := sum_owner_load (fun p : Fin d × Fin n => ownerA p.1 p.2)
    (fun p : Fin n × Fin d => ownerB p.1 p.2) (κ * d) hA hB node
  convert h using 1
  · congr 1
  · simp only [Nat.mul_assoc]

theorem input_destination_load {n d κ : ℕ} (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n)
    (ownerA ownerB : Fin d → Fin d → Fin d)
    (hA : ∀ node, (Finset.univ.filter (fun p : Fin d × Fin d => ownerA p.1 p.2 = node)).card ≤ κ * d)
    (hB : ∀ node, (Finset.univ.filter (fun p : Fin d × Fin d => ownerB p.1 p.2 = node)).card ≤ κ * d)
    (node : Fin n) :
    (Finset.univ.filter (fun p : InputPacket n d => inputDestination hn hd hdn ownerA ownerB p = node)).card ≤
      4 * κ * d := by
  classical
  let own := squareOwner ownerA ownerB
  let full : Fin (count n d) × SquarePacket d → Role n d := fun p => (p.1, own p.2)
  have hown (v : Fin d) : (Finset.univ.filter (fun p : SquarePacket d => own p = v)).card ≤ 2 * (κ * d) := by
    simpa only [own, squareOwner] using sum_owner_load (fun p : Fin d × Fin d => ownerA p.1 p.2)
      (fun p : Fin d × Fin d => ownerB p.1 p.2) (κ * d) hA hB v
  have hfull := fiber_comp_bound full (host hn hd hdn) (2 * (κ * d)) 2
    (product_owner_load own (2 * (κ * d)) hown) (host_load hn hd hdn) node
  have hsub : (Finset.univ.filter (fun p : InputPacket n d => inputDestination hn hd hdn ownerA ownerB p = node)).card ≤
      (Finset.univ.filter (fun p => host hn hd hdn (full p) = node)).card := by
    apply Finset.card_le_card_of_injOn (inputCode hn hd)
    · intro p hp
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa only [inputDestination, full, own] using (Finset.mem_filter.mp hp).2
    · exact fun _ _ _ _ h => inputCode_injective hn hd h
  exact hsub.trans (by simpa only [← Nat.mul_assoc] using hfull)

def rowSource {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n)
    (owner : Fin d → Fin d → Fin d) (p : RowPacket n d) : Fin n :=
  host hn hd hdn (p.1, owner p.2.1 p.2.2)

def rowDestination {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n)
    (p : RowPacket n d) : Fin n := host hn hd hdn (p.1, p.2.1)

theorem row_source_load {n d κ : ℕ} (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n)
    (owner : Fin d → Fin d → Fin d)
    (howner : ∀ node, (Finset.univ.filter (fun p : Fin d × Fin d => owner p.1 p.2 = node)).card ≤ κ * d)
    (node : Fin n) :
    (Finset.univ.filter (fun p : RowPacket n d => rowSource hn hd hdn owner p = node)).card ≤ 2 * κ * d := by
  classical
  have h := fiber_comp_bound
    (fun p : RowPacket n d => (p.1, owner p.2.1 p.2.2)) (host hn hd hdn) (κ * d) 2
    (product_owner_load (fun p : Fin d × Fin d => owner p.1 p.2) (κ * d) howner) (host_load hn hd hdn) node
  convert h using 1
  · congr 1
  · simp only [Nat.mul_assoc]

theorem row_destination_load {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n) (node : Fin n) :
    (Finset.univ.filter (fun p : RowPacket n d => rowDestination hn hd hdn p = node)).card ≤ 2 * d := by
  exact fiber_comp_bound (fun p : RowPacket n d => (p.1, p.2.1)) (host hn hd hdn) d 2
    (product_owner_load Prod.fst d (fun v => by simpa using projection_load (B := Fin d) v))
    (host_load hn hd hdn) node

def leftSquare {n d : ℕ} {S : Type*} [Zero S] (A : Matrix (Fin d) (Fin n) S)
    (g : Fin (count n d)) : Matrix (Fin d) (Fin d) S :=
  fun i k => if h : (linear (g, k)).val < n then A i ⟨_, h⟩ else 0

def rightSquare {n d : ℕ} {S : Type*} [Zero S] (B : Matrix (Fin n) (Fin d) S)
    (g : Fin (count n d)) : Matrix (Fin d) (Fin d) S :=
  fun k j => if h : (linear (g, k)).val < n then B ⟨_, h⟩ j else 0

def partialProduct {n d : ℕ} {S : Type*} [Semiring S]
    (A : Matrix (Fin d) (Fin n) S) (B : Matrix (Fin n) (Fin d) S)
    (g : Fin (count n d)) : Matrix (Fin d) (Fin d) S := leftSquare A g * rightSquare B g

theorem sum_partial_products {n d : ℕ} {S : Type*} [Semiring S]
    (hn : 0 < n) (hd : 0 < d) (A : Matrix (Fin d) (Fin n) S)
    (B : Matrix (Fin n) (Fin d) S) (i j : Fin d) :
    ∑ g, partialProduct A B g i j = (A * B) i j := by
  classical
  let f : ℕ → S := fun k => if h : k < n then A i ⟨k, h⟩ * B ⟨k, h⟩ j else 0
  have hterm (p : Role n d) : leftSquare A p.1 i p.2 * rightSquare B p.1 p.2 j = f (linear p).val := by
    by_cases h : (linear p).val < n <;> simp [leftSquare, rightSquare, f, h]
  calc
    _ = ∑ p : Role n d, f (linear p).val := by
      simp only [partialProduct, Matrix.mul_apply, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro g _
      apply Finset.sum_congr rfl
      intro k _
      exact hterm (g, k)
    _ = ∑ k : Fin (count n d * d), f k.val :=
      Fintype.sum_equiv finProdFinEquiv _ _ (fun _ => rfl)
    _ = ∑ k ∈ Finset.range (count n d * d), f k := Fin.sum_univ_eq_sum_range f _
    _ = ∑ k ∈ Finset.range n, f k := by
      symm
      apply Finset.sum_subset (Finset.range_mono (BlockPadding.cover_and_size n d hn hd).1)
      intro k _ hk
      simp only [Finset.mem_range] at hk
      simp [f, hk]
    _ = ∑ k : Fin n, f k.val := (Fin.sum_univ_eq_sum_range f _).symm
    _ = (A * B) i j := by simp [Matrix.mul_apply, f]

end RectangularMM.DNDUpperLayout
