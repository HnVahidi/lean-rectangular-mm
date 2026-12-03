module

public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Init.Data.Nat.Sqrt.Lemmas

@[expose] public section

/-! Finite grid placement and labelled-packet loads for the NDN algorithm.
The grid has at most four blocks per physical processor, for every positive n.
No perfect-square assumption or extra processors are used. -/

open scoped BigOperators

namespace RectangularMM.NDNGrid

def side (n : ℕ) : ℕ := Nat.sqrt n + 1

theorem side_pos (n : ℕ) : 0 < side n := by simp [side]

theorem cover (n : ℕ) : n ≤ side n * side n := by
  have h := Nat.lt_succ_sqrt n
  simpa only [side, Nat.succ_eq_add_one] using h.le

theorem sqrt_pos {n : ℕ} (hn : 0 < n) : 0 < Nat.sqrt n := by
  by_contra h
  have hz : Nat.sqrt n = 0 := by omega
  have hlt := Nat.lt_succ_sqrt n
  rw [hz] at hlt
  omega

theorem side_le_twice_sqrt {n : ℕ} (hn : 0 < n) : side n ≤ 2 * Nat.sqrt n := by
  have h := sqrt_pos hn
  dsimp [side]
  omega

theorem side_square_le {n : ℕ} (hn : 0 < n) : side n * side n ≤ 4 * n := by
  have h := Nat.mul_self_le_mul_self (side_le_twice_sqrt hn)
  have hs := Nat.mul_le_mul_left 4 (Nat.sqrt_le n)
  nlinarith only [h, hs]

theorem side_le_twice_n {n : ℕ} (hn : 0 < n) : side n ≤ 2 * n := by
  have hs := sqrt_pos hn
  have hss : Nat.sqrt n ≤ Nat.sqrt n * Nat.sqrt n := by
    simpa using Nat.mul_le_mul_left (Nat.sqrt n) (show 1 ≤ Nat.sqrt n by omega)
  have hsn := hss.trans (Nat.sqrt_le n)
  dsimp [side]
  omega

/-- Quotient/remainder coordinates of an original matrix index in the grid. -/
def point {n : ℕ} (i : Fin n) : Fin (side n) × Fin (side n) :=
  finProdFinEquiv.symm (Fin.castLE (cover n) i)

theorem point_injective (n : ℕ) : Function.Injective (@point n) := by
  intro i j hij
  have h := finProdFinEquiv.symm.injective hij
  exact Fin.ext (congrArg (fun x : Fin (side n * side n) => x.val) h)

def rowIndex {n : ℕ} (i : Fin n) : Fin (side n) := (point i).1
def offset {n : ℕ} (i : Fin n) : Fin (side n) := (point i).2

theorem index_eq {n : ℕ} {i j : Fin n}
    (hrow : rowIndex i = rowIndex j) (hoff : offset i = offset j) : i = j :=
  point_injective n (Prod.ext hrow hoff)

def block {q : ℕ} (i j : Fin q) : Fin (q * q) := finProdFinEquiv (i, j)

theorem block_components {q : ℕ} {i j i' j' : Fin q}
    (h : block i j = block i' j') : i = i' ∧ j = j' :=
  Prod.mk.inj (finProdFinEquiv.injective h)

/-- Physical host of one grid block. -/
def host {n : ℕ} (hn : 0 < n) (b : Fin (side n * side n)) : Fin n :=
  ⟨b.val % n, Nat.mod_lt _ hn⟩

/-- A processor hosts at most four block bands. -/
def band {n : ℕ} (hn : 0 < n) (b : Fin (side n * side n)) : Fin 4 :=
  ⟨b.val / n, (Nat.div_lt_iff_lt_mul hn).mpr (b.isLt.trans_le (side_square_le hn))⟩

theorem block_eq_of_host_band {n : ℕ} (hn : 0 < n)
    {x y : Fin (side n * side n)}
    (hhost : host hn x = host hn y) (hband : band hn x = band hn y) : x = y := by
  have hm := congrArg Fin.val hhost
  have hq := congrArg Fin.val hband
  change x.val % n = y.val % n at hm
  change x.val / n = y.val / n at hq
  apply Fin.ext
  calc
    x.val = x.val % n + n * (x.val / n) := (Nat.mod_add_div _ _).symm
    _ = y.val % n + n * (y.val / n) := by rw [hm, hq]
    _ = y.val := Nat.mod_add_div _ _

def outputOwner {n : ℕ} (hn : 0 < n) (i j : Fin n) : Fin n :=
  host hn (block (rowIndex i) (rowIndex j))

theorem output_load {n : ℕ} (hn : 0 < n) (node : Fin n) :
    (Finset.univ.filter (fun ij : Fin n × Fin n =>
      outputOwner hn ij.1 ij.2 = node)).card ≤ 16 * n := by
  classical
  let fiber := Finset.univ.filter (fun ij : Fin n × Fin n =>
    outputOwner hn ij.1 ij.2 = node)
  let code : fiber → Fin 4 × (Fin (side n) × Fin (side n)) := fun x =>
    (band hn (block (rowIndex x.val.1) (rowIndex x.val.2)),
      (offset x.val.1, offset x.val.2))
  have hinj : Function.Injective code := by
    intro x y hxy
    have hh : host hn (block (rowIndex x.val.1) (rowIndex x.val.2)) =
        host hn (block (rowIndex y.val.1) (rowIndex y.val.2)) :=
      (Finset.mem_filter.mp x.property).2.trans (Finset.mem_filter.mp y.property).2.symm
    have hb := block_eq_of_host_band hn hh (congrArg Prod.fst hxy)
    have hc := block_components hb
    apply Subtype.ext
    exact Prod.ext (index_eq hc.1 (congrArg (fun z => z.2.1) hxy))
      (index_eq hc.2 (congrArg (fun z => z.2.2) hxy))
  have hcard : fiber.card ≤ 4 * (side n * side n) := by
    simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] using
      Fintype.card_le_of_injective code hinj
  have hs := Nat.mul_le_mul_left 4 (side_square_le hn)
  change fiber.card ≤ 16 * n
  nlinarith only [hcard, hs]

/-- One labelled copy for each block row or column needing an input entry. -/
abbrev Packet (n d : ℕ) :=
  ((Fin n × Fin d) × Fin (side n)) ⊕ ((Fin d × Fin n) × Fin (side n))

def source {n d : ℕ} (ownerA : Fin n → Fin d → Fin n)
    (ownerB : Fin d → Fin n → Fin n) : Packet n d → Fin n
  | .inl ((i, k), _) => ownerA i k
  | .inr ((k, j), _) => ownerB k j

def packetBlock {n d : ℕ} : Packet n d → Fin (side n * side n)
  | .inl ((i, _), column) => block (rowIndex i) column
  | .inr ((_, j), row) => block row (rowIndex j)

def destination {n d : ℕ} (hn : 0 < n) (p : Packet n d) : Fin n :=
  host hn (packetBlock p)

def packetCode {n d : ℕ} (hn : 0 < n) (p : Packet n d) :
    Fin 4 × ((Fin (side n) × Fin d) ⊕ (Fin d × Fin (side n))) :=
  (band hn (packetBlock p), match p with
    | .inl ((i, k), _) => .inl (offset i, k)
    | .inr ((k, j), _) => .inr (k, offset j))

theorem packet_eq_of_destination_code {n d : ℕ} (hn : 0 < n)
    {x y : Packet n d} (hdest : destination hn x = destination hn y)
    (hcode : packetCode hn x = packetCode hn y) : x = y := by
  have hb := block_eq_of_host_band hn hdest (congrArg Prod.fst hcode)
  have hc := congrArg Prod.snd hcode
  rcases x with ⟨⟨i, k⟩, col⟩ | ⟨⟨k, j⟩, row⟩ <;>
    rcases y with ⟨⟨i', k'⟩, col'⟩ | ⟨⟨k', j'⟩, row'⟩
  · rcases Prod.mk.inj (Sum.inl.inj hc) with ⟨hoff, hk⟩
    rcases block_components hb with ⟨hrow, hcol⟩
    have hi := index_eq hrow hoff
    subst i'
    subst k'
    subst col'
    rfl
  · cases hc
  · cases hc
  · rcases Prod.mk.inj (Sum.inr.inj hc) with ⟨hk, hoff⟩
    rcases block_components hb with ⟨hrow, hcol⟩
    have hj := index_eq hcol hoff
    subst j'
    subst k'
    subst row'
    rfl

theorem destination_load {n d : ℕ} (hn : 0 < n) (node : Fin n) :
    (Finset.univ.filter (fun p : Packet n d => destination hn p = node)).card ≤
      8 * d * side n := by
  classical
  let fiber := Finset.univ.filter (fun p : Packet n d => destination hn p = node)
  let code : fiber → Fin 4 × ((Fin (side n) × Fin d) ⊕
      (Fin d × Fin (side n))) := fun p => packetCode hn p
  have hinj : Function.Injective code := by
    intro x y hxy
    apply Subtype.ext
    exact packet_eq_of_destination_code hn
      ((Finset.mem_filter.mp x.property).2.trans (Finset.mem_filter.mp y.property).2.symm) hxy
  have hcard : fiber.card ≤ 4 * (side n * d + d * side n) := by
    simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_sum,
      Fintype.card_fin] using Fintype.card_le_of_injective code hinj
  change fiber.card ≤ 8 * d * side n
  nlinarith only [hcard]

theorem source_load {n d κ : ℕ}
    (ownerA : Fin n → Fin d → Fin n) (ownerB : Fin d → Fin n → Fin n)
    (hA : ∀ node, (Finset.univ.filter
      (fun ik : Fin n × Fin d => ownerA ik.1 ik.2 = node)).card ≤ κ * d)
    (hB : ∀ node, (Finset.univ.filter
      (fun kj : Fin d × Fin n => ownerB kj.1 kj.2 = node)).card ≤ κ * d)
    (node : Fin n) :
    (Finset.univ.filter (fun p : Packet n d => source ownerA ownerB p = node)).card ≤
      2 * κ * d * side n := by
  classical
  have hcount :
      (Finset.univ.filter (fun p : Packet n d => source ownerA ownerB p = node)).card =
      side n * (Finset.univ.filter (fun ik : Fin n × Fin d => ownerA ik.1 ik.2 = node)).card +
      side n * (Finset.univ.filter (fun kj : Fin d × Fin n => ownerB kj.1 kj.2 = node)).card := by
    calc
      _ = ∑ p : Packet n d, if source ownerA ownerB p = node then (1 : ℕ) else 0 := by simp
      _ = (∑ ik : Fin n × Fin d, ∑ _j : Fin (side n),
          if ownerA ik.1 ik.2 = node then (1 : ℕ) else 0) +
          ∑ kj : Fin d × Fin n, ∑ _i : Fin (side n),
          if ownerB kj.1 kj.2 = node then (1 : ℕ) else 0 := by
        simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, source]
        rfl
      _ = side n * (∑ ik : Fin n × Fin d,
          if ownerA ik.1 ik.2 = node then (1 : ℕ) else 0) +
          side n * (∑ kj : Fin d × Fin n,
          if ownerB kj.1 kj.2 = node then (1 : ℕ) else 0) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_id, ← Finset.mul_sum]
      _ = _ := by simp
  rw [hcount]
  have ha := Nat.mul_le_mul_left (side n) (hA node)
  have hb := Nat.mul_le_mul_left (side n) (hB node)
  nlinarith only [ha, hb]

theorem packet_card (n d : ℕ) : Fintype.card (Packet n d) = 2 * n * d * side n := by
  simp only [Packet, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

theorem packet_card_le {n d : ℕ} (hn : 0 < n) (hd : d ≤ n) :
    Fintype.card (Packet n d) ≤ 4 * n ^ 3 := by
  rw [packet_card]
  have hq := Nat.mul_le_mul_left (2 * n * d) (side_le_twice_n hn)
  have hd' := Nat.mul_le_mul_left (4 * n * n) hd
  nlinarith only [hq, hd']

end RectangularMM.NDNGrid
