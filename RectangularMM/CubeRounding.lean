module

public import RectangularMM.BlockPadding
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Integer parameters for the packed NDN reduction
The original oracle parameters n,d are unchanged. The largest feasible number
of d-by-d blocks gives a square side within a factor two of the real cube-root
choice. All processor and word-budget inequalities are explicit.
-/

namespace RectangularMM.CubeRounding

def feasible (n d : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter (fun t => 1 ≤ t ∧ t ^ 3 * d ≤ n)

def blocks (n d : ℕ) : ℕ :=
  if h : (feasible n d).Nonempty then (feasible n d).max' h else 0

def side (n d : ℕ) : ℕ := blocks n d * d

theorem feasible_nonempty {n d : ℕ} (hd : 0 < d) (hdn : d ≤ n) :
    (feasible n d).Nonempty := by
  refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
  simpa using hdn

theorem blocks_mem {n d : ℕ} (hd : 0 < d) (hdn : d ≤ n) :
    blocks n d ∈ feasible n d := by
  have h := feasible_nonempty hd hdn
  simp only [blocks, dite_eq_left h]
  exact Finset.max'_mem _ h

theorem blocks_pos {n d : ℕ} (hd : 0 < d) (hdn : d ≤ n) : 0 < blocks n d := by
  have h := (Finset.mem_filter.mp (blocks_mem hd hdn)).2.1
  omega

theorem pack {n d : ℕ} (hd : 0 < d) (hdn : d ≤ n) : blocks n d ^ 3 * d ≤ n :=
  (Finset.mem_filter.mp (blocks_mem hd hdn)).2.2

theorem maximal {n d : ℕ} (hd : 0 < d) (hdn : d ≤ n) :
    n < (blocks n d + 1) ^ 3 * d := by
  by_contra h
  have hcube : (blocks n d + 1) ^ 3 * d ≤ n := by omega
  have hunit : 1 ≤ (blocks n d + 1) * (blocks n d + 1) * d := by exact Nat.succ_le_of_lt (by positivity)
  have hself := Nat.mul_le_mul_left (blocks n d + 1) hunit
  have hbound : blocks n d + 1 ≤ n := by nlinarith only [hself, hcube]
  have hmem : blocks n d + 1 ∈ feasible n d := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hcube⟩
  have hmax := Finset.le_max' (feasible n d) (blocks n d + 1) hmem
  have hnonempty := feasible_nonempty hd hdn
  have hbad : blocks n d + 1 ≤ blocks n d := by
    simpa only [blocks, dite_eq_left hnonempty] using hmax
  omega

theorem side_pos {n d : ℕ} (hd : 0 < d) (hdn : d ≤ n) : 0 < side n d :=
  Nat.mul_pos (blocks_pos hd hdn) hd

theorem side_le_n {n d : ℕ} (hd : 0 < d) (hdn : d ≤ n) : side n d ≤ n := by
  have ht := blocks_pos hd hdn
  have hsq : 1 ≤ blocks n d * blocks n d := by exact Nat.succ_le_of_lt (by positivity)
  have h := Nat.mul_le_mul_left (blocks n d * d) hsq
  have hp := pack hd hdn
  dsimp [side]
  nlinarith only [h, hp]

theorem side_square_le {n d : ℕ} (hd : 0 < d) (hdn : d ≤ n) :
    side n d * side n d ≤ n * d := by
  have ht : 1 ≤ blocks n d := blocks_pos hd hdn
  have h := Nat.mul_le_mul_left (blocks n d * blocks n d * d * d) ht
  have hp := Nat.mul_le_mul_right d (pack hd hdn)
  dsimp [side]
  nlinarith only [h, hp]

theorem eight_blocks_cover {n d : ℕ} (hd : 0 < d) (hdn : d ≤ n) :
    n < 8 * blocks n d ^ 3 * d := by
  have ht : blocks n d + 1 ≤ 2 * blocks n d := by have := blocks_pos hd hdn; omega
  have hp := Nat.mul_le_mul_right d (Nat.pow_le_pow_left ht 3)
  have hm := maximal hd hdn
  nlinarith only [hp, hm]

/-- The rounded square side is at least half the ideal cube-root side. -/
theorem cube_scale {n d : ℕ} (hd : 0 < d) (hdn : d ≤ n) :
    n * d ^ 2 < 8 * side n d ^ 3 := by
  have h := Nat.mul_lt_mul_of_pos_right (eight_blocks_cover hd hdn) (pow_pos hd 2)
  dsimp [side]
  nlinarith only [h]

theorem processor_scale {n d : ℕ} (hd : 0 < d) (hdn : d ≤ n) :
    n ≤ 8 * side n d ^ 3 := by
  have h := cube_scale hd hdn
  have hd2 : 1 ≤ d ^ 2 := by exact Nat.succ_le_of_lt (by positivity)
  have hmul := Nat.mul_le_mul_left n hd2
  omega

/-- Original O(log n)-bit words still have O(log K) bits at K processors. -/
theorem word_scale {n d : ℕ} (hd : 0 < d) (hdn : d ≤ n) (hside : 2 ≤ side n d) :
    n ≤ side n d ^ 6 := by
  have h := processor_scale hd hdn
  have hpow : 8 ≤ side n d ^ 3 := by nlinarith [Nat.pow_le_pow_left hside 3]
  calc
    n ≤ 8 * side n d ^ 3 := h
    _ ≤ side n d ^ 3 * side n d ^ 3 := Nat.mul_le_mul_right _ hpow
    _ = side n d ^ 6 := by ring

theorem alphabet_scale {n d a b e q : ℕ}
    (hd : 0 < d) (hdn : d ≤ n) (hside : 2 ≤ side n d)
    (hlower : n ^ a ≤ q ^ b) (hupper : q ≤ n ^ e) :
    side n d ^ a ≤ q ^ b ∧ q ≤ side n d ^ (6 * e) := by
  refine ⟨(Nat.pow_le_pow_left (side_le_n hd hdn) a).trans hlower, ?_⟩
  calc
    q ≤ n ^ e := hupper
    _ ≤ (side n d ^ 6) ^ e := Nat.pow_le_pow_left (word_scale hd hdn hside) e
    _ = side n d ^ (6 * e) := (pow_mul _ _ _).symm

def slots (n d : ℕ) : ℕ := BlockPadding.blockCount n (side n d)

theorem wire_volume {n d : ℕ} (hd : 0 < d) (hdn : d ≤ n) :
    side n d * slots n d ≤ 2 * n := by
  have h := (BlockPadding.cover_and_size n (side n d) (by omega) (side_pos hd hdn)).2
  have hs := side_le_n hd hdn
  dsimp [slots]
  nlinarith only [h, hs]

/-- The placement is fixed using only public processor indices. -/
def placement {n d : ℕ} (hd : 0 < d) (hdn : d ≤ n) :
    Fin n → Fin (side n d) × Fin (slots n d) := fun node =>
  (⟨node.val % side n d, Nat.mod_lt _ (side_pos hd hdn)⟩,
   ⟨node.val / side n d, (Nat.div_lt_iff_lt_mul (side_pos hd hdn)).mpr
     (node.isLt.trans_le (BlockPadding.cover_and_size n (side n d) (by omega) (side_pos hd hdn)).1)⟩)

theorem placement_injective {n d : ℕ} (hd : 0 < d) (hdn : d ≤ n) :
    Function.Injective (placement hd hdn) := by
  intro x y h
  have hfirst := congrArg (fun p => p.1.val) h
  have hsecond := congrArg (fun p => p.2.val) h
  apply Fin.ext
  change x.val % side n d = y.val % side n d at hfirst
  change x.val / side n d = y.val / side n d at hsecond
  calc
    x.val = x.val % side n d + side n d * (x.val / side n d) := (Nat.mod_add_div _ _).symm
    _ = y.val % side n d + side n d * (y.val / side n d) := by rw [hfirst, hsecond]
    _ = y.val := Nat.mod_add_div _ _

end RectangularMM.CubeRounding
