module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Outer-block padding for canonical DND calls

For positive n,d the block count is ceil(n/d), expressed using natural
division. Only the outer dimensions are padded; the inner dimension remains n.
-/

namespace RectangularMM.BlockPadding

/-- For positive n,d this is ceil(n/d), including when d divides n. -/
def blockCount (n d : ℕ) : ℕ := (n - 1) / d + 1

theorem cover_and_size (n d : ℕ) (hn : 0 < n) (hd : 0 < d) :
    n ≤ blockCount n d * d ∧ blockCount n d * d < n + d := by
  have hmod := Nat.mod_lt (n - 1) hd
  have hdiv := Nat.mod_add_div (n - 1) d
  have hn' : n - 1 + 1 = n := by omega
  dsimp [blockCount]
  rw [Nat.add_mul, Nat.one_mul]
  rw [Nat.mul_comm d] at hdiv
  constructor <;> omega

/-- The total padded output volume over all block calls is at most 4n². -/
theorem padded_volume (n d : ℕ) (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n) :
    (blockCount n d * blockCount n d) * (d * d) ≤ 4 * n * n := by
  have hbound : blockCount n d * d ≤ 2 * n := by
    have h := (cover_and_size n d hn hd).2
    omega
  have hsq := Nat.mul_self_le_mul_self hbound
  nlinarith only [hsq]

/-- An outer index names its block without changing the inner dimension. -/
def blockOf {n d : ℕ} (hd : 0 < d) (i : Fin n) : Fin (blockCount n d) :=
  ⟨i.val / d, by
    have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
    have hcover := (cover_and_size n d hn hd).1
    apply (Nat.div_lt_iff_lt_mul hd).mpr
    exact i.isLt.trans_le hcover⟩

def offsetOf {n d : ℕ} (hd : 0 < d) (i : Fin n) : Fin d :=
  ⟨i.val % d, Nat.mod_lt _ hd⟩

@[simp]
theorem index_reconstruction {n d : ℕ} (hd : 0 < d) (i : Fin n) :
    (blockOf hd i).val * d + (offsetOf hd i).val = i.val := by
  dsimp [blockOf, offsetOf]
  have h := Nat.mod_add_div i.val d
  simpa only [Nat.mul_comm, Nat.add_comm] using h

/-- Restrict one outer row block, filling only dummy rows with zero. -/
def leftBlock {n d : ℕ} {S : Type*} [Zero S]
    (A : Matrix (Fin n) (Fin n) S) (p : Fin (blockCount n d)) :
    Matrix (Fin d) (Fin n) S :=
  Matrix.of (fun i k => if h : p.val * d + i.val < n then A ⟨_, h⟩ k else 0)

/-- Restrict one outer column block, filling only dummy columns with zero. -/
def rightBlock {n d : ℕ} {S : Type*} [Zero S]
    (B : Matrix (Fin n) (Fin n) S) (q : Fin (blockCount n d)) :
    Matrix (Fin n) (Fin d) S :=
  Matrix.of (fun k j => if h : q.val * d + j.val < n then B k ⟨_, h⟩ else 0)

/-- The padded call containing a genuine output index gives exactly that
entry of the unpadded square product. -/
theorem block_call_correct {n d : ℕ} {S : Type*} [Semiring S]
    (hd : 0 < d) (A B : Matrix (Fin n) (Fin n) S) (i j : Fin n) :
    (leftBlock A (blockOf hd i) * rightBlock B (blockOf hd j))
      (offsetOf hd i) (offsetOf hd j) = (A * B) i j := by
  simp only [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  have hi := index_reconstruction hd i
  have hj := index_reconstruction hd j
  simp [leftBlock, rightBlock, Matrix.of_apply, hi, hj, i.isLt, j.isLt]

end RectangularMM.BlockPadding
