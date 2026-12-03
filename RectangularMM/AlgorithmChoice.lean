module

public import RectangularMM.MatrixAlgorithm

@[expose] public section

/-! # Choosing between actual algorithms using public round counts
The choice is made before input values. It preserves fixed output ownership,
local initial knowledge and genuine legal executions of the selected program.
-/

universe uS uView uState uPayload

namespace RectangularMM.MatrixAlgorithm

variable {n rows inner cols : ℕ} {S : Type uS} [Semiring S]
    {ownerA : Fin rows → Fin inner → Fin n} {ownerB : Fin inner → Fin cols → Fin n}

/-- Select the algorithm with the smaller public worst-case round budget. -/
def fastest
    (first second : MatrixAlgorithm.{uS,uView,uState,uPayload} n rows inner cols S ownerA ownerB) :=
  if first.rounds ≤ second.rounds then first else second

@[simp] theorem fastest_rounds
    (first second : MatrixAlgorithm.{uS,uView,uState,uPayload} n rows inner cols S ownerA ownerB) :
    (fastest first second).rounds = min first.rounds second.rounds := by
  by_cases h : first.rounds ≤ second.rounds
  · simp only [fastest, ite_eq_left h, Nat.min_eq_left h]
  · simp only [fastest, ite_eq_right h, Nat.min_eq_right (by omega : second.rounds ≤ first.rounds)]

theorem fastest_word_bound
    (first second : MatrixAlgorithm.{uS,uView,uState,uPayload} n rows inner cols S ownerA ownerB)
    (e : ℕ) (hfirst : first.WordBound e) (hsecond : second.WordBound e) :
    (fastest first second).WordBound e := by
  by_cases h : first.rounds ≤ second.rounds
  · simpa only [fastest, ite_eq_left h] using hfirst
  · simpa only [fastest, ite_eq_right h] using hsecond

theorem fastest_output_bound
    (first second : MatrixAlgorithm.{uS,uView,uState,uPayload} n rows inner cols S ownerA ownerB)
    (load : ℕ) (hfirst : first.OutputBound load) (hsecond : second.OutputBound load) :
    (fastest first second).OutputBound load := by
  by_cases h : first.rounds ≤ second.rounds
  · simpa only [fastest, ite_eq_left h] using hfirst
  · simpa only [fastest, ite_eq_right h] using hsecond

/-- The min bound follows from actual algorithm budgets, even when their
hidden constants differ. The dimension-dependent profiles are nonnegative. -/
theorem fastest_cost
    (first second : MatrixAlgorithm.{uS,uView,uState,uPayload} n rows inner cols S ownerA ownerB)
    (x y K₁ K₂ : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hfirst : (first.rounds : ℝ) ≤ K₁ * x)
    (hsecond : (second.rounds : ℝ) ≤ K₂ * y) :
    ((fastest first second).rounds : ℝ) ≤ max K₁ K₂ * min x y := by
  have hle₁ : (fastest first second).rounds ≤ first.rounds := by
    rw [fastest_rounds]
    exact min_le_left _ _
  have hle₂ : (fastest first second).rounds ≤ second.rounds := by
    rw [fastest_rounds]
    exact min_le_right _ _
  by_cases h : x ≤ y
  · rw [min_eq_left h]
    exact (show ((fastest first second).rounds : ℝ) ≤ first.rounds by exact_mod_cast hle₁).trans
      (hfirst.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hx))
  · rw [min_eq_right (le_of_not_ge h)]
    exact (show ((fastest first second).rounds : ℝ) ≤ second.rounds by exact_mod_cast hle₂).trans
      (hsecond.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hy))

end RectangularMM.MatrixAlgorithm
