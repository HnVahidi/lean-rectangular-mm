module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Capped light-row counting

The paper's light-row estimate requires a cap when d exceeds the row threshold.
This exact finite inequality uses no square roots or asymptotic notation.
-/

open scoped BigOperators

namespace RectangularMM

/-- The number retained from one row, with the necessary cap. -/
theorem capped_row_bound (t d s : ℕ) (ht : t ≤ s) :
    t * min d s ≤ s * min t d := by
  rcases le_total t d with h | h
  · rw [min_eq_left h]
    calc
      t * min d s ≤ t * s := Nat.mul_le_mul_left _ (min_le_right _ _)
      _ = s * t := Nat.mul_comm _ _
  · rw [min_eq_right h]
    calc
      t * min d s ≤ t * d := Nat.mul_le_mul_left _ (min_le_left _ _)
      _ ≤ s * d := Nat.mul_le_mul_right _ ht

/-- Correct finite form of the light-row truncation estimate. It remains valid
    when d exceeds the threshold; no false d*sqrt(n) claim is made there. -/
theorem capped_light_rows {L : Type*} (rows : Finset L)
    (degree : L → ℕ) (d s : ℕ) (h : ∀ i ∈ rows, degree i ≤ s) :
    (∑ i ∈ rows, degree i) * min d s ≤
      s * ∑ i ∈ rows, min (degree i) d := by
  simpa only [Finset.sum_mul, Finset.mul_sum] using
    Finset.sum_le_sum (fun i hi => capped_row_bound (degree i) d s (h i hi))

end RectangularMM
