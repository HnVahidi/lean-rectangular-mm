module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.ByContra

@[expose] public section

/-!
# A receiver owning at least n output positions

An arbitrary fixed assignment of the n squared output positions to n
processors has a processor owning at least n positions. The proof counts all
ownership fibers; no balance equality or choice of a predesignated processor
is assumed.
-/

open scoped BigOperators

namespace RectangularMM

/-- Every output position is counted exactly once, at its assigned owner. -/
theorem output_ownership_counts_sum (n : ℕ) (owner : Fin n → Fin n → Fin n) :
    (∑ p : Fin n, ∑ i : Fin n,
      (Finset.univ.filter (fun j : Fin n => owner i j = p)).card) = n * n := by
  have hrow (i : Fin n) :
      (∑ p : Fin n, (Finset.univ.filter (fun j : Fin n => owner i j = p)).card) = n := by
    calc
      _ = ∑ p : Fin n, ∑ j : Fin n, if owner i j = p then (1 : ℕ) else 0 := by simp
      _ = ∑ j : Fin n, ∑ p : Fin n, if owner i j = p then 1 else 0 := Finset.sum_comm
      _ = _ := by simp
  rw [Finset.sum_comm]
  simp_rw [hrow]
  simp

/-- At least one processor owns at least n of the n squared output positions.
Positive n is necessary for the existence of a processor. -/
theorem exists_owner_many_outputs (n : ℕ) (hn : 0 < n)
    (owner : Fin n → Fin n → Fin n) :
    ∃ p : Fin n, n ≤ ∑ i : Fin n,
      (Finset.univ.filter (fun j : Fin n => owner i j = p)).card := by
  by_contra! hbad
  have hstrict : (∑ p : Fin n, ∑ i : Fin n,
      (Finset.univ.filter (fun j : Fin n => owner i j = p)).card) <
      ∑ _p : Fin n, n := by
    apply Finset.sum_lt_sum
    · intro p hp
      exact Nat.le_of_lt (hbad p)
    · exact ⟨⟨0, hn⟩, Finset.mem_univ _, hbad _⟩
  rw [output_ownership_counts_sum] at hstrict
  simp at hstrict

end RectangularMM
