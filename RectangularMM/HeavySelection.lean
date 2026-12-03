module

public import RectangularMM.Coloring
public import Mathlib.Data.Fintype.Perm

@[expose] public section

/-!
# Injective selectors avoiding initially known coordinates

The heavy-row construction uses a permutation of the middle coordinates, so
different selected rows expose different matrix rows. Uniform permutation
marginals bound the average number of exposed forbidden coordinates. All
averages below are finite sums with denominators cleared.

This file proves the finite selector lemma, not the ownership dichotomy or a
global distributed communication lower bound.
-/

open scoped BigOperators

namespace RectangularMM
namespace HeavySelection

variable {K : Type*} [DecidableEq K]

/-- Exchange a permutation's value at x with a spare register by transposing
the two output values. Applying the exchange twice restores both registers. -/
private def swapPermutationRegister (x : K) :
    (Equiv.Perm K × K) ≃ (Equiv.Perm K × K) where
  toFun q := (q.1.trans (Equiv.swap (q.1 x) q.2), q.1 x)
  invFun q := (q.1.trans (Equiv.swap (q.1 x) q.2), q.1 x)
  left_inv q := by
    rcases q with ⟨p, z⟩
    apply Prod.ext
    · apply Equiv.ext
      intro y
      simp only [Equiv.trans_apply, Equiv.swap_apply_left]
      rw [Equiv.swap_comm z (p x)]
      exact Equiv.swap_apply_self _ _ _
    · simp
  right_inv q := by
    rcases q with ⟨p, z⟩
    apply Prod.ext
    · apply Equiv.ext
      intro y
      simp only [Equiv.trans_apply, Equiv.swap_apply_left]
      rw [Equiv.swap_comm z (p x)]
      exact Equiv.swap_apply_self _ _ _
    · simp

variable [Fintype K]

/-- Every fixed permutation coordinate is uniformly distributed over K.
This identity applies to arbitrary natural-valued functions, not just events. -/
theorem permutation_marginal_sum (x : K) (f : K → ℕ) :
    Fintype.card K * (∑ p : Equiv.Perm K, f (p x)) =
      Fintype.card (Equiv.Perm K) * ∑ z : K, f z := by
  classical
  have h := (swapPermutationRegister x).sum_comp
    (fun q : Equiv.Perm K × K => f (q.1 x))
  simp only [Fintype.sum_prod_type, swapPermutationRegister, Equiv.coe_fn_mk,
    Equiv.trans_apply, Equiv.swap_apply_left] at h
  calc
    _ = ∑ p : Equiv.Perm K, ∑ _z : K, f (p x) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id,
        Finset.mul_sum]
    _ = ∑ _p : Equiv.Perm K, ∑ z : K, f z := h.symm
    _ = _ := by simp

variable {R : Type*} [DecidableEq R]

/-- Forbidden exposed coordinates in one selected row, counted by columns. -/
def badCount (s : Finset R) (forbidden : Finset (K × R))
    (p : Equiv.Perm K) (x : K) : ℕ :=
  ∑ j ∈ s, if (p x, j) ∈ forbidden then 1 else 0

variable [Fintype R]

/-- The average forbidden exposure of one row is at most |forbidden|/|K|.
Restricting to its neighborhood can only reduce that exposure. -/
theorem badCount_sum_le (s : Finset R) (forbidden : Finset (K × R)) (x : K) :
    Fintype.card K * (∑ p : Equiv.Perm K, badCount s forbidden p x) ≤
      Fintype.card (Equiv.Perm K) * forbidden.card := by
  classical
  have hall : (∑ j : R, ∑ z : K, if (z, j) ∈ forbidden then (1 : ℕ) else 0) =
      forbidden.card := by
    calc
      _ = ∑ z : K, ∑ j : R, if (z, j) ∈ forbidden then 1 else 0 := Finset.sum_comm
      _ = ∑ q : K × R, if q ∈ forbidden then 1 else 0 :=
        (Fintype.sum_prod_type
          (fun q : K × R => if q ∈ forbidden then (1 : ℕ) else 0)).symm
      _ = _ := by simp
  calc
    _ = ∑ j ∈ s, Fintype.card K *
          (∑ p : Equiv.Perm K, if (p x, j) ∈ forbidden then 1 else 0) := by
      simp only [badCount]
      rw [Finset.sum_comm, Finset.mul_sum]
    _ = ∑ j ∈ s, Fintype.card (Equiv.Perm K) *
          (∑ z : K, if (z, j) ∈ forbidden then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact permutation_marginal_sum x (fun z => if (z, j) ∈ forbidden then 1 else 0)
    _ = Fintype.card (Equiv.Perm K) *
          (∑ j ∈ s, ∑ z : K, if (z, j) ∈ forbidden then 1 else 0) := by
      rw [Finset.mul_sum]
    _ ≤ Fintype.card (Equiv.Perm K) *
          (∑ j : R, ∑ z : K, if (z, j) ∈ forbidden then 1 else 0) :=
      Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset (Finset.subset_univ s))
    _ = _ := by rw [hall]

/-- Restricting a permutation to the first h coordinates selects distinct
middle rows, so different selected output rows expose different input rows. -/
theorem selected_rows_injective {d h : ℕ} (hle : h ≤ d)
    (p : Equiv.Perm (Fin d)) :
    Function.Injective (fun i : Fin h => p (Fin.castLE hle i)) := by
  intro i j hij
  apply Fin.ext
  exact congrArg (fun k : Fin d => k.val) (p.injective hij)

end HeavySelection

/-- The finite forbidden-loss bound for any assignment of selected rows to
middle coordinates. Injectivity is not needed for this counting inequality;
applications that require distinct exposed rows supply an injective embed. -/
theorem heavy_selection_avoiding_embedding
    {H R : Type*} [Fintype H] [Fintype R] [DecidableEq R]
    (d : ℕ) (embed : H → Fin d)
    (neighbors : H → Finset R) (forbidden : Finset (Fin d × R)) :
    ∃ p : Equiv.Perm (Fin d),
      d * (∑ i, (neighbors i).card) ≤
        d * (∑ i, ((neighbors i).filter
          (fun j => (p (embed i), j) ∉ forbidden)).card) + Fintype.card H * forbidden.card := by
  classical
  let E := ∑ i, (neighbors i).card
  let score := fun p : Equiv.Perm (Fin d) =>
    ∑ i, ((neighbors i).filter (fun j => (p (embed i), j) ∉ forbidden)).card
  let loss := fun p : Equiv.Perm (Fin d) =>
    ∑ i, HeavySelection.badCount (neighbors i) forbidden p (embed i)
  let C := Fintype.card (Equiv.Perm (Fin d))
  have hpartition (p : Equiv.Perm (Fin d)) : score p + loss p = E := by
    have hrow (i : H) :
        ((neighbors i).filter (fun j => (p (embed i), j) ∉ forbidden)).card +
          HeavySelection.badCount (neighbors i) forbidden p (embed i) =
            (neighbors i).card := by
      simpa [HeavySelection.badCount, Nat.add_comm] using
        Finset.card_filter_add_card_filter_not (s := neighbors i)
          (fun j => (p (embed i), j) ∈ forbidden)
    simpa [score, loss, E, Finset.sum_add_distrib] using
      Finset.sum_congr (s₁ := (Finset.univ : Finset H)) rfl (fun i _ => hrow i)
  have hloss : d * (∑ p : Equiv.Perm (Fin d), loss p) ≤ C * Fintype.card H * forbidden.card := by
    calc
      _ = ∑ i, d * (∑ p : Equiv.Perm (Fin d),
          HeavySelection.badCount (neighbors i) forbidden p (embed i)) := by
        simp only [loss]
        rw [Finset.sum_comm, Finset.mul_sum]
      _ ≤ ∑ _i : H, C * forbidden.card := by
        apply Finset.sum_le_sum
        intro i hi
        simpa [C] using HeavySelection.badCount_sum_le (K := Fin d)
          (neighbors i) forbidden (embed i)
      _ = _ := by simp [Nat.mul_comm, Nat.mul_left_comm]
  have hsum : (∑ p : Equiv.Perm (Fin d), score p) +
      (∑ p : Equiv.Perm (Fin d), loss p) = C * E := by
    simpa [C, Finset.sum_add_distrib] using
      Finset.sum_congr (s₁ := (Finset.univ : Finset (Equiv.Perm (Fin d)))) rfl
        (fun p _ => hpartition p)
  have havg : C * (d * E) ≤
      d * (∑ p : Equiv.Perm (Fin d), score p) + C * (Fintype.card H * forbidden.card) := by
    nlinarith
  change ∃ p : Equiv.Perm (Fin d), d * E ≤ d * score p + Fintype.card H * forbidden.card
  by_contra! hbad
  have hstrict : (∑ p : Equiv.Perm (Fin d), (d * score p + Fintype.card H * forbidden.card)) <
      ∑ _p : Equiv.Perm (Fin d), d * E := by
    apply Finset.sum_lt_sum
    · intro p hp
      exact Nat.le_of_lt (hbad p)
    · exact ⟨Equiv.refl _, Finset.mem_univ _, hbad _⟩
  have hbound : (∑ _p : Equiv.Perm (Fin d), d * E) ≤
      ∑ p : Equiv.Perm (Fin d), (d * score p + Fintype.card H * forbidden.card) := by
    simpa [C, Finset.sum_add_distrib, ← Finset.mul_sum] using havg
  exact Nat.not_lt_of_ge hbound hstrict

/-- A permutation injectively selects h middle coordinates while losing at
most h*|forbidden|/d exposed entries. Natural denominators are cleared.
The conclusion includes h=0; positivity of d is included for the intended
matrix application, although the averaging argument does not divide. -/
theorem heavy_selection_avoiding
    {R : Type*} [Fintype R] [DecidableEq R]
    (d h : ℕ) (_hd : 0 < d) (hle : h ≤ d)
    (neighbors : Fin h → Finset R) (forbidden : Finset (Fin d × R)) :
    ∃ p : Equiv.Perm (Fin d),
      d * (∑ i, (neighbors i).card) ≤
        d * (∑ i, ((neighbors i).filter
          (fun j => (p (Fin.castLE hle i), j) ∉ forbidden)).card) + h * forbidden.card := by
  simpa only [Fintype.card_fin] using
    heavy_selection_avoiding_embedding d (Fin.castLE hle) neighbors forbidden

end RectangularMM
