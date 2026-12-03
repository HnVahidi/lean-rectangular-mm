module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.ByContra

@[expose] public section

/-!
# Distinct-neighbor coloring

This file formalizes Lemma 9 of the manuscript. The theorem is stated for
arbitrary finite left and right vertex types; equality of their cardinalities is
unnecessary. A positive number of colors is an explicit hypothesis.

The proof uses finite averaging, with no probability-theory axioms. Its potential
counts ordered monochromatic pairs, including the diagonal. A coordinate-swap
bijection establishes the exact average contribution of each off-diagonal pair.
-/

open scoped BigOperators

namespace RectangularMM

namespace DistinctNeighborColoring

variable {R K : Type*} [DecidableEq R] [DecidableEq K]

/-- The ordered monochromatic pairs in a finite neighborhood, including loops. -/
def collisions (s : Finset R) (c : R → K) : ℕ :=
  ∑ x ∈ s, ∑ y ∈ s, if c x = c y then 1 else 0

private lemma collisions_insert (s : Finset R) (c : R → K) (a : R)
    (ha : a ∉ s) :
    collisions (insert a s) c = collisions s c +
      2 * (∑ y ∈ s, if c a = c y then 1 else 0) + 1 := by
  simp only [collisions, Finset.sum_insert ha, ite_true, Finset.sum_add_distrib]
  have hs : (∑ x ∈ s, if c x = c a then 1 else 0) =
      ∑ x ∈ s, if c a = c x then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro x hx
    simp only [eq_comm]
  rw [hs]
  omega

/-- Repeated colors can be charged to ordered monochromatic pairs. -/
theorem card_le_image_and_collisions (s : Finset R) (c : R → K) :
    3 * s.card ≤ 2 * (s.image c).card + collisions s c := by
  induction s using Finset.induction_on with
  | empty => simp [collisions]
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, Finset.image_insert,
      collisions_insert s c a ha]
    by_cases hc : c a ∈ s.image c
    · rw [Finset.insert_eq_of_mem hc]
      obtain ⟨b, hb, hbc⟩ := Finset.mem_image.mp hc
      have hm : 1 ≤ ∑ y ∈ s, if c a = c y then 1 else 0 := by
        have h := Finset.single_le_sum (fun x hx => Nat.zero_le
          (if c a = c x then 1 else 0)) hb
        simpa [hbc] using h
      omega
    · rw [Finset.card_insert_of_notMem hc]
      omega

variable [Fintype R] [Fintype K]

/-- Swapping a function's coordinate with an extra register is an involution. -/
private def swapCoordinate (r : R) : ((R → K) × K) ≃ ((R → K) × K) where
  toFun p := (Function.update p.1 r p.2, p.1 r)
  invFun p := (Function.update p.1 r p.2, p.1 r)
  left_inv p := by
    rcases p with ⟨c, z⟩
    simp
  right_inv p := by
    rcases p with ⟨c, z⟩
    simp

/-- Across all colorings, two distinct coordinates agree a `1 / |K|` fraction
of the time. The denominator is cleared, so this statement also makes sense for
empty color types. -/
theorem pair_collision_sum (r s : R) (hrs : r ≠ s) :
    Fintype.card K * (∑ c : R → K, if c r = c s then 1 else 0) =
      Fintype.card (R → K) := by
  classical
  have h := (swapCoordinate (K := K) r).sum_comp
    (fun p : (R → K) × K => if p.1 r = p.1 s then (1 : ℕ) else 0)
  simp only [Fintype.sum_prod_type, swapCoordinate, Equiv.coe_fn_mk,
    Function.update_self, Function.update_of_ne hrs.symm] at h
  calc
    _ = ∑ c : R → K, ∑ _z : K, if c r = c s then 1 else 0 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id,
        Finset.mul_sum]
    _ = ∑ c : R → K, ∑ z : K, if z = c s then 1 else 0 := h.symm
    _ = _ := by simp

/-- A degree bound controls the average collision potential of one row. -/
theorem collision_sum_le (s : Finset R) (hdegree : s.card ≤ Fintype.card K) :
    Fintype.card K * (∑ c : R → K, collisions s c) ≤
      2 * Fintype.card K * Fintype.card (R → K) * s.card := by
  classical
  let D := Fintype.card K
  let C := Fintype.card (R → K)
  have hpair (x y : R) :
      D * (∑ c : R → K, if c x = c y then 1 else 0) =
        if x = y then D * C else C := by
    by_cases hxy : x = y
    · simp [hxy, D, C]
    · simpa [hxy, D, C] using pair_collision_sum (K := K) x y hxy
  have hrow (x : R) (hx : x ∈ s) :
      (∑ y ∈ s, if x = y then D * C else C) ≤ 2 * D * C := by
    rw [← Finset.sum_erase_add s _ hx]
    have heq : (∑ y ∈ s.erase x, if x = y then D * C else C) =
        (s.card - 1) * C := by
      calc
        _ = ∑ _y ∈ s.erase x, C := by
          apply Finset.sum_congr rfl
          intro y hy
          simp [Ne.symm (Finset.ne_of_mem_erase hy)]
        _ = _ := by simp [Finset.card_erase_of_mem hx]
    rw [heq]
    simp only [ite_true]
    have hsmall : s.card - 1 ≤ D := le_trans (Nat.sub_le _ _) hdegree
    nlinarith
  calc
    _ = ∑ x ∈ s, ∑ y ∈ s,
          D * (∑ c : R → K, if c x = c y then 1 else 0) := by
      simp only [collisions]
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.sum_comm]
    _ = ∑ x ∈ s, ∑ y ∈ s, if x = y then D * C else C := by
      simp_rw [hpair]
    _ ≤ ∑ _x ∈ s, 2 * D * C := Finset.sum_le_sum hrow
    _ = _ := by simp [D, C, Nat.mul_comm, Nat.mul_left_comm]

end DistinctNeighborColoring

/-- **Distinct-neighbor coloring (paper Lemma 9).** In any finite bipartite
graph of left degree at most a positive `d`, some coloring of the right side by
`d` colors preserves at least half of the total edge count as distinct colors
seen by the left vertices. No assumption on the sizes of the two sides is
needed. -/
theorem distinct_neighbor_coloring {L R : Type*} [Fintype L] [Fintype R]
    [DecidableEq R] (d : ℕ) (hd : 0 < d) (neighbors : L → Finset R)
    (hdegree : ∀ v, (neighbors v).card ≤ d) :
    ∃ c : R → Fin d,
      (∑ v, (neighbors v).card) ≤ 2 * ∑ v, ((neighbors v).image c).card := by
  classical
  let E := ∑ v, (neighbors v).card
  let score := fun c : R → Fin d => ∑ v, ((neighbors v).image c).card
  let potential := fun c : R → Fin d =>
    ∑ v, DistinctNeighborColoring.collisions (neighbors v) c
  let C := Fintype.card (R → Fin d)
  have hpoint (c : R → Fin d) : 3 * E ≤ 2 * score c + potential c := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset L))
      (fun v _ => DistinctNeighborColoring.card_le_image_and_collisions (neighbors v) c)
    simpa [E, score, potential, Finset.mul_sum, Finset.sum_add_distrib] using h
  have hpot : d * (∑ c : R → Fin d, potential c) ≤ 2 * d * C * E := by
    calc
      _ = ∑ v, d * (∑ c : R → Fin d,
          DistinctNeighborColoring.collisions (neighbors v) c) := by
        simp only [potential]
        rw [Finset.sum_comm, Finset.mul_sum]
      _ ≤ ∑ v, 2 * d * C * (neighbors v).card := by
        apply Finset.sum_le_sum
        intro v hv
        simpa [C] using DistinctNeighborColoring.collision_sum_le
          (K := Fin d) (neighbors v) (by simpa using hdegree v)
      _ = _ := by simp [E, Finset.mul_sum]
  have hsum : 3 * C * E ≤ 2 * (∑ c : R → Fin d, score c) +
      ∑ c : R → Fin d, potential c := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (R → Fin d)))
      (fun c _ => hpoint c)
    simpa [C, Finset.sum_add_distrib, ← Finset.mul_sum,
      Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h
  have hscaled := Nat.mul_le_mul_left d hsum
  have havg : C * E ≤ 2 * (∑ c : R → Fin d, score c) := by
    apply Nat.le_of_mul_le_mul_left (c := d) _ hd
    nlinarith
  change ∃ c : R → Fin d, E ≤ 2 * score c
  by_contra! hbad
  have hstrict : (∑ c : R → Fin d, 2 * score c) < ∑ _c : R → Fin d, E := by
    apply Finset.sum_lt_sum
    · intro c hc
      exact Nat.le_of_lt (hbad c)
    · exact ⟨(fun _ => ⟨0, hd⟩), Finset.mem_univ _, hbad _⟩
  simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hstrict
  exact Nat.not_lt_of_ge havg hstrict

end RectangularMM
