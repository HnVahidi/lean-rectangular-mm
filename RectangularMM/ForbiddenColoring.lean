module

public import RectangularMM.Coloring

@[expose] public section

/-!
# Distinct-neighbor coloring with forbidden row-color pairs

A forbidden color in a row represents an input coordinate initially known to
the receiver. Averaging the *occurrences* of forbidden colors bounds the loss
of distinct exposed coordinates by the row-degree cap divided by the number
of colors. The final theorem clears all denominators and uses no subtraction.

This strengthens the finite coloring gadget. It does not establish a global
distributed lower bound or construct the paper's heavy/light ownership split.
-/

open scoped BigOperators

namespace RectangularMM
namespace ForbiddenColoring

variable {R K : Type*} [DecidableEq R] [DecidableEq K]

/-- Count neighbors whose colors are forbidden, allowing repeated colors. -/
def hits (s : Finset R) (forbidden : Finset K) (c : R → K) : ℕ :=
  ∑ x ∈ s, if c x ∈ forbidden then 1 else 0

omit [DecidableEq R] in
/-- Every forbidden color that appears has at least one forbidden occurrence. -/
theorem image_card_le_allowed_add_hits
    (s : Finset R) (forbidden : Finset K) (c : R → K) :
    (s.image c).card ≤ ((s.image c) \ forbidden).card + hits s forbidden c := by
  have hi : s.image c ∩ forbidden = (s.filter (fun x => c x ∈ forbidden)).image c := by
    ext z
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hb⟩
      exact ⟨x, ⟨hx, hb⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hb⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, hb⟩
  have hknown : (s.image c ∩ forbidden).card ≤ hits s forbidden c := by
    rw [hi]
    simpa [hits] using Finset.card_image_le (f := c)
      (s := s.filter (fun x => c x ∈ forbidden))
  have hsplit := Finset.card_sdiff_add_card_inter (s.image c) forbidden
  omega

variable [Fintype R] [Fintype K]

private def swapCoordinate (r : R) : ((R → K) × K) ≃ ((R → K) × K) where
  toFun p := (Function.update p.1 r p.2, p.1 r)
  invFun p := (Function.update p.1 r p.2, p.1 r)
  left_inv p := by rcases p with ⟨c, z⟩; simp
  right_inv p := by rcases p with ⟨c, z⟩; simp

/-- The exact finite average of membership in a forbidden color set. -/
theorem coordinate_forbidden_sum (r : R) (forbidden : Finset K) :
    Fintype.card K * (∑ c : R → K, if c r ∈ forbidden then 1 else 0) =
      Fintype.card (R → K) * forbidden.card := by
  classical
  have h := (swapCoordinate (K := K) r).sum_comp
    (fun p : (R → K) × K => if p.1 r ∈ forbidden then (1 : ℕ) else 0)
  simp only [Fintype.sum_prod_type, swapCoordinate, Equiv.coe_fn_mk,
    Function.update_self] at h
  calc
    _ = ∑ c : R → K, ∑ _z : K, if c r ∈ forbidden then 1 else 0 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id,
        Finset.mul_sum]
    _ = ∑ _c : R → K, ∑ z : K, if z ∈ forbidden then 1 else 0 := h.symm
    _ = _ := by simp

/-- Linearity of finite averaging counts forbidden occurrences in one row. -/
theorem hits_sum (s : Finset R) (forbidden : Finset K) :
    Fintype.card K * (∑ c : R → K, hits s forbidden c) =
      Fintype.card (R → K) * s.card * forbidden.card := by
  classical
  simp only [hits]
  rw [Finset.sum_comm, Finset.mul_sum]
  simp_rw [coordinate_forbidden_sum]
  simp [Nat.mul_comm, Nat.mul_left_comm]

end ForbiddenColoring

/-- A coloring exposes many distinct coordinates outside the specified
forbidden sets. The degree cap `m` bounds the average forbidden loss by
`m / d` per forbidden row-color pair. Denominators are cleared so the result
uses exact natural-number arithmetic throughout. -/
theorem distinct_neighbor_coloring_avoiding
    {L R : Type*} [Fintype L] [Fintype R] [DecidableEq R]
    (d m : ℕ) (hd : 0 < d) (hmd : m ≤ d)
    (neighbors : L → Finset R) (forbidden : L → Finset (Fin d))
    (hdegree : ∀ i, (neighbors i).card ≤ m) :
    ∃ c : R → Fin d,
      d * (∑ i, (neighbors i).card) ≤
        2 * d * (∑ i, (((neighbors i).image c) \ forbidden i).card) +
          2 * m * (∑ i, (forbidden i).card) := by
  classical
  let E := ∑ i, (neighbors i).card
  let F := ∑ i, (forbidden i).card
  let score := fun c : R → Fin d =>
    ∑ i, (((neighbors i).image c) \ forbidden i).card
  let loss := fun c : R → Fin d =>
    ∑ i, ForbiddenColoring.hits (neighbors i) (forbidden i) c
  let potential := fun c : R → Fin d =>
    ∑ i, DistinctNeighborColoring.collisions (neighbors i) c
  let C := Fintype.card (R → Fin d)
  have hpoint (c : R → Fin d) :
      3 * E ≤ 2 * score c + 2 * loss c + potential c := by
    have hrow (i : L) : 3 * (neighbors i).card ≤
        2 * (((neighbors i).image c) \ forbidden i).card +
          2 * ForbiddenColoring.hits (neighbors i) (forbidden i) c +
            DistinctNeighborColoring.collisions (neighbors i) c := by
      have ha := DistinctNeighborColoring.card_le_image_and_collisions (neighbors i) c
      have hb := ForbiddenColoring.image_card_le_allowed_add_hits (neighbors i) (forbidden i) c
      omega
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset L)) (fun i _ => hrow i)
    simpa [E, score, loss, potential, Finset.mul_sum, Finset.sum_add_distrib] using h
  have hpot : d * (∑ c : R → Fin d, potential c) ≤ 2 * d * C * E := by
    calc
      _ = ∑ i, d * (∑ c : R → Fin d,
          DistinctNeighborColoring.collisions (neighbors i) c) := by
        simp only [potential]
        rw [Finset.sum_comm, Finset.mul_sum]
      _ ≤ ∑ i, 2 * d * C * (neighbors i).card := by
        apply Finset.sum_le_sum
        intro i hi
        simpa [C] using DistinctNeighborColoring.collision_sum_le
          (K := Fin d) (neighbors i) (by simpa using le_trans (hdegree i) hmd)
      _ = _ := by simp [E, Finset.mul_sum]
  have hloss : d * (∑ c : R → Fin d, loss c) ≤ C * m * F := by
    calc
      _ = ∑ i, d * (∑ c : R → Fin d,
          ForbiddenColoring.hits (neighbors i) (forbidden i) c) := by
        simp only [loss]
        rw [Finset.sum_comm, Finset.mul_sum]
      _ = ∑ i, C * (neighbors i).card * (forbidden i).card := by
        apply Finset.sum_congr rfl
        intro i hi
        simpa [C] using ForbiddenColoring.hits_sum (K := Fin d) (neighbors i) (forbidden i)
      _ ≤ ∑ i, C * m * (forbidden i).card := by
        apply Finset.sum_le_sum
        intro i hi
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C (hdegree i))
      _ = _ := by simp [F, Finset.mul_sum]
  have hsum : 3 * C * E ≤
      2 * (∑ c : R → Fin d, score c) + 2 * (∑ c : R → Fin d, loss c) +
        ∑ c : R → Fin d, potential c := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (R → Fin d)))
      (fun c _ => hpoint c)
    simpa [C, Finset.sum_add_distrib, ← Finset.mul_sum,
      Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h
  have hscaled := Nat.mul_le_mul_left d hsum
  have havg : C * (d * E) ≤
      2 * d * (∑ c : R → Fin d, score c) + C * (2 * m * F) := by
    nlinarith
  change ∃ c : R → Fin d, d * E ≤ 2 * d * score c + 2 * m * F
  by_contra! hbad
  have hstrict : (∑ c : R → Fin d, (2 * d * score c + 2 * m * F)) <
      ∑ _c : R → Fin d, d * E := by
    apply Finset.sum_lt_sum
    · intro c hc
      exact Nat.le_of_lt (hbad c)
    · exact ⟨(fun _ => ⟨0, hd⟩), Finset.mem_univ _, hbad _⟩
  have hbound : (∑ _c : R → Fin d, d * E) ≤
      ∑ c : R → Fin d, (2 * d * score c + 2 * m * F) := by
    simpa [C, Finset.sum_add_distrib, ← Finset.mul_sum] using havg
  exact Nat.not_lt_of_ge hbound hstrict

end RectangularMM
