module

public import RectangularMM.LoadBalancing
public import RectangularMM.BlockPadding

@[expose] public section

/-!
# Balanced ownership across canonical DND calls

Each invocation has d² outputs and at most κd of them at one virtual node.
There are at most ceil(n/d)² invocations. Actual node permutations keep the
total physical load at most (4+κ)n, without any per-call redistribution.
The canonical matrix/processor symmetry supplies the interpretation of those
permutations; this file proves the complete finite ownership assertion.
-/

open scoped BigOperators

namespace RectangularMM.CanonicalDND

/-- Finite storage bound for the selected canonical-input construction. -/
theorem exists_balanced_call_placements
    (n d calls κ : ℕ) (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n)
    (hcalls : calls ≤ ((n - 1) / d + 1) * ((n - 1) / d + 1))
    (weights : Fin calls → Fin n → ℕ)
    (hweights : ∀ t i, weights t i ≤ κ * d)
    (hmass : ∀ t, (∑ i : Fin n, weights t i) = d * d) :
    ∃ permutations : Fin calls → Equiv.Perm (Fin n),
      ∀ i : Fin n, (∑ t : Fin calls, weights t ((permutations t).symm i)) ≤
        (4 + κ) * n := by
  classical
  obtain ⟨permutations, _hspread, _hsum, hmax⟩ :=
    LoadBalancing.exists_balanced_permutations n calls (κ * d) weights hweights
  refine ⟨permutations, ?_⟩
  intro i
  have htotal : (∑ t : Fin calls, ∑ j : Fin n, weights t j) = calls * (d * d) := by
    simp only [hmass, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_id]
  have hvolume : calls * (d * d) ≤ 4 * n * n := by
    exact (Nat.mul_le_mul_right (d*d) hcalls).trans
      (BlockPadding.padded_volume n d hn hd hdn)
  have hκ := Nat.mul_le_mul_left (n * κ) hdn
  have hscaled : n * (∑ t : Fin calls, weights t ((permutations t).symm i)) ≤
      n * ((4 + κ) * n) := by
    have h := hmax i
    rw [htotal] at h
    unfold LoadBalancing.assignedLoad at h
    nlinarith only [h, hvolume, hκ]
  exact Nat.le_of_mul_le_mul_left hscaled hn

/-- The storage bound for actual output owners, not an assumed or externally
balanced profile. A distinct permutation is supplied for each invocation.
The statement includes dummy outputs from padded calls, so discarding them
can only decrease the final physical loads. -/
theorem exists_balanced_output_owners
    (n d calls κ : ℕ) (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n)
    (hcalls : calls ≤ ((n - 1) / d + 1) * ((n - 1) / d + 1))
    (owner : Fin calls → Fin d → Fin d → Fin n)
    (hload : ∀ t p,
      (Finset.univ.filter (fun ij : Fin d × Fin d => owner t ij.1 ij.2 = p)).card ≤
        κ * d) :
    ∃ permutations : Fin calls → Equiv.Perm (Fin n),
      ∀ p : Fin n,
        (∑ t : Fin calls,
          (Finset.univ.filter (fun ij : Fin d × Fin d =>
            permutations t (owner t ij.1 ij.2) = p)).card) ≤ (4 + κ) * n := by
  classical
  let weights := fun t p =>
    (Finset.univ.filter (fun ij : Fin d × Fin d => owner t ij.1 ij.2 = p)).card
  have hmass (t : Fin calls) : (∑ p : Fin n, weights t p) = d * d := by
    calc
      _ = ∑ p : Fin n, ∑ ij : Fin d × Fin d,
          if owner t ij.1 ij.2 = p then (1 : ℕ) else 0 := by simp [weights]
      _ = ∑ ij : Fin d × Fin d, ∑ p : Fin n,
          if owner t ij.1 ij.2 = p then 1 else 0 := Finset.sum_comm
      _ = d * d := by simp
  obtain ⟨permutations, hbound⟩ := exists_balanced_call_placements
    n d calls κ hn hd hdn hcalls weights hload hmass
  refine ⟨permutations, ?_⟩
  intro p
  have heq : (∑ t : Fin calls,
      (Finset.univ.filter (fun ij : Fin d × Fin d =>
        permutations t (owner t ij.1 ij.2) = p)).card) =
      ∑ t : Fin calls, weights t ((permutations t).symm p) := by
    apply Finset.sum_congr rfl
    intro t _
    unfold weights
    congr 1
    apply Finset.filter_congr
    intro ij _
    exact (permutations t).apply_eq_iff_eq_symm_apply
  rw [heq]
  exact hbound p

end RectangularMM.CanonicalDND
