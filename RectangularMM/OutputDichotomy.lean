module

public import RectangularMM.Counting
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
# A finite light/heavy output dichotomy

If at least s squared output positions are owned, either many positions can
be marked with row degree capped at min(d,s), or at most d heavy rows contain
many positions. The marked sets are actual subsets of the supplied rows.

This is a finite combinatorial statement with no square-root rounding or
asymptotic notation. Those choices belong to its later application.
-/

open scoped BigOperators

namespace RectangularMM

/-- The light/heavy decomposition needed for the two selector constructions.
The column type need not be finite: every supplied neighborhood already is.
Positive d is retained for the intended coloring application. -/
theorem output_dichotomy
    {L R : Type*} [Fintype L]
    (d s : ℕ) (_hd : 0 < d) (hs : 0 < s) (neighbors : L → Finset R)
    (htotal : s * s ≤ ∑ i, (neighbors i).card) :
    (∃ marked : L → Finset R,
      (∀ i, marked i ⊆ neighbors i) ∧
      (∀ i, (marked i).card ≤ min d s) ∧
      min d s * s ≤ 2 * ∑ i, (marked i).card) ∨
    (∃ rows : Finset L,
      rows.card ≤ d ∧
      (∀ i ∈ rows, s ≤ (neighbors i).card) ∧
      min d s * s ≤ 2 * ∑ i ∈ rows, (neighbors i).card) := by
  classical
  let light := Finset.univ.filter (fun i : L => (neighbors i).card < s)
  let heavy := Finset.univ.filter (fun i : L => s ≤ (neighbors i).card)
  let lightTotal := ∑ i ∈ light, (neighbors i).card
  let heavyTotal := ∑ i ∈ heavy, (neighbors i).card
  have hpartition : lightTotal + heavyTotal = ∑ i, (neighbors i).card := by
    simpa [lightTotal, heavyTotal, light, heavy, Nat.not_lt] using
      Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset L)
        (fun i => (neighbors i).card < s) (fun i => (neighbors i).card)
  have hlight (i : L) (hi : i ∈ light) : (neighbors i).card ≤ s := by
    exact Nat.le_of_lt (Finset.mem_filter.mp hi).2
  have hheavy (i : L) (hi : i ∈ heavy) : s ≤ (neighbors i).card :=
    (Finset.mem_filter.mp hi).2
  by_cases hdominant : s * s ≤ 2 * lightTotal
  · left
    have htrim (i : L) : ∃ t ⊆ neighbors i, t.card = min (neighbors i).card d :=
      Finset.exists_subset_card_eq (min_le_left (neighbors i).card d)
    let marked : L → Finset R := fun i =>
      if i ∈ light then Classical.choose (htrim i) else ∅
    have hmarked_card (i : L) :
        (marked i).card = if i ∈ light then min (neighbors i).card d else 0 := by
      dsimp only [marked]
      split_ifs with hi
      · exact (Classical.choose_spec (htrim i)).2
      · rfl
    have hmarked_sum : (∑ i, (marked i).card) =
        ∑ i ∈ light, min (neighbors i).card d := by
      simp only [hmarked_card]
      exact Fintype.sum_extend_by_zero light _
    refine ⟨marked, ?_, ?_, ?_⟩
    · intro i
      dsimp only [marked]
      split_ifs with hi
      · exact (Classical.choose_spec (htrim i)).1
      · exact Finset.empty_subset _
    · intro i
      rw [hmarked_card]
      split_ifs with hi
      · exact le_min (min_le_right _ _) (le_trans (min_le_left _ _) (hlight i hi))
      · exact Nat.zero_le _
    · have hcap := capped_light_rows light (fun i => (neighbors i).card) d s hlight
      have hmass := Nat.mul_le_mul_right (min d s) hdominant
      have hscaled : s * (min d s * s) ≤ s * (2 * ∑ i, (marked i).card) := by
        rw [hmarked_sum]
        change lightTotal * min d s ≤ s * ∑ i ∈ light, min (neighbors i).card d at hcap
        nlinarith
      exact Nat.le_of_mul_le_mul_left hscaled hs
  · right
    have hhdominant : s * s ≤ 2 * heavyTotal := by omega
    by_cases hsize : heavy.card ≤ d
    · refine ⟨heavy, hsize, hheavy, ?_⟩
      exact le_trans (Nat.mul_le_mul_right s (min_le_right d s)) hhdominant
    · have hchoose : d ≤ heavy.card := Nat.le_of_lt (Nat.lt_of_not_ge hsize)
      obtain ⟨rows, hsubset, hcard⟩ := Finset.exists_subset_card_eq hchoose
      have hrow (i : L) (hi : i ∈ rows) : s ≤ (neighbors i).card :=
        hheavy i (hsubset hi)
      refine ⟨rows, Nat.le_of_eq hcard, hrow, ?_⟩
      have hlower : d * s ≤ ∑ i ∈ rows, (neighbors i).card := by
        calc
          _ = ∑ _i ∈ rows, s := by simp [hcard]
          _ ≤ _ := Finset.sum_le_sum hrow
      have hmin := Nat.mul_le_mul_right s (min_le_left d s)
      omega

end RectangularMM
