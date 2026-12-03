module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Public dimension selection for polynomially spaced square sizes
A least-crossing selector fills every sufficiently large target dimension up
to a constant factor. The source size function need not be monotone. This
lemma changes the index of a family: its algebra is S(index m), not S(m).
No claim equating those two algebras is made or needed.
-/

open Filter

namespace RectangularMM.DimensionReindex

/-- The first public source index whose available square side covers m. -/
noncomputable def leastCrossing (K : ℕ → ℕ) (hunbounded : ∀ m, ∃ i, m ≤ K i) (m : ℕ) : ℕ :=
  Nat.find (hunbounded m)

theorem leastCrossing_spec (K : ℕ → ℕ) (hunbounded : ∀ m, ∃ i, m ≤ K i) (m : ℕ) :
    m ≤ K (leastCrossing K hunbounded m) := Nat.find_spec (hunbounded m)

theorem previous_lt (K : ℕ → ℕ) (hunbounded : ∀ m, ∃ i, m ≤ K i) (m : ℕ)
    (hpos : 0 < leastCrossing K hunbounded m) :
    K (leastCrossing K hunbounded m - 1) < m := by
  have h := Nat.find_min (hunbounded m) (show leastCrossing K hunbounded m - 1 <
    leastCrossing K hunbounded m by omega)
  omega

/-- Unbounded thresholds force their first crossing indices to infinity even
when the source dimensions oscillate or have arbitrarily many local descents. -/
theorem leastCrossing_tendsto (K : ℕ → ℕ) (hunbounded : ∀ m, ∃ i, m ≤ K i) :
    Tendsto (leastCrossing K hunbounded) atTop atTop := by
  apply tendsto_atTop.2
  intro B
  refine eventually_atTop.2 ⟨(Finset.range B).sup K + 1, ?_⟩
  intro m hm
  by_contra h
  have hi : leastCrossing K hunbounded m ∈ Finset.range B := Finset.mem_range.mpr (by omega)
  have hbound := Finset.le_sup (f := K) hi
  have hcover := leastCrossing_spec K hunbounded m
  omega

/-- Positive polynomial lower growth supplies arbitrarily large square sides.
This direct ceiling construction does not require a monotonicity assumption. -/
theorem unbounded_of_polynomial_lower (K : ℕ → ℕ) (γ c₁ : ℝ)
    (hγ : 0 < γ) (hc₁ : 0 < c₁)
    (hlower : ∀ᶠ (n : ℕ) in atTop, c₁ * (n : ℝ) ^ γ ≤ (K n : ℝ)) :
    ∀ m, ∃ i, m ≤ K i := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hlower
  intro m
  let x : ℝ := (m : ℝ) / c₁
  let i := max N₀ ⌈x ^ γ⁻¹⌉₊
  have hx : 0 ≤ x := div_nonneg (Nat.cast_nonneg _) hc₁.le
  have hi : x ^ γ⁻¹ ≤ (i : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_max_right N₀ ⌈x ^ γ⁻¹⌉₊))
  have hp := Real.rpow_le_rpow (Real.rpow_nonneg hx _) hi hγ.le
  rw [← Real.rpow_mul hx, inv_mul_cancel₀ hγ.ne', Real.rpow_one] at hp
  have hm : (m : ℝ) ≤ c₁ * (i : ℝ) ^ γ := by
    have h := (div_le_iff₀ hc₁).mp hp
    nlinarith only [h]
  refine ⟨i, ?_⟩
  exact_mod_cast hm.trans (hN₀ i (Nat.le_max_left _ _))

/-- Two-sided polynomial growth controls the overshoot of the first crossing.
The constant is independent of m; only finitely many small indices are ignored. -/
theorem leastCrossing_bound (K : ℕ → ℕ) (hunbounded : ∀ m, ∃ i, m ≤ K i)
    (γ c₁ c₂ : ℝ) (hγ : 0 < γ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hgrowth : ∀ᶠ (n : ℕ) in atTop,
      c₁ * (n : ℝ) ^ γ ≤ (K n : ℝ) ∧ (K n : ℝ) ≤ c₂ * (n : ℝ) ^ γ) :
    ∀ᶠ m in atTop,
      (K (leastCrossing K hunbounded m) : ℝ) ≤
        (c₂ * (2 : ℝ) ^ γ / c₁) * (m : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hgrowth
  have hindex := (leastCrossing_tendsto K hunbounded).eventually (eventually_ge_atTop (N₀ + 2))
  filter_upwards [hindex] with m hm
  let i := leastCrossing K hunbounded m
  have hi : N₀ + 2 ≤ i := hm
  have hprev : (K (i - 1) : ℝ) ≤ m := by
    exact_mod_cast (previous_lt K hunbounded m (by omega)).le
  have hl := (hN₀ (i - 1) (by omega)).1
  have hu := (hN₀ i (by omega)).2
  have hbase : (i : ℝ) ≤ 2 * ((i - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show i ≤ 2 * (i - 1) by omega)
  have hp : (i : ℝ) ^ γ ≤ (2 : ℝ) ^ γ * ((i - 1 : ℕ) : ℝ) ^ γ := by
    have h := Real.rpow_le_rpow (Nat.cast_nonneg i) hbase hγ.le
    simpa only [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg (i - 1))] using h
  have hupper := hu.trans (mul_le_mul_of_nonneg_left hp hc₂.le)
  have hupperScaled := mul_le_mul_of_nonneg_left hupper hc₁.le
  have hlowerScaled := mul_le_mul_of_nonneg_left (hl.trans hprev)
    (mul_nonneg hc₂.le (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) γ))
  change (K i : ℝ) ≤ _
  calc
    _ ≤ (c₂ * (2 : ℝ) ^ γ * (m : ℝ)) / c₁ := by
      apply (le_div_iff₀ hc₁).mpr
      nlinarith only [hupperScaled, hlowerScaled]
    _ = (c₂ * (2 : ℝ) ^ γ / c₁) * (m : ℝ) := by ring

/-- Every sufficiently large physical size m has a publicly selected source
index with m≤K(index m)≤c*m. The selected source indices tend to infinity.
This is the dimension-coverage statement needed before claiming a full family
of algorithms at all physical sizes rather than only the sizes K(n). -/
theorem exists_polynomial_selector (K : ℕ → ℕ) (γ c₁ c₂ : ℝ)
    (hγ : 0 < γ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hgrowth : ∀ᶠ (n : ℕ) in atTop,
      c₁ * (n : ℝ) ^ γ ≤ (K n : ℝ) ∧ (K n : ℝ) ≤ c₂ * (n : ℝ) ^ γ) :
    ∃ index : ℕ → ℕ, Tendsto index atTop atTop ∧
      ∃ c : ℕ, 0 < c ∧ ∀ᶠ m in atTop, m ≤ K (index m) ∧ K (index m) ≤ c * m := by
  have hunbounded := unbounded_of_polynomial_lower K γ c₁ hγ hc₁ (hgrowth.mono (fun _ h => h.1))
  let index := leastCrossing K hunbounded
  let c := max 1 ⌈c₂ * (2 : ℝ) ^ γ / c₁⌉₊
  have hconstant : c₂ * (2 : ℝ) ^ γ / c₁ ≤ (c : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_max_right 1 ⌈c₂ * (2 : ℝ) ^ γ / c₁⌉₊))
  refine ⟨index, leastCrossing_tendsto K hunbounded, c, by dsimp [c]; omega, ?_⟩
  filter_upwards [leastCrossing_bound K hunbounded γ c₁ c₂ hγ hc₁ hc₂ hgrowth] with m hm
  refine ⟨leastCrossing_spec K hunbounded m, ?_⟩
  have h := hm.trans (mul_le_mul_of_nonneg_right hconstant (Nat.cast_nonneg m))
  exact_mod_cast h

end RectangularMM.DimensionReindex
