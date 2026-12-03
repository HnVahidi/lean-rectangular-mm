module

public import RectangularMM.CubeRounding
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! The fixed-power dimension regime in the paper supplies the positive
polynomial growth used by all-target square-family reindexing. -/

namespace RectangularMM.DimensionGrowth

private theorem cube_root (x : ℝ) (hx : 0 ≤ x) :
    (x ^ (3 : ℕ)) ^ (1 / 3 : ℝ) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private theorem volume_power (n d : ℕ) (hn : 0 < n) (α : ℝ)
    (hd : (d : ℝ) = (n : ℝ) ^ α) :
    ((n : ℝ) * (d : ℝ) ^ 2) ^ (1 / 3 : ℝ) =
      (n : ℝ) ^ ((1 + 2 * α) / 3) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hsquare : (d : ℝ) ^ 2 = (n : ℝ) ^ (2 * α) := by
    rw [hd, ← Real.rpow_natCast, ← Real.rpow_mul hnR.le]
    congr 1
    ring
  rw [hsquare]
  have hvolume : (n : ℝ) * (n : ℝ) ^ (2 * α) = (n : ℝ) ^ (1 + 2 * α) := by
    rw [Real.rpow_add hnR, Real.rpow_one]
  rw [hvolume, ← Real.rpow_mul hnR.le]
  congr 1
  ring

/-- For exact power-law dimensions the integer rounded side lies between
one half and one times the ideal power, with constants independent of n. -/
theorem side_power_bounds {n d : ℕ} (hd : 0 < d) (hdn : d ≤ n)
    (α : ℝ) (hpower : (d : ℝ) = (n : ℝ) ^ α) :
    (1 / 2 : ℝ) * (n : ℝ) ^ ((1 + 2 * α) / 3) ≤ CubeRounding.side n d ∧
      (CubeRounding.side n d : ℝ) ≤ (n : ℝ) ^ ((1 + 2 * α) / 3) := by
  have hn : 0 < n := lt_of_lt_of_le hd hdn
  have hpack := Nat.mul_le_mul_right (d ^ 2) (CubeRounding.pack hd hdn)
  have hupperN : CubeRounding.side n d ^ 3 ≤ n * d ^ 2 := by
    calc
      CubeRounding.side n d ^ 3 = (CubeRounding.blocks n d ^ 3 * d) * d ^ 2 := by
        dsimp [CubeRounding.side]
        ring
      _ ≤ n * d ^ 2 := hpack
  have hupper : (CubeRounding.side n d : ℝ) ^ 3 ≤ (n : ℝ) * (d : ℝ) ^ 2 := by
    exact_mod_cast hupperN
  have hlower : (n : ℝ) * (d : ℝ) ^ 2 ≤ (2 * (CubeRounding.side n d : ℝ)) ^ 3 := by
    have h := (CubeRounding.cube_scale hd hdn).le
    have hR : (n : ℝ) * (d : ℝ) ^ 2 ≤ 8 * (CubeRounding.side n d : ℝ) ^ 3 := by
      exact_mod_cast h
    nlinarith only [hR]
  have hu := Real.rpow_le_rpow (by positivity) hupper (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hl := Real.rpow_le_rpow (by positivity) hlower (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [cube_root _ (by positivity), volume_power n d hn α hpower] at hu
  rw [cube_root _ (by positivity), volume_power n d hn α hpower] at hl
  exact ⟨by linarith only [hl], hu⟩

/-- The paper's fixed alpha in [0,1] supplies the reindexing theorem's
positive two-sided growth hypothesis, including its integer rounding. -/
theorem fixed_power_family (d : ℕ → ℕ) (α : ℝ) (hα : 0 ≤ α)
    (hdim : ∀ᶠ n : ℕ in Filter.atTop, 0 < d n ∧ d n ≤ n)
    (hpower : ∀ᶠ n : ℕ in Filter.atTop, (d n : ℝ) = (n : ℝ) ^ α) :
    0 < (1 + 2 * α) / 3 ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        (1 / 2 : ℝ) * (n : ℝ) ^ ((1 + 2 * α) / 3) ≤ CubeRounding.side n (d n) ∧
        (CubeRounding.side n (d n) : ℝ) ≤ 1 * (n : ℝ) ^ ((1 + 2 * α) / 3) := by
  refine ⟨by linarith, ?_⟩
  filter_upwards [hdim, hpower] with n hd hp
  simpa only [one_mul] using side_power_bounds hd.1 hd.2 α hp

private theorem ideal_cube (n : ℕ) (hn : 0 < n) (α : ℝ) :
    ((n : ℝ) ^ ((1 + 2 * α) / 3)) ^ (3 : ℕ) = (n : ℝ) * ((n : ℝ) ^ α) ^ 2 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hl : ((n : ℝ) ^ ((1 + 2 * α) / 3)) ^ (3 : ℕ) = (n : ℝ) ^ (1 + 2 * α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnR.le]
    congr 1
    ring
  have hr : ((n : ℝ) ^ α) ^ (2 : ℕ) = (n : ℝ) ^ (2 * α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnR.le]
    congr 1
    ring
  rw [hl, hr, Real.rpow_add hnR, Real.rpow_one]

/-- Robust power-law bounds allow integer flooring/ceiling of d. They avoid
requiring a fractional real power to be an integer at every source size. -/
theorem rounded_side_power_bounds {n d : ℕ} (hd : 0 < d) (hdn : d ≤ n)
    (α : ℝ) (hlo : (n : ℝ) ^ α / 2 ≤ d) (hhi : (d : ℝ) ≤ 2 * (n : ℝ) ^ α) :
    (1 / 4 : ℝ) * (n : ℝ) ^ ((1 + 2 * α) / 3) ≤ CubeRounding.side n d ∧
      (CubeRounding.side n d : ℝ) ≤ 2 * (n : ℝ) ^ ((1 + 2 * α) / 3) := by
  have hn : 0 < n := lt_of_lt_of_le hd hdn
  let x : ℝ := (n : ℝ) ^ α
  let y : ℝ := (n : ℝ) ^ ((1 + 2 * α) / 3)
  let K : ℝ := CubeRounding.side n d
  have hx : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hy : 0 ≤ y := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hK : 0 ≤ K := Nat.cast_nonneg _
  have hycube : y ^ 3 = (n : ℝ) * x ^ 2 := ideal_cube n hn α
  have hpack := Nat.mul_le_mul_right (d ^ 2) (CubeRounding.pack hd hdn)
  have hupperN : CubeRounding.side n d ^ 3 ≤ n * d ^ 2 := by
    calc
      CubeRounding.side n d ^ 3 = (CubeRounding.blocks n d ^ 3 * d) * d ^ 2 := by
        dsimp [CubeRounding.side]
        ring
      _ ≤ n * d ^ 2 := hpack
  have hu : K ^ 3 ≤ (n : ℝ) * (d : ℝ) ^ 2 := by
    dsimp [K]
    exact_mod_cast hupperN
  have hl : (n : ℝ) * (d : ℝ) ^ 2 ≤ 8 * K ^ 3 := by
    dsimp [K]
    exact_mod_cast (CubeRounding.cube_scale hd hdn).le
  have hxl : x ≤ 2 * (d : ℝ) := by dsimp [x]; linarith only [hlo]
  have hdl2 := mul_self_le_mul_self hx hxl
  have hdu2 := mul_self_le_mul_self (Nat.cast_nonneg d) hhi
  have hdlV := mul_le_mul_of_nonneg_left hdl2 (Nat.cast_nonneg n)
  have hduV := mul_le_mul_of_nonneg_left hdu2 (Nat.cast_nonneg n)
  change (n : ℝ) * ((d : ℝ) * (d : ℝ)) ≤ (n : ℝ) * ((2 * x) * (2 * x)) at hduV
  have hlowCube : y ^ 3 ≤ (4 * K) ^ 3 := by nlinarith only [hdlV, hl, hycube, pow_nonneg hK 3]
  have hhighCube : K ^ 3 ≤ (2 * y) ^ 3 := by nlinarith only [hduV, hu, hycube, pow_nonneg hy 3]
  have hloRoot := Real.rpow_le_rpow (pow_nonneg hy 3) hlowCube (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hhiRoot := Real.rpow_le_rpow (pow_nonneg hK 3) hhighCube (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [cube_root _ hy, cube_root _ (by positivity)] at hloRoot
  rw [cube_root _ hK, cube_root _ (by positivity)] at hhiRoot
  exact ⟨by change (1 / 4 : ℝ) * y ≤ K; linarith only [hloRoot], hhiRoot⟩

/-- Uniform rounded power-law dimensions imply the exact growth hypothesis
needed for all-target reindexing, with universal constants one-quarter and two. -/
theorem rounded_power_family (d : ℕ → ℕ) (α : ℝ) (hα : 0 ≤ α)
    (hdim : ∀ᶠ n : ℕ in Filter.atTop, 0 < d n ∧ d n ≤ n)
    (hpower : ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) ^ α / 2 ≤ d n ∧ (d n : ℝ) ≤ 2 * (n : ℝ) ^ α) :
    0 < (1 + 2 * α) / 3 ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        (1 / 4 : ℝ) * (n : ℝ) ^ ((1 + 2 * α) / 3) ≤ CubeRounding.side n (d n) ∧
        (CubeRounding.side n (d n) : ℝ) ≤ 2 * (n : ℝ) ^ ((1 + 2 * α) / 3) := by
  refine ⟨by linarith, ?_⟩
  filter_upwards [hdim, hpower] with n hd hp
  exact rounded_side_power_bounds hd.1 hd.2 α hp.1 hp.2

end RectangularMM.DimensionGrowth
