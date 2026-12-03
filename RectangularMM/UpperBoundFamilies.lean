module

public import RectangularMM.DNDUpperBound
public import RectangularMM.SquarePadding
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! # Uniform upper-bound rates for the actual constructed algorithms
The functions on the left below are the exact finite protocol round formulas.
Only the cited square and aggregation primitive rates are hypotheses. Balance
constants and real exponents are fixed, and each cited Big-O hypothesis is
uniform in n along any chosen dimension family d(n). The finite real bounds
also give explicit joint n,d constants. Field specializations retain positive slack.
-/

open Filter Asymptotics

namespace RectangularMM.UpperBoundFamilies

theorem isBigO_of_eventually_nonneg_le (f g : ℕ → ℝ)
    (hf : ∀ᶠ n in atTop, 0 ≤ f n) (hfg : ∀ᶠ n in atTop, f n ≤ g n) :
    f =O[atTop] g := by
  apply Asymptotics.IsBigO.of_bound 1
  filter_upwards [hf, hfg] with n hnonneg hle
  have hg := hnonneg.trans hle
  simpa only [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg hg, one_mul] using hle

theorem nat_le_rpow (d : ℕ) (hd : 1 ≤ d) (p : ℝ) (hp : 1 ≤ p) :
    (d : ℝ) ≤ (d : ℝ) ^ p := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hdR hp

/-- Explicit joint n,d bound from pointwise cited primitive constants. -/
theorem dnd_real_bound (n d squareTime aggregationTime κ κin κout : ℕ)
    (hn : 1 ≤ n) (hd : 1 ≤ d) (p : ℝ) (hp : 1 ≤ p)
    (C_sq C_agg : ℝ) (hC_sq : 0 ≤ C_sq) (hC_agg : 0 ≤ C_agg)
    (hsquare : (squareTime : ℝ) ≤ C_sq * (d : ℝ) ^ p)
    (haggregation : (aggregationTime : ℝ) ≤ C_agg * ((d : ℝ) + Real.log (n : ℝ))) :
    (DNDUpperBound.rounds d κ κin κout squareTime aggregationTime : ℝ) ≤
      (((4 * κ + 8 * κin + 4 * κout + 4 : ℕ) : ℝ) + 4 * C_sq + 4 * C_agg) *
        ((d : ℝ) ^ p + Real.log (n : ℝ)) := by
  let K := 4 * κ + 8 * κin + 4 * κout + 4
  have hround : (DNDUpperBound.rounds d κ κin κout squareTime aggregationTime : ℝ) =
      (K : ℝ) * (d : ℝ) + 4 * (squareTime : ℝ) + 4 * (aggregationTime : ℝ) := by
    rw [DNDUpperBound.rounds_eq]
    simp only [K, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have hdim := mul_le_mul_of_nonneg_left (nat_le_rpow d hd p hp) (Nat.cast_nonneg K)
  have hs := mul_le_mul_of_nonneg_left hsquare (show (0 : ℝ) ≤ 4 by norm_num)
  have ha := mul_le_mul_of_nonneg_left (haggregation.trans
    (mul_le_mul_of_nonneg_left (add_le_add (nat_le_rpow d hd p hp) le_rfl) hC_agg))
      (show (0 : ℝ) ≤ 4 by norm_num)
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hKlog := mul_nonneg (Nat.cast_nonneg K) hlog
  have hSqlog := mul_nonneg hC_sq hlog
  change (DNDUpperBound.rounds d κ κin κout squareTime aggregationTime : ℝ) ≤
    ((K : ℝ) + 4 * C_sq + 4 * C_agg) * ((d : ℝ) ^ p + Real.log (n : ℝ))
  nlinarith only [hround, hdim, hs, ha, hKlog, hSqlog]

theorem square_padding_real_bound (n d squareTime κ κin : ℕ)
    (hn : 1 ≤ n) (hdn : d ≤ n) (p : ℝ) (hp : 1 ≤ p) (C_sq : ℝ)
    (hsquare : (squareTime : ℝ) ≤ C_sq * (n : ℝ) ^ p) :
    (SquarePadding.rounds n d κ κin squareTime : ℝ) ≤
      (4 * ((κ : ℝ) + (κin : ℝ)) + C_sq) * (n : ℝ) ^ p := by
  have hNat := SquarePadding.rounds_le (κ := κ) (κin := κin) (R := squareTime) hdn
  have hround : (SquarePadding.rounds n d κ κin squareTime : ℝ) ≤
      4 * ((κ : ℝ) + (κin : ℝ)) * (n : ℝ) + (squareTime : ℝ) := by exact_mod_cast hNat
  have hdim := mul_le_mul_of_nonneg_left (nat_le_rpow n hn p hp)
    (show (0 : ℝ) ≤ 4 * ((κ : ℝ) + (κin : ℝ)) by positivity)
  nlinarith only [hround, hdim, hsquare]

theorem dimension_isBigO_power (d : ℕ → ℕ) (p : ℝ) (hp : 1 ≤ p)
    (hd : ∀ᶠ n in atTop, 1 ≤ d n) :
    (fun n => (d n : ℝ)) =O[atTop] (fun n => (d n : ℝ) ^ p) := by
  apply isBigO_of_eventually_nonneg_le
  · exact Filter.Eventually.of_forall (fun _ => Nat.cast_nonneg _)
  · filter_upwards [hd] with n hn
    exact nat_le_rpow (d n) hn p hp

theorem power_isBigO_power_add_log (d : ℕ → ℕ) (p : ℝ) :
    (fun n => (d n : ℝ) ^ p) =O[atTop]
      (fun n => (d n : ℝ) ^ p + Real.log (n : ℝ)) := by
  apply isBigO_of_eventually_nonneg_le
  · exact Filter.Eventually.of_forall (fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact le_add_of_nonneg_right (Real.log_nonneg hnR)

theorem dimension_add_log_isBigO_power_add_log (d : ℕ → ℕ) (p : ℝ) (hp : 1 ≤ p)
    (hd : ∀ᶠ n in atTop, 1 ≤ d n) :
    (fun n => (d n : ℝ) + Real.log (n : ℝ)) =O[atTop]
      (fun n => (d n : ℝ) ^ p + Real.log (n : ℝ)) := by
  apply isBigO_of_eventually_nonneg_le
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact add_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hnR)
  · filter_upwards [hd] with n hn
    exact add_le_add (nat_le_rpow (d n) hn p hp) le_rfl

/-- The actual four-phase DND construction has the advertised rate once the
two explicitly cited primitives supply their uniform rates. -/
theorem dnd_rounds_isBigO (d squareTime aggregationTime : ℕ → ℕ)
    (κ κin κout : ℕ) (p : ℝ) (hp : 1 ≤ p)
    (hd : ∀ᶠ n in atTop, 1 ≤ d n)
    (hsquare : (fun n => (squareTime n : ℝ)) =O[atTop] (fun n => (d n : ℝ) ^ p))
    (haggregation : (fun n => (aggregationTime n : ℝ)) =O[atTop]
      (fun n => (d n : ℝ) + Real.log (n : ℝ))) :
    (fun n => (DNDUpperBound.rounds (d n) κ κin κout (squareTime n) (aggregationTime n) : ℝ)) =O[atTop]
      (fun n => (d n : ℝ) ^ p + Real.log (n : ℝ)) := by
  have hpower := power_isBigO_power_add_log d p
  have hdim := (dimension_isBigO_power d p hp hd).trans hpower
  have hs := hsquare.trans hpower
  have ha := haggregation.trans (dimension_add_log_isBigO_power_add_log d p hp hd)
  have htotal := ((hdim.const_mul_left ((4 * κ + 8 * κin + 4 * κout + 4 : ℕ) : ℝ)).add
    (hs.const_mul_left 4)).add (ha.const_mul_left 4)
  apply htotal.congr_left
  intro n
  rw [DNDUpperBound.rounds_eq]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]

theorem dnd_semiring_rounds_isBigO (d squareTime aggregationTime : ℕ → ℕ)
    (κ κin κout : ℕ) (hd : ∀ᶠ n in atTop, 1 ≤ d n)
    (hsquare : (fun n => (squareTime n : ℝ)) =O[atTop] (fun n => (d n : ℝ) ^ (4 / 3 : ℝ)))
    (haggregation : (fun n => (aggregationTime n : ℝ)) =O[atTop]
      (fun n => (d n : ℝ) + Real.log (n : ℝ))) :
    (fun n => (DNDUpperBound.rounds (d n) κ κin κout (squareTime n) (aggregationTime n) : ℝ)) =O[atTop]
      (fun n => (d n : ℝ) ^ (4 / 3 : ℝ) + Real.log (n : ℝ)) :=
  dnd_rounds_isBigO d squareTime aggregationTime κ κin κout (4 / 3) (by norm_num)
    hd hsquare haggregation

theorem field_exponent_ge_one (ω η : ℝ) (hω : 2 ≤ ω) (hη : 0 < η) :
    1 ≤ 2 - 2 / ω + η := by
  have hωpos : 0 < ω := by linarith
  have hdiv : 2 / ω ≤ 1 := (div_le_iff₀ hωpos).mpr (by simpa using hω)
  linarith

theorem dnd_field_rounds_isBigO (d squareTime aggregationTime : ℕ → ℕ)
    (κ κin κout : ℕ) (ω η : ℝ) (hω : 2 ≤ ω) (hη : 0 < η)
    (hd : ∀ᶠ n in atTop, 1 ≤ d n)
    (hsquare : (fun n => (squareTime n : ℝ)) =O[atTop]
      (fun n => (d n : ℝ) ^ (2 - 2 / ω + η)))
    (haggregation : (fun n => (aggregationTime n : ℝ)) =O[atTop]
      (fun n => (d n : ℝ) + Real.log (n : ℝ))) :
    (fun n => (DNDUpperBound.rounds (d n) κ κin κout (squareTime n) (aggregationTime n) : ℝ)) =O[atTop]
      (fun n => (d n : ℝ) ^ (2 - 2 / ω + η) + Real.log (n : ℝ)) :=
  dnd_rounds_isBigO d squareTime aggregationTime κ κin κout (2 - 2 / ω + η)
    (field_exponent_ge_one ω η hω hη) hd hsquare haggregation

/-- The actual square-padding construction adds only a uniform linear term.
It does not route the n-squared padding entries. -/
theorem square_padding_rounds_isBigO (d squareTime : ℕ → ℕ) (κ κin : ℕ)
    (p : ℝ) (hp : 1 ≤ p) (hdn : ∀ᶠ n in atTop, d n ≤ n)
    (hsquare : (fun n => (squareTime n : ℝ)) =O[atTop] (fun n => (n : ℝ) ^ p)) :
    (fun n => (SquarePadding.rounds n (d n) κ κin (squareTime n) : ℝ)) =O[atTop]
      (fun n => (n : ℝ) ^ p) := by
  have hnat := dimension_isBigO_power (fun n => n) p hp (eventually_ge_atTop 1)
  have hd : (fun n => (d n : ℝ)) =O[atTop] (fun n => (n : ℝ)) := by
    apply isBigO_of_eventually_nonneg_le
    · exact Filter.Eventually.of_forall (fun _ => Nat.cast_nonneg _)
    · filter_upwards [hdn] with n hn
      exact_mod_cast hn
  have hdim := hd.trans hnat
  have htotal := ((hdim.const_mul_left (4 * (κ : ℝ))).add
    (hnat.const_mul_left (4 * (κin : ℝ)))).add hsquare
  apply htotal.congr_left
  intro n
  simp only [SquarePadding.rounds, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, mul_assoc]

theorem ndn_field_square_rounds_isBigO (d squareTime : ℕ → ℕ) (κ κin : ℕ)
    (ω η : ℝ) (hω : 2 ≤ ω) (hη : 0 < η) (hdn : ∀ᶠ n in atTop, d n ≤ n)
    (hsquare : (fun n => (squareTime n : ℝ)) =O[atTop]
      (fun n => (n : ℝ) ^ (2 - 2 / ω + η))) :
    (fun n => (SquarePadding.rounds n (d n) κ κin (squareTime n) : ℝ)) =O[atTop]
      (fun n => (n : ℝ) ^ (2 - 2 / ω + η)) :=
  square_padding_rounds_isBigO d squareTime κ κin (2 - 2 / ω + η)
    (field_exponent_ge_one ω η hω hη) hdn hsquare

theorem ndn_current_square_rounds_isBigO (d squareTime : ℕ → ℕ) (κ κin : ℕ)
    (η : ℝ) (hη : 0 < η) (hdn : ∀ᶠ n in atTop, d n ≤ n)
    (hsquare : (fun n => (squareTime n : ℝ)) =O[atTop]
      (fun n => (n : ℝ) ^ (10 / 9 + η))) :
    (fun n => (SquarePadding.rounds n (d n) κ κin (squareTime n) : ℝ)) =O[atTop]
      (fun n => (n : ℝ) ^ (10 / 9 + η)) :=
  square_padding_rounds_isBigO d squareTime κ κin (10 / 9 + η) (by linarith) hdn hsquare

/-- Connect a selected algorithm family's recorded round count to the exact
construction formula, ignoring only finitely many out-of-domain indices. -/
theorem isBigO_of_eventually_eq_nat (time cost : ℕ → ℕ) (target : ℕ → ℝ)
    (heq : ∀ᶠ n in atTop, time n = cost n)
    (hcost : (fun n => (cost n : ℝ)) =O[atTop] target) :
    (fun n => (time n : ℝ)) =O[atTop] target := by
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hcost
  apply Asymptotics.IsBigO.of_bound C
  filter_upwards [heq, hC] with n hn hbound
  simpa only [hn] using hbound

end RectangularMM.UpperBoundFamilies
