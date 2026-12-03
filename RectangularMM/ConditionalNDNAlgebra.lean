module
public import RectangularMM.ConditionalBounds

@[expose] public section

/-!
# Numerical estimates for the rounded NDN reduction

These lemmas only perform the arithmetic used after a concrete reduction has
been constructed. They assert no distributed simulation or square algorithm.
The reduced dimension K and the original algebra remain separate parameters.
-/

namespace RectangularMM.ConditionalBounds

/-- A rounded cubic dimension relation preserves polynomial word alphabets
with a fixed exponent loss, once the reduced dimension is at least two. -/
theorem reduced_dimension_pow_six (n K : ℕ) (hK : 2 ≤ K)
    (hupper : n ≤ 8 * K ^ 3) : n ≤ K ^ 6 := by
  have h8 : 8 ≤ K ^ 3 := by
    have h := Nat.pow_le_pow_left hK 3
    norm_num at h
    exact h
  calc
    n ≤ 8 * K ^ 3 := hupper
    _ ≤ K ^ 3 * K ^ 3 := Nat.mul_le_mul_right _ h8
    _ = K ^ 6 := by rw [← pow_add]

theorem alphabet_reindex_pow_six (n K q w : ℕ) (hK : 2 ≤ K)
    (hupper : n ≤ 8 * K ^ 3) (hq : q ≤ n ^ w) :
    q ≤ K ^ (6 * w) := by
  have h := Nat.pow_le_pow_left (reduced_dimension_pow_six n K hK hupper) w
  exact hq.trans (by simpa only [← pow_mul] using h)

/-- Logarithmic identifiers at the original scale fit the reduced scale with
a uniform factor; no identification of S(n) with S(K) is made. -/
theorem reduced_log_bound (n K : ℕ) (hn : 0 < n) (hK : 2 ≤ K)
    (hupper : n ≤ 8 * K ^ 3) :
    Real.log (n : ℝ) ≤ 6 * Real.log (K : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hpow : (n : ℝ) ≤ (K : ℝ) ^ 6 := by
    exact_mod_cast reduced_dimension_pow_six n K hK hupper
  have h := Real.log_le_log hnR hpow
  simpa only [Real.log_pow, Nat.cast_ofNat] using h

/-- The rectangular exponent profile is exactly a power of the packed cubic
volume divided by the original processor count. -/
theorem ndn_profile_identity (n d : ℕ) (hn : 0 < n) (_hd : 0 < d) (p : ℝ) :
    (n : ℝ) ^ ((p - 2) / 3) * (d : ℝ) ^ (2 * (p + 1) / 3) =
      ((n : ℝ) * (d : ℝ) ^ 2) ^ ((p + 1) / 3) / (n : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnPower : (n : ℝ) ^ ((p - 2) / 3) = (n : ℝ) ^ ((p + 1) / 3) / (n : ℝ) := by
    have he : (p - 2) / 3 = (p + 1) / 3 - 1 := by ring
    rw [he, Real.rpow_sub_one hnR.ne']
  have hdPower : ((d : ℝ) ^ 2) ^ ((p + 1) / 3) = (d : ℝ) ^ (2 * (p + 1) / 3) := by
    rw [← Real.rpow_two, ← Real.rpow_mul (Nat.cast_nonneg d)]
    congr 1
    ring
  rw [hnPower, Real.mul_rpow (Nat.cast_nonneg n) (sq_nonneg (d : ℝ)), hdPower]
  ring

theorem ndn_profile_bound (n d K : ℕ)
    (hn : 0 < n) (hd : 0 < d)
    (hvolume : n * d ^ 2 ≤ 8 * K ^ 3)
    (p : ℝ) (hp : -1 ≤ p) :
    (n : ℝ) ^ ((p - 2) / 3) * (d : ℝ) ^ (2 * (p + 1) / 3) ≤
      (8 : ℝ) ^ ((p + 1) / 3) * (K : ℝ) ^ (p + 1) / (n : ℝ) := by
  have hvol : (n : ℝ) * (d : ℝ) ^ 2 ≤ 8 * (K : ℝ) ^ 3 := by exact_mod_cast hvolume
  have hz : 0 ≤ (p + 1) / 3 := by linarith
  have h := Real.rpow_le_rpow (by positivity : 0 ≤ (n : ℝ) * (d : ℝ) ^ 2) hvol hz
  have hKPower : ((K : ℝ) ^ 3) ^ ((p + 1) / 3) = (K : ℝ) ^ (p + 1) := by
    rw [← Real.rpow_natCast (K : ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg K)]
    congr 1
    ring
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8) (by positivity), hKPower] at h
  rw [ndn_profile_identity n d hn hd p]
  exact div_le_div_of_nonneg_right h (Nat.cast_nonneg n)

/-- A uniform constant eight suffices for the exponent range used by both
semiring and field square benchmarks. -/
theorem ndn_profile_bound_eight (n d K : ℕ)
    (hn : 0 < n) (hd : 0 < d)
    (hvolume : n * d ^ 2 ≤ 8 * K ^ 3)
    (p : ℝ) (hp : -1 ≤ p) (hp' : p ≤ 2) :
    (n : ℝ) ^ ((p - 2) / 3) * (d : ℝ) ^ (2 * (p + 1) / 3) ≤
      8 * (K : ℝ) ^ (p + 1) / (n : ℝ) := by
  have h8 : (8 : ℝ) ^ ((p + 1) / 3) ≤ 8 := by
    have h := Real.rpow_le_rpow_of_exponent_le
      (show (1 : ℝ) ≤ 8 by norm_num) (show (p + 1) / 3 ≤ 1 by linarith)
    simpa only [Real.rpow_one] using h
  exact (ndn_profile_bound n d K hn hd hvolume p hp).trans
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right h8 (Real.rpow_nonneg (Nat.cast_nonneg K) _))
      (Nat.cast_nonneg n))

/-- The logarithmic simulation factor costs at most half of a fixed positive
exponent saving, with an explicit uniform constant. -/
theorem ndn_log_saving_bound (n K : ℕ) (hK : 2 ≤ K) (hKn : K ≤ n)
    (hupper : n ≤ 8 * K ^ 3) (C p ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) :
    C * (K : ℝ) ^ p * (n : ℝ) ^ (-ε) * Real.log (n : ℝ) ≤
      (12 * C / ε) * (K : ℝ) ^ (p - ε / 2) := by
  have hKR : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hKnR : (K : ℝ) ≤ n := by exact_mod_cast hKn
  have hn : 0 < n := by omega
  have hnOne : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hlogN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnOne
  have hnegative := Real.rpow_le_rpow_of_nonpos hKR hKnR (show -ε ≤ 0 by linarith)
  have hlog := reduced_log_bound n K hn hK hupper
  have hhalf : 0 < ε / 2 := by linarith
  have hlogK := Real.log_le_rpow_div (Nat.cast_nonneg K) hhalf
  have hmerge : (K : ℝ) ^ p * (K : ℝ) ^ (-ε) = (K : ℝ) ^ (p - ε) := by
    rw [← Real.rpow_add hKR]
    rfl
  have hmerge' : (K : ℝ) ^ (p - ε) * (K : ℝ) ^ (ε / 2) = (K : ℝ) ^ (p - ε / 2) := by
    rw [← Real.rpow_add hKR]
    congr 1
    ring
  calc
    _ ≤ C * (K : ℝ) ^ p * (K : ℝ) ^ (-ε) * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnegative (by positivity)) hlogN
    _ ≤ C * (K : ℝ) ^ p * (K : ℝ) ^ (-ε) * (6 * Real.log (K : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = 6 * C * ((K : ℝ) ^ p * (K : ℝ) ^ (-ε)) * Real.log (K : ℝ) := by ring
    _ = 6 * C * (K : ℝ) ^ (p - ε) * Real.log (K : ℝ) := by rw [hmerge]
    _ ≤ 6 * C * (K : ℝ) ^ (p - ε) * ((K : ℝ) ^ (ε / 2) / (ε / 2)) :=
      mul_le_mul_of_nonneg_left hlogK (by positivity)
    _ = (12 * C / ε) * ((K : ℝ) ^ (p - ε) * (K : ℝ) ^ (ε / 2)) := by
      field_simp [ne_of_gt hε]
      ring
    _ = _ := by rw [hmerge']

/-- Scalar consequence of a concrete NDN simulation cost. This helper does
not assume or construct a simulation; the operational reduction must supply
its cost inequality separately. -/
theorem ndn_scalar_saving_bound (n d K time R : ℕ)
    (hK : 2 ≤ K) (hKn : K ≤ n) (hd : 0 < d)
    (hupper : n ≤ 8 * K ^ 3) (hvolume : n * d ^ 2 ≤ 8 * K ^ 3)
    (C A p ε : ℝ) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hp : -1 ≤ p) (hp' : p ≤ 2) (hε : 0 < ε)
    (hcost : (R : ℝ) ≤ C * ((n : ℝ) / (K : ℝ)) * (time : ℝ) * Real.log (n : ℝ))
    (hfast : (time : ℝ) ≤ A *
      ((n : ℝ) ^ ((p - 2) / 3) * (d : ℝ) ^ (2 * (p + 1) / 3)) * (n : ℝ) ^ (-ε)) :
    (R : ℝ) ≤ (96 * C * A / ε) * (K : ℝ) ^ (p - ε / 2) := by
  have hn : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hKR : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hlog : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hprofile := ndn_profile_bound_eight n d K hn hd hvolume p hp hp'
  have hfast' : (time : ℝ) ≤ A * (8 * (K : ℝ) ^ (p + 1) / (n : ℝ)) * (n : ℝ) ^ (-ε) :=
    hfast.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hprofile hA) (Real.rpow_nonneg (Nat.cast_nonneg n) _))
  have hcost' : (R : ℝ) ≤ (8 * C * A) * (K : ℝ) ^ p * (n : ℝ) ^ (-ε) * Real.log (n : ℝ) := by
    calc
      _ ≤ C * ((n : ℝ) / (K : ℝ)) * (time : ℝ) * Real.log (n : ℝ) := hcost
      _ ≤ C * ((n : ℝ) / (K : ℝ)) *
          (A * (8 * (K : ℝ) ^ (p + 1) / (n : ℝ)) * (n : ℝ) ^ (-ε)) * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfast' (by positivity)) hlog
      _ = _ := by
        rw [Real.rpow_add_one hKR.ne']
        field_simp [hnR.ne', hKR.ne']
  have h := ndn_log_saving_bound n K hK hKn hupper (8 * C * A) p ε (by positivity) hε
  apply hcost'.trans
  convert h using 1
  ring

/-- The corresponding literal scalar lower bound retains the logarithmic
simulation loss. A square hardness hypothesis belongs to the operational
theorem that supplies the inequality used here. -/
theorem ndn_scalar_lower_bound (n d K time : ℕ)
    (hK : 2 ≤ K) (hKn : K ≤ n) (hd : 0 < d)
    (hvolume : n * d ^ 2 ≤ 8 * K ^ 3)
    (c C p : ℝ) (hc : 0 ≤ c) (hp : -1 ≤ p) (hp' : p ≤ 2)
    (hhard : c * (K : ℝ) ^ p ≤
      C * ((n : ℝ) / (K : ℝ)) * (time : ℝ) * Real.log (n : ℝ)) :
    c * (((n : ℝ) ^ ((p - 2) / 3) * (d : ℝ) ^ (2 * (p + 1) / 3)) /
      Real.log (n : ℝ)) ≤ 8 * C * (time : ℝ) := by
  have hn : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hKR : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hlog : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hpack : c * ((K : ℝ) ^ (p + 1) / (n : ℝ)) ≤
      C * (time : ℝ) * Real.log (n : ℝ) := by
    calc
      _ = (c * (K : ℝ) ^ p) * ((K : ℝ) / (n : ℝ)) := by
        rw [Real.rpow_add_one hKR.ne']
        ring
      _ ≤ (C * ((n : ℝ) / (K : ℝ)) * (time : ℝ) * Real.log (n : ℝ)) *
          ((K : ℝ) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hhard (by positivity)
      _ = _ := by
        field_simp [hnR.ne', hKR.ne']
  have hprofile := mul_le_mul_of_nonneg_left
    (ndn_profile_bound_eight n d K hn hd hvolume p hp hp') hc
  have hscaled := mul_le_mul_of_nonneg_left hpack (show (0 : ℝ) ≤ 8 by norm_num)
  have hfinal : c * ((n : ℝ) ^ ((p - 2) / 3) * (d : ℝ) ^ (2 * (p + 1) / 3)) ≤
      (8 * C * (time : ℝ)) * Real.log (n : ℝ) := by
    calc
      _ ≤ c * (8 * (K : ℝ) ^ (p + 1) / (n : ℝ)) := hprofile
      _ = 8 * (c * ((K : ℝ) ^ (p + 1) / (n : ℝ))) := by ring
      _ ≤ 8 * (C * (time : ℝ) * Real.log (n : ℝ)) := hscaled
      _ = _ := by ring
  rw [← mul_div_assoc]
  exact (div_le_iff₀ hlog).mpr hfinal

end RectangularMM.ConditionalBounds
