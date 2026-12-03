module
public import RectangularMM.ConditionalNDNFamilies
public import RectangularMM.DimensionReindex
public import RectangularMM.SquareResizing
public import RectangularMM.DimensionGrowth

@[expose] public section

/-!
# Filling all target dimensions with actual resized programs

The dimension selector depends only on public size functions. Resizing is the
constructed SquareResizing protocol, and its linear overhead is absorbed using
the direct lower bound for the actual source square program. Algebras are
explicitly reindexed as S(index m), never identified with S(m).
-/

open Filter Asymptotics

universe u

namespace RectangularMM.ConditionalBounds

theorem SquareProgram.resized_witness
    {m N c e w κinput κoutput : ℕ} {S : Type u} [Semiring S] [Fintype S]
    (code : SquareProgram N S w κinput κoutput)
    (hm : 2 ≤ m) (hmN : m ≤ N) (hNm : N ≤ c * m) (hscale : N ≤ m ^ 2)
    (hscalar : Fintype.card S ≤ N ^ e)
    (hκinput : 1 ≤ κinput) (hκoutput : 1 ≤ κoutput) :
    ∃ resized : SquareProgram m S (2 * (e + w + 4)) κinput κoutput,
      resized.time ≤ SquareResizing.resizeConstant c κinput κinput κoutput κoutput * m +
        (c * c) * code.time := by
  obtain ⟨physical, _howner, hout, hword, htime⟩ :=
    SquareResizing.exists_resized_algorithm code.toMatrixAlgorithm hm hmN hNm hscale hscalar
      code.toMatrixAlgorithm_word code.inputA_bound code.inputB_bound code.toMatrixAlgorithm_output
      (fun i _ => i) (fun i _ => i) (fun i _ => i)
      (rowOwner_balanced m κinput hκinput) (rowOwner_balanced m κinput hκinput)
      (rowOwner_balanced m κoutput hκoutput)
  exact ⟨SquareProgram.ofMatrixAlgorithm physical
    (rowOwner_balanced m κinput hκinput) (rowOwner_balanced m κinput hκinput) hout hword, htime⟩

def resizeFactor (c κinput κoutput b w : ℕ) : ℕ :=
  SquareResizing.resizeConstant c κinput κinput κoutput κoutput * (4 * b * (w + 2)) + c * c

/-- The source square algorithm's own lower bound absorbs the resizing term.
No lower estimate for its runtime is added as an assumption. -/
theorem SquareProgram.resized_absorbed
    {m N c e w κinput κoutput a b : ℕ} {S : Type u} [Semiring S] [Fintype S]
    (code : SquareProgram N S w κinput κoutput)
    (hm : 2 ≤ m) (hmN : m ≤ N) (hNm : N ≤ c * m) (hscale : N ≤ m ^ 2)
    (hlarge : 8 * κinput * κinput ≤ N)
    (hscalar : Fintype.card S ≤ N ^ e)
    (hκinput : 1 ≤ κinput) (hκoutput : 1 ≤ κoutput)
    (ha : 0 < a) (hb : 0 < b) (halphabet : N ^ a ≤ Fintype.card S ^ b) :
    ∃ resized : SquareProgram m S (2 * (e + w + 4)) κinput κoutput,
      resized.time ≤ resizeFactor c κinput κoutput b w * code.time := by
  have hN : 1 < N := by omega
  have hdim : N ≤ 4 * b * (w + 2) * code.time :=
    SquareResizing.square_dimension_le_rounds code.toMatrixAlgorithm hN hlarge
      code.inputA_bound code.inputB_bound ha hb halphabet code.toMatrixAlgorithm_word
  obtain ⟨resized, htime⟩ :=
    code.resized_witness hm hmN hNm hscale hscalar hκinput hκoutput
  refine ⟨resized, ?_⟩
  have hmTime := Nat.mul_le_mul_left
    (SquareResizing.resizeConstant c κinput κinput κoutput κoutput) (hmN.trans hdim)
  unfold resizeFactor
  nlinarith only [htime, hmTime]

/-- Comparable dimensions preserve every fixed real-power profile, including
negative exponents. The constant is uniform in the target dimension. -/
theorem comparable_rpow (m N c : ℕ) (hm : 0 < m) (hmN : m ≤ N) (hNm : N ≤ c * m)
    (q : ℝ) :
    (N : ℝ) ^ q ≤ max 1 ((c : ℝ) ^ q) * (m : ℝ) ^ q := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hmNR : (m : ℝ) ≤ N := by exact_mod_cast hmN
  by_cases hq : 0 ≤ q
  · have hNmR : (N : ℝ) ≤ (c : ℝ) * (m : ℝ) := by exact_mod_cast hNm
    have hp := Real.rpow_le_rpow (Nat.cast_nonneg N) hNmR hq
    rw [Real.mul_rpow (Nat.cast_nonneg c) (Nat.cast_nonneg m)] at hp
    exact hp.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg (Nat.cast_nonneg m) _))
  · have hp := Real.rpow_le_rpow_of_nonpos hmR hmNR (le_of_not_ge hq)
    exact hp.trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (le_max_left (1 : ℝ) ((c : ℝ) ^ q)) (Real.rpow_nonneg (Nat.cast_nonneg m) _))

/-- An actual square family at polynomially spaced dimensions is converted
to actual programs at every sufficiently large target size. The same source
algebras are retained through the public index selection. -/
theorem square_family_all_sizes
    (K : ℕ → ℕ) (S : ℕ → Type u) [∀ n, Semiring (S n)] [∀ n, Fintype (S n)]
    (time : ℕ → ℕ) (w e κinput κoutput a b : ℕ)
    (hκinput : 1 ≤ κinput) (hκoutput : 1 ≤ κoutput) (ha : 0 < a) (hb : 0 < b)
    (q γ c₁ c₂ : ℝ) (hγ : 0 < γ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hgrowth : ∀ᶠ n : ℕ in atTop,
      c₁ * (n : ℝ) ^ γ ≤ (K n : ℝ) ∧ (K n : ℝ) ≤ c₂ * (n : ℝ) ^ γ)
    (hprograms : SquareFamilyAlong K S w κinput κoutput time)
    (halphabet : ∀ᶠ n in atTop,
      (K n) ^ a ≤ Fintype.card (S n) ^ b ∧ Fintype.card (S n) ≤ (K n) ^ e)
    (hrate : (fun n => (time n : ℝ)) =O[atTop] (fun n => (K n : ℝ) ^ q)) :
    ∃ index : ℕ → ℕ, Tendsto index atTop atTop ∧
      ∃ targetTime : ℕ → ℕ,
        SquareFamily (fun m => S (index m)) (2 * (e + w + 4)) κinput κoutput targetTime ∧
        (fun m => (targetTime m : ℝ)) =O[atTop] (fun m : ℕ => (m : ℝ) ^ q) ∧
        ∀ᶠ m in atTop,
          m ^ a ≤ Fintype.card (S (index m)) ^ b ∧
            Fintype.card (S (index m)) ≤ m ^ (2 * e) := by
  classical
  obtain ⟨index, hindex, c, hc, hcover⟩ :=
    DimensionReindex.exists_polynomial_selector K γ c₁ c₂ hγ hc₁ hc₂ hgrowth
  obtain ⟨A, hA, hbound⟩ := hrate.exists_pos
  let F := resizeFactor c κinput κoutput b w
  let B : ℝ := (F : ℝ) * A * max 1 ((c : ℝ) ^ q)
  have hpoint : ∀ᶠ m in atTop,
      ∃ code : SquareProgram m (S (index m)) (2 * (e + w + 4)) κinput κoutput,
        (code.time : ℝ) ≤ B * (m : ℝ) ^ q ∧
        m ^ a ≤ Fintype.card (S (index m)) ^ b ∧
        Fintype.card (S (index m)) ≤ m ^ (2 * e) := by
    filter_upwards [hindex.eventually hprograms, hindex.eventually halphabet,
      hindex.eventually hbound.bound, hcover,
      eventually_ge_atTop (max 2 (max c (8 * κinput * κinput)))] with m hcode hscalar htime hsize hm
    obtain ⟨code, hcodeTime⟩ := hcode
    have hm2 : 2 ≤ m := by omega
    have hscale : K (index m) ≤ m ^ 2 := by
      have hc_m : c ≤ m := by omega
      exact hsize.2.trans (by simpa only [pow_two] using Nat.mul_le_mul_right m hc_m)
    have hlarge : 8 * κinput * κinput ≤ K (index m) := by omega
    obtain ⟨resized, hresize⟩ :=
      code.resized_absorbed hm2 hsize.1 hsize.2 hscale hlarge hscalar.2
        hκinput hκoutput ha hb hscalar.1
    have htime' : (time (index m) : ℝ) ≤ A * (K (index m) : ℝ) ^ q := by
      simpa only [Real.norm_eq_abs,
        abs_of_nonneg (show (0 : ℝ) ≤ (time (index m) : ℝ) by positivity),
        abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using htime
    have hsource : (code.time : ℝ) ≤ A * (K (index m) : ℝ) ^ q := by
      simpa only [hcodeTime] using htime'
    have hresizeR : (resized.time : ℝ) ≤ (F : ℝ) * (code.time : ℝ) := by exact_mod_cast hresize
    have hp := comparable_rpow m (K (index m)) c (by omega) hsize.1 hsize.2 q
    refine ⟨resized, ?_, SquareResizing.alphabet_transfer hsize.1 hscale hscalar.1 hscalar.2⟩
    calc
      _ ≤ (F : ℝ) * (code.time : ℝ) := hresizeR
      _ ≤ (F : ℝ) * (A * (K (index m) : ℝ) ^ q) :=
        mul_le_mul_of_nonneg_left hsource (Nat.cast_nonneg _)
      _ ≤ (F : ℝ) * (A * (max 1 ((c : ℝ) ^ q) * (m : ℝ) ^ q)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hA.le) (Nat.cast_nonneg _)
      _ = _ := by unfold B; ring
  let targetTime : ℕ → ℕ := fun m =>
    if h : ∃ code : SquareProgram m (S (index m)) (2 * (e + w + 4)) κinput κoutput,
        (code.time : ℝ) ≤ B * (m : ℝ) ^ q ∧
        m ^ a ≤ Fintype.card (S (index m)) ^ b ∧
        Fintype.card (S (index m)) ≤ m ^ (2 * e)
    then (Classical.choose h).time else 0
  have hchosen (m : ℕ)
      (h : ∃ code : SquareProgram m (S (index m)) (2 * (e + w + 4)) κinput κoutput,
        (code.time : ℝ) ≤ B * (m : ℝ) ^ q ∧
        m ^ a ≤ Fintype.card (S (index m)) ^ b ∧
        Fintype.card (S (index m)) ≤ m ^ (2 * e)) :
      targetTime m = (Classical.choose h).time := by simp only [targetTime, dite_eq_left h]
  refine ⟨index, hindex, targetTime, ?_, ?_, ?_⟩
  · filter_upwards [hpoint] with m hm
    exact ⟨Classical.choose hm, (hchosen m hm).symm⟩
  · apply Asymptotics.IsBigO.of_bound B
    filter_upwards [hpoint] with m hm
    have h := (Classical.choose_spec hm).1
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    rw [abs_of_nonneg (show (0 : ℝ) ≤ (targetTime m : ℝ) by positivity),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) q)]
    simpa only [hchosen m hm] using h
  · filter_upwards [hpoint] with m hm
    exact (Classical.choose_spec hm).2


section NDNFamilies

variable (S State Payload : ℕ → Type u)
variable [∀ n, Semiring (S n)] [∀ n, Fintype (S n)] [∀ n, Fintype (Payload n)]
variable (d time : ℕ → ℕ) (κ κsquare κoutput a b C e D : ℕ)
variable (hκsquare : 1 ≤ κsquare) (hκoutput : 1 ≤ κoutput) (ha : 0 < a) (hb : 0 < b)
include hκsquare hκoutput ha hb

/-- A fast NDN family yields actual square programs at every sufficiently
large target dimension, under explicit regular growth of the rounded side.
The algebra at target m is the source algebra S(index m). -/
theorem ndn_family_saving_all_sizes (p ε : ℝ) (hp : 1 ≤ p) (hp' : p ≤ 2) (hε : 0 < ε)
    (havailable : ∀ᶠ n in atTop,
      Nonempty (NDNInstance n (d n) (time n) κ a b C e (S n) (State n) (Payload n)))
    (layers : ∀ n, List (SortingProtocol.Layer
      (CubeRounding.side n (d n) * CubeRounding.slots n (d n))))
    (hkeys : ∀ᶠ n in atTop, SortingProtocol.Sorts
      (id : Fin (CubeRounding.side n (d n) + 1) → Fin (CubeRounding.side n (d n) + 1)) (layers n))
    (hdepth : ∀ᶠ n in atTop, ((layers n).length + 1 : ℝ) ≤ (D : ℝ) * Real.log (n : ℝ))
    (hfast : (fun n => (time n : ℝ)) =O[atTop]
      (fun n => ndnProfile n (d n) p * (n : ℝ) ^ (-ε)))
    (γ c₁ c₂ : ℝ) (hγ : 0 < γ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hgrowth : ∀ᶠ n : ℕ in atTop,
      c₁ * (n : ℝ) ^ γ ≤ (CubeRounding.side n (d n) : ℝ) ∧
        (CubeRounding.side n (d n) : ℝ) ≤ c₂ * (n : ℝ) ^ γ) :
    ∃ index : ℕ → ℕ, Tendsto index atTop atTop ∧
      ∃ targetTime : ℕ → ℕ,
        SquareFamily (fun m => S (index m))
          (2 * (6 * e + ndnWordExponent e C + 4)) κsquare κoutput targetTime ∧
        (fun m => (targetTime m : ℝ)) =O[atTop]
          (fun m : ℕ => (m : ℝ) ^ (p - ε / 2)) ∧
        ∀ᶠ m in atTop,
          m ^ a ≤ Fintype.card (S (index m)) ^ b ∧
            Fintype.card (S (index m)) ≤ m ^ (12 * e) := by
  obtain ⟨sourceTime, hprograms, hrate⟩ :=
    ndn_family_saving_aligned S State Payload d time κ κsquare κoutput a b C e D
      hκsquare hκoutput ha hb p ε hp hp' hε havailable layers hkeys hdepth hfast
  have halphabet : ∀ᶠ n in atTop,
      CubeRounding.side n (d n) ^ a ≤ Fintype.card (S n) ^ b ∧
        Fintype.card (S n) ≤ CubeRounding.side n (d n) ^ (6 * e) := by
    filter_upwards [havailable] with n hn
    obtain ⟨inst⟩ := hn
    exact CubeRounding.alphabet_scale inst.d_pos inst.d_le_n inst.side_ge_two
      inst.alphabet_lower inst.alphabet_upper
  simpa only [show 2 * (6 * e) = 12 * e by omega] using
    square_family_all_sizes (fun n => CubeRounding.side n (d n)) S sourceTime
      (ndnWordExponent e C) (6 * e) κsquare κoutput a b
      hκsquare hκoutput ha hb (p - ε / 2) γ c₁ c₂ hγ hc₁ hc₂ hgrowth
      hprograms halphabet hrate

/-- Integer-rounded d approximately n^alpha supplies the regular-growth
premise, without requiring fractional powers to be natural numbers. -/
theorem ndn_family_saving_rounded_power (p ε α : ℝ)
    (hp : 1 ≤ p) (hp' : p ≤ 2) (hε : 0 < ε) (hα : 0 ≤ α)
    (havailable : ∀ᶠ n in atTop,
      Nonempty (NDNInstance n (d n) (time n) κ a b C e (S n) (State n) (Payload n)))
    (layers : ∀ n, List (SortingProtocol.Layer
      (CubeRounding.side n (d n) * CubeRounding.slots n (d n))))
    (hkeys : ∀ᶠ n in atTop, SortingProtocol.Sorts
      (id : Fin (CubeRounding.side n (d n) + 1) → Fin (CubeRounding.side n (d n) + 1)) (layers n))
    (hdepth : ∀ᶠ n in atTop, ((layers n).length + 1 : ℝ) ≤ (D : ℝ) * Real.log (n : ℝ))
    (hfast : (fun n => (time n : ℝ)) =O[atTop]
      (fun n => ndnProfile n (d n) p * (n : ℝ) ^ (-ε)))
    (hpower : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ α / 2 ≤ d n ∧ (d n : ℝ) ≤ 2 * (n : ℝ) ^ α) :
    ∃ index : ℕ → ℕ, Tendsto index atTop atTop ∧
      ∃ targetTime : ℕ → ℕ,
        SquareFamily (fun m => S (index m))
          (2 * (6 * e + ndnWordExponent e C + 4)) κsquare κoutput targetTime ∧
        (fun m => (targetTime m : ℝ)) =O[atTop]
          (fun m : ℕ => (m : ℝ) ^ (p - ε / 2)) ∧
        ∀ᶠ m in atTop,
          m ^ a ≤ Fintype.card (S (index m)) ^ b ∧
            Fintype.card (S (index m)) ≤ m ^ (12 * e) := by
  have hdim : ∀ᶠ n in atTop, 0 < d n ∧ d n ≤ n := by
    filter_upwards [havailable] with n hn
    obtain ⟨inst⟩ := hn
    exact ⟨inst.d_pos, inst.d_le_n⟩
  obtain ⟨hγ, hgrowth⟩ := DimensionGrowth.rounded_power_family d α hα hdim hpower
  exact ndn_family_saving_all_sizes S State Payload d time κ κsquare κoutput a b C e D
    hκsquare hκoutput ha hb p ε hp hp' hε havailable layers hkeys hdepth hfast
    ((1 + 2 * α) / 3) (1 / 4) 2 hγ (by norm_num) (by norm_num) hgrowth

end NDNFamilies


end RectangularMM.ConditionalBounds
