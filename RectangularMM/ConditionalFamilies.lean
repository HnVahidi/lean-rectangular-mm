module
public import RectangularMM.ConditionalBounds

@[expose] public section

/-!
# Uniform asymptotic consequences of actual oracle families

All constants below are fixed independently of n and d(n). The algebra S(n)
is an explicit family, and square hardness is required for that same family.
A square-program family means actual correct local programs for all sufficiently
large n, not a scalar runtime assertion. The lower-bound statement uses Mathlib's
Big-O with the lower-bound profile on the left, i.e. time is Big-Omega(profile).
-/

open Filter Asymptotics

universe u

namespace RectangularMM.ConditionalBounds

/-- An eventual family of actual correct square programs with the stated
message alphabet and balanced/local input and output conventions. -/
def SquareFamily (S : ℕ → Type u) [∀ n, Semiring (S n)]
    (wordExponent κinput κoutput : ℕ) (time : ℕ → ℕ) : Prop :=
  ∀ᶠ n in atTop, ∃ code : SquareProgram n (S n) wordExponent κinput κoutput,
    code.time = time n

theorem isBigO_of_scaled_lower (f g : ℕ → ℝ) (c K : ℝ) (hc : 0 < c)
    (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n)
    (hbound : ∀ᶠ n in atTop, c * f n ≤ K * g n) :
    f =O[atTop] g := by
  apply Asymptotics.IsBigO.of_bound (K / c)
  filter_upwards [hbound] with n hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hf n), abs_of_nonneg (hg n)]
  calc
    f n ≤ (K * g n) / c := (le_div_iff₀ hc).mpr (by nlinarith only [hn])
    _ = (K / c) * g n := by ring

/-- Positive exponent slack is weakened by an ordinary pointwise comparison;
the DND reduction introduces no logarithmic loss requiring a little-o step. -/
theorem nat_rpow_isBigO (p q : ℝ) (hpq : p ≤ q) :
    (fun n : ℕ => (n : ℝ) ^ p) =O[atTop] (fun n : ℕ => (n : ℝ) ^ q) := by
  apply Asymptotics.IsBigO.of_bound 1
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) p),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) q), one_mul] using
      Real.rpow_le_rpow_of_exponent_le hnR hpq

section Families

variable (S State Payload : ℕ → Type u)
variable [∀ n, Semiring (S n)] [∀ n, Fintype (S n)] [∀ n, Fintype (Payload n)]
variable (d time : ℕ → ℕ)
variable (κ κsquare κoutput a b C e : ℕ)
variable (hκsquare : 1 ≤ κsquare) (hκoutput : 1 ≤ κoutput) (ha : 0 < a) (hb : 0 < b)
include hκsquare hκoutput ha hb

/-- Literal square power hardness yields the literal rectangular lower-bound
scale, uniformly for arbitrary d(n) in the range specified by DNDInstance. -/
theorem dnd_family_lower_bound (c p : ℝ) (hc : 0 < c)
    (havailable : ∀ᶠ n in atTop,
      Nonempty (DNDInstance n (d n) (time n) κ a b C e (S n) (State n) (Payload n)))
    (hhard : ∀ᶠ n in atTop,
      SquareHardness n (S n) (e + C + 5) κsquare κoutput (c * (n : ℝ) ^ p)) :
    (fun n => (d n : ℝ) ^ 2 / (n : ℝ) ^ (2 - p)) =O[atTop]
      (fun n => (time n : ℝ)) := by
  apply isBigO_of_scaled_lower _ _ c (4 * (DNDReduction.costConstant κsquare κ κoutput b C : ℝ)) hc
  · intro n
    exact div_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  · intro n
    exact Nat.cast_nonneg _
  · filter_upwards [havailable, hhard] with n hi hh
    obtain ⟨inst⟩ := hi
    exact dnd_power_hardness inst κsquare κoutput hκsquare hκoutput ha hb c p hh

/-- An asymptotically fast family of actual DND oracles yields an actual square
program family on the same n processors and the same S(n), with the constructed
word exponent. The entire saving epsilon is retained. -/
theorem dnd_family_saving (p ε : ℝ)
    (havailable : ∀ᶠ n in atTop,
      Nonempty (DNDInstance n (d n) (time n) κ a b C e (S n) (State n) (Payload n)))
    (hfast : (fun n => (time n : ℝ)) =O[atTop]
      (fun n => (d n : ℝ) ^ 2 / (n : ℝ) ^ (2 - p + ε))) :
    ∃ squareTime : ℕ → ℕ,
      SquareFamily S (e + C + 5) κsquare κoutput squareTime ∧
      (fun n => (squareTime n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (p - ε)) := by
  classical
  obtain ⟨c, hc, hcbound⟩ := hfast.exists_pos
  let K : ℝ := 4 * (DNDReduction.costConstant κsquare κ κoutput b C : ℝ) * c
  have hpoint : ∀ᶠ n in atTop,
      ∃ code : SquareProgram n (S n) (e + C + 5) κsquare κoutput,
        (code.time : ℝ) ≤ K * (n : ℝ) ^ (p - ε) := by
    filter_upwards [havailable, hcbound.bound] with n hi ht
    obtain ⟨inst⟩ := hi
    have ht' : (time n : ℝ) ≤ c * ((d n : ℝ) ^ 2 / (n : ℝ) ^ (2 - p + ε)) := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ (time n : ℝ) by positivity),
        abs_of_nonneg (div_nonneg (sq_nonneg (d n : ℝ))
          (Real.rpow_nonneg (Nat.cast_nonneg n) (2 - p + ε)))] using ht
    apply dnd_saving_witness inst κsquare κoutput hκsquare hκoutput ha hb c p ε hc.le
    simpa only [mul_div_assoc] using ht'
  let squareTime : ℕ → ℕ := fun n =>
    if h : ∃ code : SquareProgram n (S n) (e + C + 5) κsquare κoutput,
        (code.time : ℝ) ≤ K * (n : ℝ) ^ (p - ε)
    then (Classical.choose h).time else 0
  have hchosen (n : ℕ)
      (h : ∃ code : SquareProgram n (S n) (e + C + 5) κsquare κoutput,
        (code.time : ℝ) ≤ K * (n : ℝ) ^ (p - ε)) :
      squareTime n = (Classical.choose h).time := by
    simp [squareTime, h]
  refine ⟨squareTime, ?_, ?_⟩
  · filter_upwards [hpoint] with n hn
    exact ⟨Classical.choose hn, (hchosen n hn).symm⟩
  · apply Asymptotics.IsBigO.of_bound K
    filter_upwards [hpoint] with n hn
    have h := Classical.choose_spec hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    rw [abs_of_nonneg (show (0 : ℝ) ≤ (squareTime n : ℝ) by positivity),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) (p - ε))]
    simpa only [hchosen n hn] using h

/-- The paper's epsilon/2 conclusion follows from the stronger operational
saving theorem, with no additional parameter restriction. -/
theorem dnd_family_saving_half (p ε : ℝ) (hε : 0 < ε)
    (havailable : ∀ᶠ n in atTop,
      Nonempty (DNDInstance n (d n) (time n) κ a b C e (S n) (State n) (Payload n)))
    (hfast : (fun n => (time n : ℝ)) =O[atTop]
      (fun n => (d n : ℝ) ^ 2 / (n : ℝ) ^ (2 - p + ε))) :
    ∃ squareTime : ℕ → ℕ,
      SquareFamily S (e + C + 5) κsquare κoutput squareTime ∧
      (fun n => (squareTime n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (p - ε / 2)) := by
  obtain ⟨squareTime, hprograms, htime⟩ :=
    dnd_family_saving S State Payload d time κ κsquare κoutput a b C e
      hκsquare hκoutput ha hb p ε havailable hfast
  exact ⟨squareTime, hprograms, htime.trans (nat_rpow_isBigO _ _ (by linarith))⟩

/-- Semiring specialization of the actual-program asymptotic implication. -/
theorem dnd_semiring_family_saving (ε : ℝ) (hε : 0 < ε)
    (havailable : ∀ᶠ n in atTop,
      Nonempty (DNDInstance n (d n) (time n) κ a b C e (S n) (State n) (Payload n)))
    (hfast : (fun n => (time n : ℝ)) =O[atTop]
      (fun n => (d n : ℝ) ^ 2 / (n : ℝ) ^ ((2 : ℝ) / 3 + ε))) :
    ∃ squareTime : ℕ → ℕ,
      SquareFamily S (e + C + 5) κsquare κoutput squareTime ∧
      (fun n => (squareTime n : ℝ)) =O[atTop]
        (fun n : ℕ => (n : ℝ) ^ ((4 : ℝ) / 3 - ε / 2)) := by
  apply dnd_family_saving_half S State Payload d time κ κsquare κoutput a b C e
    hκsquare hκoutput ha hb ((4 : ℝ) / 3) ε hε havailable
  norm_num
  exact hfast

end Families

/-- A weaker, explicitly separate conjecture: no fixed polynomial saving
below p is achieved by any actual square-program family in this model. -/
def SquareNoPolynomialSaving (S : ℕ → Type u) [∀ n, Semiring (S n)]
    (wordExponent κinput κoutput : ℕ) (p : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ¬ ∃ squareTime : ℕ → ℕ,
      SquareFamily S wordExponent κinput κoutput squareTime ∧
      (fun n => (squareTime n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (p - ε))

theorem dnd_no_polynomial_saving
    (S State Payload : ℕ → Type u)
    [∀ n, Semiring (S n)] [∀ n, Fintype (S n)] [∀ n, Fintype (Payload n)]
    (d time : ℕ → ℕ) (κ κsquare κoutput a b C e : ℕ)
    (hκsquare : 1 ≤ κsquare) (hκoutput : 1 ≤ κoutput) (ha : 0 < a) (hb : 0 < b)
    (p ε : ℝ) (hε : 0 < ε)
    (havailable : ∀ᶠ n in atTop,
      Nonempty (DNDInstance n (d n) (time n) κ a b C e (S n) (State n) (Payload n)))
    (hhard : SquareNoPolynomialSaving S (e + C + 5) κsquare κoutput p) :
    ¬ (fun n => (time n : ℝ)) =O[atTop]
      (fun n => (d n : ℝ) ^ 2 / (n : ℝ) ^ (2 - p + ε)) := by
  intro hfast
  exact hhard ε hε (dnd_family_saving S State Payload d time κ κsquare κoutput a b C e
    hκsquare hκoutput ha hb p ε havailable hfast)

theorem dnd_field_family_saving
    (S State Payload : ℕ → Type u)
    [∀ n, Field (S n)] [∀ n, Fintype (S n)] [∀ n, Fintype (Payload n)]
    (d time : ℕ → ℕ) (κ κsquare κoutput a b C e : ℕ)
    (hκsquare : 1 ≤ κsquare) (hκoutput : 1 ≤ κoutput) (ha : 0 < a) (hb : 0 < b)
    (ω ε : ℝ) (_hω : 2 ≤ ω) (hε : 0 < ε)
    (havailable : ∀ᶠ n in atTop,
      Nonempty (DNDInstance n (d n) (time n) κ a b C e (S n) (State n) (Payload n)))
    (hfast : (fun n => (time n : ℝ)) =O[atTop]
      (fun n => (d n : ℝ) ^ 2 / (n : ℝ) ^ (2 / ω + ε))) :
    ∃ squareTime : ℕ → ℕ,
      SquareFamily S (e + C + 5) κsquare κoutput squareTime ∧
      (fun n => (squareTime n : ℝ)) =O[atTop]
        (fun n : ℕ => (n : ℝ) ^ (2 - 2 / ω - ε / 2)) := by
  apply dnd_family_saving_half S State Payload d time κ κsquare κoutput a b C e
    hκsquare hκoutput ha hb (2 - 2 / ω) ε hε havailable
  have he : (2 : ℝ) - (2 - 2 / ω) + ε = 2 / ω + ε := by ring
  simpa only [he] using hfast

end RectangularMM.ConditionalBounds
