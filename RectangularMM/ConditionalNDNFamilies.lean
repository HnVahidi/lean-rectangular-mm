module
public import RectangularMM.ConditionalNDN
public import RectangularMM.DimensionReindex

@[expose] public section

/-!
# Conditional NDN families at their actual rounded dimensions

The square algorithm at source index n has dimension K(n) and algebra S(n).
These aligned-family results do not claim that K(n)=n or that every target
dimension is covered. The subsequent resizing/reindexing theorem supplies
that additional operational step.
-/

open Filter Asymptotics

universe u

namespace RectangularMM.ConditionalBounds

def SquareFamilyAlong (size : ℕ → ℕ) (S : ℕ → Type u) [∀ n, Semiring (S n)]
    (wordExponent κinput κoutput : ℕ) (time : ℕ → ℕ) : Prop :=
  ∀ᶠ n in atTop, ∃ code : SquareProgram (size n) (S n) wordExponent κinput κoutput,
    code.time = time n

theorem ndnProfile_nonneg (n d : ℕ) (p : ℝ) : 0 ≤ ndnProfile n d p := by
  unfold ndnProfile
  positivity

theorem nat_log_nonneg (n : ℕ) : 0 ≤ Real.log (n : ℝ) := by
  by_cases h : n = 0
  · simp [h]
  · exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))

section Families

variable (S State Payload : ℕ → Type u)
variable [∀ n, Semiring (S n)] [∀ n, Fintype (S n)] [∀ n, Fintype (Payload n)]
variable (d time : ℕ → ℕ)
variable (κ κsquare κoutput a b C e D : ℕ)
variable (hκsquare : 1 ≤ κsquare) (hκoutput : 1 ≤ κoutput) (ha : 0 < a) (hb : 0 < b)
include hκsquare hκoutput ha hb

/-- Literal hardness at the actually constructed (K(n),S(n)) instances gives
a uniform lower profile for every admissible d(n), including the log loss. -/
theorem ndn_family_lower_bound (c p : ℝ) (hc : 0 < c) (hp : 1 ≤ p) (hp' : p ≤ 2)
    (havailable : ∀ᶠ n in atTop,
      Nonempty (NDNInstance n (d n) (time n) κ a b C e (S n) (State n) (Payload n)))
    (layers : ∀ n, List (SortingProtocol.Layer
      (CubeRounding.side n (d n) * CubeRounding.slots n (d n))))
    (hkeys : ∀ᶠ n in atTop, SortingProtocol.Sorts
      (id : Fin (CubeRounding.side n (d n) + 1) → Fin (CubeRounding.side n (d n) + 1)) (layers n))
    (hdepth : ∀ᶠ n in atTop, ((layers n).length + 1 : ℝ) ≤ (D : ℝ) * Real.log (n : ℝ))
    (hhard : ∀ᶠ n in atTop,
      SquareHardness (CubeRounding.side n (d n)) (S n) (ndnWordExponent e C) κsquare κoutput
        (c * (CubeRounding.side n (d n) : ℝ) ^ p)) :
    (fun n => ndnProfile n (d n) p / Real.log (n : ℝ)) =O[atTop]
      (fun n => (time n : ℝ)) := by
  apply isBigO_of_scaled_lower _ _ c (8 * ndnCoefficient κsquare κ κoutput a b C D) hc
  · intro n
    exact div_nonneg (ndnProfile_nonneg n (d n) p) (nat_log_nonneg n)
  · intro n
    exact Nat.cast_nonneg _
  · filter_upwards [havailable, hkeys, hdepth, hhard] with n hi hk hl hh
    obtain ⟨inst⟩ := hi
    exact ndn_power_hardness inst κsquare κoutput hκsquare hκoutput ha hb
      (layers n) hk D hl c p hc.le hp hp' hh

/-- A fast source family produces actual square programs at K(n), on the
same S(n), with the desired epsilon/2 saving. No target-size coverage is
asserted here; that is supplied by operational resizing afterward. -/
theorem ndn_family_saving_aligned (p ε : ℝ) (hp : 1 ≤ p) (hp' : p ≤ 2) (hε : 0 < ε)
    (havailable : ∀ᶠ n in atTop,
      Nonempty (NDNInstance n (d n) (time n) κ a b C e (S n) (State n) (Payload n)))
    (layers : ∀ n, List (SortingProtocol.Layer
      (CubeRounding.side n (d n) * CubeRounding.slots n (d n))))
    (hkeys : ∀ᶠ n in atTop, SortingProtocol.Sorts
      (id : Fin (CubeRounding.side n (d n) + 1) → Fin (CubeRounding.side n (d n) + 1)) (layers n))
    (hdepth : ∀ᶠ n in atTop, ((layers n).length + 1 : ℝ) ≤ (D : ℝ) * Real.log (n : ℝ))
    (hfast : (fun n => (time n : ℝ)) =O[atTop]
      (fun n => ndnProfile n (d n) p * (n : ℝ) ^ (-ε))) :
    ∃ squareTime : ℕ → ℕ,
      SquareFamilyAlong (fun n => CubeRounding.side n (d n)) S
        (ndnWordExponent e C) κsquare κoutput squareTime ∧
      (fun n => (squareTime n : ℝ)) =O[atTop]
        (fun n => (CubeRounding.side n (d n) : ℝ) ^ (p - ε / 2)) := by
  classical
  obtain ⟨A, hA, hbound⟩ := hfast.exists_pos
  let B : ℝ := 96 * ndnCoefficient κsquare κ κoutput a b C D * A / ε
  have hpoint : ∀ᶠ n in atTop,
      ∃ code : SquareProgram (CubeRounding.side n (d n)) (S n)
          (ndnWordExponent e C) κsquare κoutput,
        (code.time : ℝ) ≤ B * (CubeRounding.side n (d n) : ℝ) ^ (p - ε / 2) := by
    filter_upwards [havailable, hkeys, hdepth, hbound.bound] with n hi hk hl ht
    obtain ⟨inst⟩ := hi
    have ht' : (time n : ℝ) ≤ A * (ndnProfile n (d n) p * (n : ℝ) ^ (-ε)) := by
      simpa only [Real.norm_eq_abs,
        abs_of_nonneg (show (0 : ℝ) ≤ (time n : ℝ) by positivity),
        abs_of_nonneg (mul_nonneg (ndnProfile_nonneg n (d n) p)
          (Real.rpow_nonneg (Nat.cast_nonneg n) (-ε)))] using ht
    apply ndn_saving_witness inst κsquare κoutput hκsquare hκoutput ha hb
      (layers n) hk D hl A p ε hA.le hp hp' hε
    simpa only [mul_assoc] using ht'
  let squareTime : ℕ → ℕ := fun n =>
    if h : ∃ code : SquareProgram (CubeRounding.side n (d n)) (S n)
        (ndnWordExponent e C) κsquare κoutput,
        (code.time : ℝ) ≤ B * (CubeRounding.side n (d n) : ℝ) ^ (p - ε / 2)
    then (Classical.choose h).time else 0
  have hchosen (n : ℕ)
      (h : ∃ code : SquareProgram (CubeRounding.side n (d n)) (S n)
        (ndnWordExponent e C) κsquare κoutput,
        (code.time : ℝ) ≤ B * (CubeRounding.side n (d n) : ℝ) ^ (p - ε / 2)) :
      squareTime n = (Classical.choose h).time := by
    simp [squareTime, h]
  refine ⟨squareTime, ?_, ?_⟩
  · filter_upwards [hpoint] with n hn
    exact ⟨Classical.choose hn, (hchosen n hn).symm⟩
  · apply Asymptotics.IsBigO.of_bound B
    filter_upwards [hpoint] with n hn
    have h := Classical.choose_spec hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    rw [abs_of_nonneg (show (0 : ℝ) ≤ (squareTime n : ℝ) by positivity),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    simpa only [hchosen n hn] using h

end Families

end RectangularMM.ConditionalBounds
