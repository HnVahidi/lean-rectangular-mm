module

public import RectangularMM.DistributedLowerBound
public import RectangularMM.DNDLowerBound
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
# Uniform asymptotic lower bounds from exact matrix recovery

The instance structures below contain actual ownership, initial-information,
encoding and decoding data. They do not contain a lower bound as a field.
Incoming encodings are permitted to be arbitrary functions of both operands,
as in the finite theorems; this is a larger class than legal global protocols.

The main family theorems prove the paper's real-valued scales as `IsBigO`
statements with the direction reversed: the target scale is big O of the
round count. Dimensions may be any function of n, not just fixed powers.
Alphabet and balance constants are uniform, and recovery instances are only
required eventually, so no impossible zero-processor instance is assumed.
-/

open scoped BigOperators
open Filter

namespace RectangularMM

/-- A complete finite NDN recovery instance with arbitrary fixed output owners.
The initial-view type may be infinite; locality specifies all initial knowledge. -/
structure NDNRecovery (n d rounds κ a b C : ℕ) (S View Payload : Type*)
    [Semiring S] [Fintype S] [Fintype Payload] where
  owner : Fin n → Fin n → Fin n
  knownA : Fin n → Fin n → Finset (Fin d)
  knownB : Fin n → Finset (Fin d × Fin n)
  knownA_bound : ∀ p, (∑ i, (knownA p i).card) ≤ κ * d
  knownB_bound : ∀ p, (knownB p).card ≤ κ * d
  alphabet_bound : n ^ a ≤ Fintype.card S ^ b
  observation_bound : 1 + n * Fintype.card Payload ≤ n ^ C
  view : Fin n → Matrix (Fin n) (Fin d) S → Matrix (Fin d) (Fin n) S → View
  encode : Fin n → Matrix (Fin n) (Fin d) S → Matrix (Fin d) (Fin n) S →
    Communication.Transcript (Fin n) Payload rounds
  decode : Fin n → View → Communication.Transcript (Fin n) Payload rounds →
    Matrix (Fin n) (Fin n) S
  locality : ∀ p A A' B B',
    (∀ i k, k ∈ knownA p i → A i k = A' i k) →
    (∀ k j, (k, j) ∈ knownB p → B k j = B' k j) → view p A B = view p A' B'
  correct : ∀ p A B i j, owner i j = p →
    decode p (view p A B) (encode p A B) i j = (A * B) i j

/-- The finite bound follows from the supplied recovery data. -/
theorem NDNRecovery.finite_bound
    {n d rounds κ a b C : ℕ} {S View Payload : Type*}
    [Semiring S] [Fintype S] [Fintype Payload]
    (recovery : NDNRecovery n d rounds κ a b C S View Payload)
    (hn : 1 < n) (hd : 0 < d) (hlarge : (8 * κ) * (8 * κ) ≤ n)
    (ha : 0 < a) (hb : 0 < b) :
    a * Nat.sqrt n * min d (Nat.sqrt n) ≤ 8 * b * C * rounds := by
  exact distributed_rectangular_sqrt_round_bound n d κ rounds a b C hn hd hlarge
    recovery.owner recovery.knownA recovery.knownB
    recovery.knownA_bound recovery.knownB_bound ha hb
    recovery.alphabet_bound recovery.observation_bound
    recovery.view recovery.encode recovery.decode recovery.locality recovery.correct

/-- A complete finite DND recovery instance. Initial coordinate sets are
recorded directly as finite sets of positions of the two operands. -/
structure DNDRecovery (n d rounds κ a b C : ℕ) (S View Payload : Type*)
    [Semiring S] [Fintype S] [Fintype Payload] where
  owner : Fin d → Fin d → Fin n
  knownA : Fin n → Finset (Fin d × Fin n)
  knownB : Fin n → Finset (Fin n × Fin d)
  knownA_bound : ∀ p, (knownA p).card ≤ κ * d
  knownB_bound : ∀ p, (knownB p).card ≤ κ * d
  alphabet_bound : n ^ a ≤ Fintype.card S ^ b
  observation_bound : 1 + n * Fintype.card Payload ≤ n ^ C
  view : Fin n → Matrix (Fin d) (Fin n) S → Matrix (Fin n) (Fin d) S → View
  encode : Fin n → Matrix (Fin d) (Fin n) S → Matrix (Fin n) (Fin d) S →
    Communication.Transcript (Fin n) Payload rounds
  decode : Fin n → View → Communication.Transcript (Fin n) Payload rounds →
    Matrix (Fin d) (Fin d) S
  locality : ∀ p A A' B B',
    (∀ i k, (i, k) ∈ knownA p → A i k = A' i k) →
    (∀ k j, (k, j) ∈ knownB p → B k j = B' k j) → view p A B = view p A' B'
  correct : ∀ p A B i j, owner i j = p →
    decode p (view p A B) (encode p A B) i j = (A * B) i j

/-- The direct finite DND bound follows from the supplied recovery data. -/
theorem DNDRecovery.finite_bound
    {n d rounds κ a b C : ℕ} {S View Payload : Type*}
    [Semiring S] [Fintype S] [Fintype Payload]
    (recovery : DNDRecovery n d rounds κ a b C S View Payload)
    (hn : 1 < n) (hd : 0 < d) (hdn : d ≤ n) (hlarge : 8 * κ * κ ≤ n)
    (ha : 0 < a) (hb : 0 < b) :
    a * d * d ≤ 4 * b * C * rounds * n := by
  exact distributed_dnd_round_bound n d κ rounds a b C hn hd hdn hlarge
    recovery.owner recovery.knownA recovery.knownB
    recovery.knownA_bound recovery.knownB_bound ha hb
    recovery.alphabet_bound recovery.observation_bound
    recovery.view recovery.encode recovery.decode recovery.locality recovery.correct

namespace AsymptoticLowerBounds

/-- The real square-root scale is bounded by a constant multiple of the exact
natural square-root expression used in the finite NDN theorem. -/
theorem real_ndn_scale_le (n d : ℕ) (hn : 1 ≤ n) :
    min ((d : ℝ) * Real.sqrt (n : ℝ)) (n : ℝ) ≤
      4 * ((Nat.sqrt n * min d (Nat.sqrt n) : ℕ) : ℝ) := by
  have hs : 0 < Nat.sqrt n := by
    by_contra h
    have hz : Nat.sqrt n = 0 := by omega
    have hlt := Nat.lt_succ_sqrt n
    rw [hz] at hlt
    omega
  have hss : Nat.sqrt n ≤ Nat.sqrt n * Nat.sqrt n := by
    have h := Nat.mul_le_mul_left (Nat.sqrt n) (show 1 ≤ Nat.sqrt n by omega)
    simpa using h
  have hnat : n ≤ 4 * Nat.sqrt n * Nat.sqrt n := by
    have hlt := Nat.lt_succ_sqrt n
    nlinarith only [hlt, hss, hs]
  have hnreal : (n : ℝ) ≤ 4 * (Nat.sqrt n : ℝ) * (Nat.sqrt n : ℝ) := by
    exact_mod_cast hnat
  have hsqrt : Real.sqrt (n : ℝ) ≤ 2 * (Nat.sqrt n : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith only [hnreal]
  by_cases hd : d ≤ Nat.sqrt n
  · simp only [Nat.min_eq_left hd, Nat.cast_mul]
    calc
      _ ≤ (d : ℝ) * Real.sqrt (n : ℝ) := min_le_left _ _
      _ ≤ (d : ℝ) * (2 * (Nat.sqrt n : ℝ)) :=
        mul_le_mul_of_nonneg_left hsqrt (Nat.cast_nonneg _)
      _ ≤ 4 * ((Nat.sqrt n : ℝ) * (d : ℝ)) := by
        have hp : 0 ≤ (d : ℝ) * (Nat.sqrt n : ℝ) := by positivity
        nlinarith only [hp]
  · have hd' : Nat.sqrt n ≤ d := by omega
    simp only [Nat.min_eq_right hd', Nat.cast_mul]
    exact (min_le_right _ _).trans (by simpa only [mul_assoc] using hnreal)

/-- Numeric lifting helper. Main recovery-family theorems below establish this
premise from matrix correctness rather than assuming the desired lower bound. -/
theorem ndn_isBigO_of_nat_bound (d rounds : ℕ → ℕ) (K : ℕ)
    (hbound : ∀ᶠ n in atTop,
      Nat.sqrt n * min (d n) (Nat.sqrt n) ≤ K * rounds n) :
    Asymptotics.IsBigO atTop
      (fun n : ℕ => min ((d n : ℝ) * Real.sqrt (n : ℝ)) (n : ℝ))
      (fun n => (rounds n : ℝ)) := by
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨4 * (K : ℝ), ?_⟩
  filter_upwards [hbound, eventually_ge_atTop 1] with n h hn
  have hnonneg : 0 ≤ min ((d n : ℝ) * Real.sqrt (n : ℝ)) (n : ℝ) := by
    exact le_min (by positivity) (by positivity)
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hreal : ((Nat.sqrt n * min (d n) (Nat.sqrt n) : ℕ) : ℝ) ≤
      (K : ℝ) * (rounds n : ℝ) := by exact_mod_cast h
  calc
    _ ≤ 4 * ((Nat.sqrt n * min (d n) (Nat.sqrt n) : ℕ) : ℝ) :=
      real_ndn_scale_le n (d n) hn
    _ ≤ 4 * ((K : ℝ) * (rounds n : ℝ)) :=
      mul_le_mul_of_nonneg_left hreal (by norm_num)
    _ = (4 * (K : ℝ)) * (rounds n : ℝ) := by ring

/-- Numeric lifting helper for a denominator-cleared DND estimate. -/
theorem dnd_isBigO_of_scaled_bound (d rounds : ℕ → ℕ) (K : ℕ)
    (hbound : ∀ᶠ n in atTop, d n * d n ≤ K * rounds n * n) :
    Asymptotics.IsBigO atTop
      (fun n : ℕ => (d n : ℝ) ^ 2 / (n : ℝ))
      (fun n => (rounds n : ℝ)) := by
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨(K : ℝ), ?_⟩
  filter_upwards [hbound, eventually_ge_atTop 1] with n h hn
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hreal : (d n : ℝ) ^ 2 ≤ (K : ℝ) * (rounds n : ℝ) * (n : ℝ) := by
    exact_mod_cast (show (d n) ^ 2 ≤ K * rounds n * n by simpa [pow_two] using h)
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact (div_le_iff₀ hnpos).mpr hreal

end AsymptoticLowerBounds

/-- Uniform NDN lower bound for every eventually admissible dimension family.
This is the paper's real scale min(d sqrt(n), n), with arbitrary fixed owners
and actual matrix-recovery hypotheses rather than an asserted finite bound. -/
theorem ndn_family_lower_bound
    {S View Payload : ℕ → Type*}
    [∀ n, Semiring (S n)] [∀ n, Fintype (S n)] [∀ n, Fintype (Payload n)]
    (d rounds : ℕ → ℕ) (κ a b C : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hd : ∀ᶠ n in atTop, 0 < d n ∧ d n ≤ n)
    (hinstances : ∀ᶠ n in atTop,
      Nonempty (NDNRecovery n (d n) (rounds n) κ a b C (S n) (View n) (Payload n))) :
    Asymptotics.IsBigO atTop
      (fun n : ℕ => min ((d n : ℝ) * Real.sqrt (n : ℝ)) (n : ℝ))
      (fun n => (rounds n : ℝ)) := by
  apply AsymptoticLowerBounds.ndn_isBigO_of_nat_bound d rounds (8 * b * C)
  filter_upwards [hinstances, hd, eventually_ge_atTop (max 2 ((8 * κ) * (8 * κ)))]
    with n hi hdim hn
  obtain ⟨recovery⟩ := hi
  have hn2 : 2 ≤ n := (Nat.le_max_left _ _).trans hn
  have hlarge : (8 * κ) * (8 * κ) ≤ n := (Nat.le_max_right _ _).trans hn
  have hfinite := recovery.finite_bound (by omega) hdim.1 hlarge ha hb
  have hsmall : Nat.sqrt n * min (d n) (Nat.sqrt n) ≤
      a * (Nat.sqrt n * min (d n) (Nat.sqrt n)) := by
    simpa using Nat.mul_le_mul_right (Nat.sqrt n * min (d n) (Nat.sqrt n))
      (show 1 ≤ a by omega)
  exact hsmall.trans (by simpa only [Nat.mul_assoc] using hfinite)

/-- Uniform direct DND lower bound, including dimensions below sqrt(n).
The conclusion is a real-valued d²/n scale, so there is no truncating division. -/
theorem dnd_family_lower_bound
    {S View Payload : ℕ → Type*}
    [∀ n, Semiring (S n)] [∀ n, Fintype (S n)] [∀ n, Fintype (Payload n)]
    (d rounds : ℕ → ℕ) (κ a b C : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hd : ∀ᶠ n in atTop, 0 < d n ∧ d n ≤ n)
    (hinstances : ∀ᶠ n in atTop,
      Nonempty (DNDRecovery n (d n) (rounds n) κ a b C (S n) (View n) (Payload n))) :
    Asymptotics.IsBigO atTop
      (fun n : ℕ => (d n : ℝ) ^ 2 / (n : ℝ))
      (fun n => (rounds n : ℝ)) := by
  apply AsymptoticLowerBounds.dnd_isBigO_of_scaled_bound d rounds (4 * b * C)
  filter_upwards [hinstances, hd, eventually_ge_atTop (max 2 (8 * κ * κ))]
    with n hi hdim hn
  obtain ⟨recovery⟩ := hi
  have hn2 : 2 ≤ n := (Nat.le_max_left _ _).trans hn
  have hlarge : 8 * κ * κ ≤ n := (Nat.le_max_right _ _).trans hn
  have hfinite := recovery.finite_bound (by omega) hdim.1 hdim.2 hlarge ha hb
  have hsmall : d n * d n ≤ a * (d n * d n) := by
    simpa using Nat.mul_le_mul_right (d n * d n) (show 1 ≤ a by omega)
  exact hsmall.trans (by simpa only [Nat.mul_assoc] using hfinite)

/-- Square multiplication is the d=n specialization of the same recovery
model; its asymptotic linear lower bound follows without a separate premise. -/
theorem square_family_lower_bound
    {S View Payload : ℕ → Type*}
    [∀ n, Semiring (S n)] [∀ n, Fintype (S n)] [∀ n, Fintype (Payload n)]
    (rounds : ℕ → ℕ) (κ a b C : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hinstances : ∀ᶠ n in atTop,
      Nonempty (NDNRecovery n n (rounds n) κ a b C (S n) (View n) (Payload n))) :
    Asymptotics.IsBigO atTop (fun n : ℕ => (n : ℝ))
      (fun n => (rounds n : ℝ)) := by
  have hd : ∀ᶠ n : ℕ in atTop, 0 < n ∧ n ≤ n :=
    (eventually_ge_atTop 1).mono (fun n hn => ⟨by omega, le_rfl⟩)
  have h := ndn_family_lower_bound (fun n => n) rounds κ a b C ha hb hd hinstances
  obtain ⟨K, hK⟩ := Asymptotics.isBigO_iff.mp h
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨K, ?_⟩
  filter_upwards [hK, eventually_ge_atTop 1] with n hbound hn
  have hsqrt : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn)
    simpa using h
  have hmul : (n : ℝ) ≤ (n : ℝ) * Real.sqrt (n : ℝ) := by
    simpa using mul_le_mul_of_nonneg_left hsqrt (Nat.cast_nonneg n)
  simpa only [min_eq_right hmul] using hbound

end RectangularMM
