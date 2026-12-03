module

public import RectangularMM.MatrixAlgorithm
public import RectangularMM.AsymptoticLowerBounds
public import RectangularMM.NDNReductionOracle
public import RectangularMM.DNDReductionOracle

@[expose] public section

/-! # Operational finite and asymptotic lower bounds

Principal statements quantify over actual MatrixAlgorithm objects: local input
views, one program selected before private inputs, legal executions and product
correctness. No arbitrary-encoding or lower-bound premise is used in the family
interfaces. A polynomial payload bound is converted to a full incoming alphabet
bound including sender identities and silence.
-/

open scoped BigOperators
open Filter

universe u

namespace RectangularMM

theorem MatrixAlgorithm.incoming_alphabet_bound
    {n rows inner cols C : ℕ} {S : Type*} [Semiring S]
    {ownerA : Fin rows → Fin inner → Fin n} {ownerB : Fin inner → Fin cols → Fin n}
    (algorithm : MatrixAlgorithm n rows inner cols S ownerA ownerB)
    (hn : 1 < n) (hword : algorithm.WordBound C) :
    1 + n * @Fintype.card algorithm.Payload algorithm.payloadFinite ≤ n ^ (C + 2) := by
  change @Fintype.card algorithm.Payload algorithm.payloadFinite ≤ n ^ C at hword
  have hone : 1 ≤ n ^ (C + 1) := by have h : 0 < n ^ (C + 1) := Nat.pow_pos (by omega); omega
  have hmessage : n * @Fintype.card algorithm.Payload algorithm.payloadFinite ≤ n ^ (C + 1) := by
    simpa only [pow_succ'] using Nat.mul_le_mul_left n hword
  calc
    _ ≤ 1 + n ^ (C + 1) := Nat.add_le_add_left hmessage 1
    _ ≤ 2 * n ^ (C + 1) := by omega
    _ ≤ n * n ^ (C + 1) := Nat.mul_le_mul_right _ (show 2 ≤ n by omega)
    _ = n ^ (C + 2) := by simp only [← pow_succ']

/-- The repaired finite NDN inequality for actual global matrix algorithms. -/
theorem ndn_algorithm_round_bound
    {n d κ a b C : ℕ} {S : Type u} [Semiring S] [Fintype S]
    {ownerA : Fin n → Fin d → Fin n} {ownerB : Fin d → Fin n → Fin n}
    (algorithm : MatrixAlgorithm.{u,u,u,u} n n d n S ownerA ownerB)
    (hn : 1 < n) (hd : 0 < d) (hlarge : (8 * κ) * (8 * κ) ≤ n)
    (hA : ∀ node, (Finset.univ.filter
      (fun ik : Fin n × Fin d => ownerA ik.1 ik.2 = node)).card ≤ κ * d)
    (hB : ∀ node, (Finset.univ.filter
      (fun kj : Fin d × Fin n => ownerB kj.1 kj.2 = node)).card ≤ κ * d)
    (ha : 0 < a) (hb : 0 < b) (halphabet : n ^ a ≤ Fintype.card S ^ b)
    (hword : algorithm.WordBound C) :
    a * Nat.sqrt n * min d (Nat.sqrt n) ≤ 8 * b * (C + 2) * algorithm.rounds := by
  let : Fintype algorithm.Payload := algorithm.payloadFinite
  apply Network.ndn_execution_round_bound n d κ algorithm.rounds a b (C + 2) hn hd hlarge
    algorithm.ownerOut (NDNReduction.knownARow ownerA) (NDNReduction.knownB ownerB)
    (fun node => by rw [NDNReduction.knownA_sum]; exact hA node) hB
    ha hb halphabet (algorithm.incoming_alphabet_bound hn hword)
    (fun node A B => algorithm.initialView A B node) algorithm.program algorithm.execute
    (fun node A A' B B' hA' hB' => algorithm.locality A A' B B' node
      (fun i k hik => hA' i k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik⟩))
      (fun k j hkj => hB' k j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkj⟩)))
  exact algorithm.correct

/-- The direct finite DND inequality for actual global matrix algorithms. -/
theorem dnd_algorithm_round_bound
    {n d κ a b C : ℕ} {S : Type u} [Semiring S] [Fintype S]
    {ownerA : Fin d → Fin n → Fin n} {ownerB : Fin n → Fin d → Fin n}
    (algorithm : MatrixAlgorithm.{u,u,u,u} n d n d S ownerA ownerB)
    (hn : 1 < n) (hd : 0 < d) (hdn : d ≤ n) (hlarge : 8 * κ * κ ≤ n)
    (hA : ∀ node, (Finset.univ.filter
      (fun ik : Fin d × Fin n => ownerA ik.1 ik.2 = node)).card ≤ κ * d)
    (hB : ∀ node, (Finset.univ.filter
      (fun kj : Fin n × Fin d => ownerB kj.1 kj.2 = node)).card ≤ κ * d)
    (ha : 0 < a) (hb : 0 < b) (halphabet : n ^ a ≤ Fintype.card S ^ b)
    (hword : algorithm.WordBound C) :
    a * d * d ≤ 4 * b * (C + 2) * algorithm.rounds * n := by
  let : Fintype algorithm.Payload := algorithm.payloadFinite
  apply Network.dnd_execution_round_bound n d κ algorithm.rounds a b (C + 2) hn hd hdn hlarge
    algorithm.ownerOut (DNDReduction.knownA ownerA) (DNDReduction.knownB ownerB) hA hB
    ha hb halphabet (algorithm.incoming_alphabet_bound hn hword)
    (fun node A B => algorithm.initialView A B node) algorithm.program algorithm.execute
    (fun node A A' B B' hA' hB' => algorithm.locality A A' B B' node
      (fun i k hik => hA' i k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik⟩))
      (fun k j hkj => hB' k j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkj⟩)))
  exact algorithm.correct

/-- An operational NDN family instance. The fields specify the computational
problem, actual program, word budget and balance; none asserts a lower bound. -/
structure NDNAlgorithmInstance (n d rounds κ a b C : ℕ) (S : Type u)
    [Semiring S] [Fintype S] where
  ownerA : Fin n → Fin d → Fin n
  ownerB : Fin d → Fin n → Fin n
  algorithm : MatrixAlgorithm.{u,u,u,u} n n d n S ownerA ownerB
  inputA_bound : ∀ node, (Finset.univ.filter
    (fun ik : Fin n × Fin d => ownerA ik.1 ik.2 = node)).card ≤ κ * d
  inputB_bound : ∀ node, (Finset.univ.filter
    (fun kj : Fin d × Fin n => ownerB kj.1 kj.2 = node)).card ≤ κ * d
  rounds_eq : algorithm.rounds = rounds
  alphabet_bound : n ^ a ≤ Fintype.card S ^ b
  word_bound : algorithm.WordBound C

theorem NDNAlgorithmInstance.finite_bound
    {n d rounds κ a b C : ℕ} {S : Type u} [Semiring S] [Fintype S]
    (system : NDNAlgorithmInstance n d rounds κ a b C S)
    (hn : 1 < n) (hd : 0 < d) (hlarge : (8 * κ) * (8 * κ) ≤ n)
    (ha : 0 < a) (hb : 0 < b) :
    a * Nat.sqrt n * min d (Nat.sqrt n) ≤ 8 * b * (C + 2) * rounds := by
  have h := ndn_algorithm_round_bound system.algorithm hn hd hlarge
    system.inputA_bound system.inputB_bound ha hb system.alphabet_bound system.word_bound
  rwa [system.rounds_eq] at h

/-- An operational DND family instance with actual global matrix semantics. -/
structure DNDAlgorithmInstance (n d rounds κ a b C : ℕ) (S : Type u)
    [Semiring S] [Fintype S] where
  ownerA : Fin d → Fin n → Fin n
  ownerB : Fin n → Fin d → Fin n
  algorithm : MatrixAlgorithm.{u,u,u,u} n d n d S ownerA ownerB
  inputA_bound : ∀ node, (Finset.univ.filter
    (fun ik : Fin d × Fin n => ownerA ik.1 ik.2 = node)).card ≤ κ * d
  inputB_bound : ∀ node, (Finset.univ.filter
    (fun kj : Fin n × Fin d => ownerB kj.1 kj.2 = node)).card ≤ κ * d
  rounds_eq : algorithm.rounds = rounds
  alphabet_bound : n ^ a ≤ Fintype.card S ^ b
  word_bound : algorithm.WordBound C

theorem DNDAlgorithmInstance.finite_bound
    {n d rounds κ a b C : ℕ} {S : Type u} [Semiring S] [Fintype S]
    (system : DNDAlgorithmInstance n d rounds κ a b C S)
    (hn : 1 < n) (hd : 0 < d) (hdn : d ≤ n) (hlarge : 8 * κ * κ ≤ n)
    (ha : 0 < a) (hb : 0 < b) :
    a * d * d ≤ 4 * b * (C + 2) * rounds * n := by
  have h := dnd_algorithm_round_bound system.algorithm hn hd hdn hlarge
    system.inputA_bound system.inputB_bound ha hb system.alphabet_bound system.word_bound
  rwa [system.rounds_eq] at h

/-- Paper-scale NDN BigOmega for actual deterministic algorithm families.
Dimensions may be any eventually admissible function, not just n to a power. -/
theorem ndn_algorithm_family_lower_bound
    {S : ℕ → Type u} [∀ n, Semiring (S n)] [∀ n, Fintype (S n)]
    (d rounds : ℕ → ℕ) (κ a b C : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hd : ∀ᶠ n in atTop, 0 < d n ∧ d n ≤ n)
    (hinstances : ∀ᶠ n in atTop,
      Nonempty (NDNAlgorithmInstance n (d n) (rounds n) κ a b C (S n))) :
    Asymptotics.IsBigO atTop
      (fun n : ℕ => min ((d n : ℝ) * Real.sqrt (n : ℝ)) (n : ℝ))
      (fun n => (rounds n : ℝ)) := by
  apply AsymptoticLowerBounds.ndn_isBigO_of_nat_bound d rounds (8 * b * (C + 2))
  filter_upwards [hinstances, hd, eventually_ge_atTop (max 2 ((8 * κ) * (8 * κ)))]
    with n hi hdim hn
  obtain ⟨system⟩ := hi
  have hn2 : 2 ≤ n := (Nat.le_max_left _ _).trans hn
  have hlarge : (8 * κ) * (8 * κ) ≤ n := (Nat.le_max_right _ _).trans hn
  have hfinite := system.finite_bound (by omega) hdim.1 hlarge ha hb
  have hsmall : Nat.sqrt n * min (d n) (Nat.sqrt n) ≤
      a * (Nat.sqrt n * min (d n) (Nat.sqrt n)) := by
    simpa using Nat.mul_le_mul_right (Nat.sqrt n * min (d n) (Nat.sqrt n))
      (show 1 ≤ a by omega)
  exact hsmall.trans (by simpa only [Nat.mul_assoc] using hfinite)

/-- Paper-scale DND BigOmega with real division, proved from actual programs. -/
theorem dnd_algorithm_family_lower_bound
    {S : ℕ → Type u} [∀ n, Semiring (S n)] [∀ n, Fintype (S n)]
    (d rounds : ℕ → ℕ) (κ a b C : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hd : ∀ᶠ n in atTop, 0 < d n ∧ d n ≤ n)
    (hinstances : ∀ᶠ n in atTop,
      Nonempty (DNDAlgorithmInstance n (d n) (rounds n) κ a b C (S n))) :
    Asymptotics.IsBigO atTop
      (fun n : ℕ => (d n : ℝ) ^ 2 / (n : ℝ))
      (fun n => (rounds n : ℝ)) := by
  apply AsymptoticLowerBounds.dnd_isBigO_of_scaled_bound d rounds (4 * b * (C + 2))
  filter_upwards [hinstances, hd, eventually_ge_atTop (max 2 (8 * κ * κ))]
    with n hi hdim hn
  obtain ⟨system⟩ := hi
  have hn2 : 2 ≤ n := (Nat.le_max_left _ _).trans hn
  have hlarge : 8 * κ * κ ≤ n := (Nat.le_max_right _ _).trans hn
  have hfinite := system.finite_bound (by omega) hdim.1 hdim.2 hlarge ha hb
  have hsmall : d n * d n ≤ a * (d n * d n) := by
    simpa using Nat.mul_le_mul_right (d n * d n) (show 1 ≤ a by omega)
  exact hsmall.trans (by simpa only [Nat.mul_assoc] using hfinite)

/-- The square corollary inherits the same operational hypotheses. -/
theorem square_algorithm_family_lower_bound
    {S : ℕ → Type u} [∀ n, Semiring (S n)] [∀ n, Fintype (S n)]
    (rounds : ℕ → ℕ) (κ a b C : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hinstances : ∀ᶠ n in atTop,
      Nonempty (NDNAlgorithmInstance n n (rounds n) κ a b C (S n))) :
    Asymptotics.IsBigO atTop (fun n : ℕ => (n : ℝ))
      (fun n => (rounds n : ℝ)) := by
  have hd : ∀ᶠ n : ℕ in atTop, 0 < n ∧ n ≤ n :=
    (eventually_ge_atTop 1).mono (fun n hn => ⟨by omega, le_rfl⟩)
  have h := ndn_algorithm_family_lower_bound (fun n => n) rounds κ a b C ha hb hd hinstances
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
