module

public import RectangularMM.AlgorithmChoice
public import RectangularMM.UpperBoundFamilies

@[expose] public section

/-! # Principal operational upper bounds
The inherited rectangular solver, square solver and vector aggregation are
explicit cited prerequisites. All new routing, padding, composition and
selection steps are proved. The selected code and its output owners depend
only on public dimensions and round budgets, never on private matrix entries.
The common universe is a harmless packaging choice for the actual algorithms.
-/

universe u

namespace RectangularMM.MainUpperBounds

noncomputable def blockProfile (n d : ℕ) : ℝ := (d : ℝ) * Real.sqrt (n : ℝ)

noncomputable def inheritedProfile (n d : ℕ) : ℝ :=
  (n : ℝ) + (d : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ)

noncomputable def semiringProfile (n d : ℕ) : ℝ :=
  min (blockProfile n d) (inheritedProfile n d)

noncomputable def fieldProfile (n d : ℕ) (p : ℝ) : ℝ :=
  min (semiringProfile n d) ((n : ℝ) ^ p)

noncomputable def blockConstant (κ : ℕ) : ℝ := ((8 * κ + 32 : ℕ) : ℝ)

noncomputable def inheritedConstant (κ κold : ℕ) (K : ℝ) : ℝ :=
  4 * ((κ : ℝ) + (κold : ℝ)) + K

noncomputable def semiringConstant (κ κold : ℕ) (K : ℝ) : ℝ :=
  max (blockConstant κ) (inheritedConstant κ κold K)

theorem blockProfile_nonneg (n d : ℕ) : 0 ≤ blockProfile n d :=
  mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)

theorem nat_le_inheritedProfile (n d : ℕ) : (n : ℝ) ≤ inheritedProfile n d := by
  exact le_add_of_nonneg_right (mul_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))

theorem inheritedProfile_nonneg (n d : ℕ) : 0 ≤ inheritedProfile n d :=
  (Nat.cast_nonneg _).trans (nat_le_inheritedProfile n d)

theorem semiringProfile_nonneg (n d : ℕ) : 0 ≤ semiringProfile n d :=
  le_min (blockProfile_nonneg n d) (inheritedProfile_nonneg n d)

section Budgets

variable {n rows inner cols : ℕ} {S : Type u} [Semiring S]
    {ownerA : Fin rows → Fin inner → Fin n} {ownerB : Fin inner → Fin cols → Fin n}

theorem wordBound_mono (algorithm : MatrixAlgorithm n rows inner cols S ownerA ownerB)
    {e E : ℕ} (hn : 0 < n) (he : e ≤ E) (h : algorithm.WordBound e) :
    algorithm.WordBound E :=
  h.trans (Nat.pow_le_pow_right hn he)

theorem outputBound_mono (algorithm : MatrixAlgorithm n rows inner cols S ownerA ownerB)
    {L M : ℕ} (hLM : L ≤ M) (h : algorithm.OutputBound L) :
    algorithm.OutputBound M := fun node => (h node).trans hLM

end Budgets

section NDN

variable {n d κ κold κout c eOld : ℕ} {S : Type u} [Semiring S] [Fintype S]
    (hn : 1 < n) (hdn : d ≤ n) (hS : Fintype.card S ≤ n ^ c)
    (ownerA : Fin n → Fin d → Fin n) (ownerB : Fin d → Fin n → Fin n)
    (hA : ∀ node, (Finset.univ.filter
      (fun p : Fin n × Fin d => ownerA p.1 p.2 = node)).card ≤ κ * d)
    (hB : ∀ node, (Finset.univ.filter
      (fun p : Fin d × Fin n => ownerB p.1 p.2 = node)).card ≤ κ * d)
    {oldA : Fin n → Fin d → Fin n} {oldB : Fin d → Fin n → Fin n}
    (inherited : MatrixAlgorithm.{u,u,u,u} n n d n S oldA oldB)
    (holdA : ∀ node, (Finset.univ.filter
      (fun p : Fin n × Fin d => oldA p.1 p.2 = node)).card ≤ κold * d)
    (holdB : ∀ node, (Finset.univ.filter
      (fun p : Fin d × Fin n => oldB p.1 p.2 = node)).card ≤ κold * d)
    (hword : inherited.WordBound eOld) (hout : inherited.OutputBound (κout * n))
    (K : ℝ) (htime : (inherited.rounds : ℝ) ≤ K * inheritedProfile n d)

include hn hdn hS hA hB inherited holdA holdB hword hout htime

/-- Normalize the cited rectangular solver's fixed input owners. Its full
preprocessing cost is charged, and no result values are available initially. -/
theorem normalized_inherited_algorithm_exists :
    ∃ algorithm : MatrixAlgorithm.{u,u,u,u} n n d n S ownerA ownerB,
      algorithm.WordBound (c + eOld + 4) ∧ algorithm.OutputBound (κout * n) ∧
      (algorithm.rounds : ℝ) ≤ inheritedConstant κ κold K * inheritedProfile n d := by
  obtain ⟨algorithm, hr, ho, hw⟩ := InputRelocation.exists_relocated_algorithm
    (κ * d) (κold * d) inherited ownerA ownerB hA hB holdA holdB
  refine ⟨algorithm, ?_, ?_, ?_⟩
  · change @Fintype.card algorithm.Payload algorithm.payloadFinite ≤ _
    rw [hw]
    exact InputRelocation.relocated_word_card_le hn le_rfl hdn le_rfl
      (Fintype.card S) (@Fintype.card inherited.Payload inherited.payloadFinite) hS hword
  · intro node
    rw [ho]
    exact hout node
  · have hdR : (d : ℝ) ≤ inheritedProfile n d :=
      (show (d : ℝ) ≤ n by exact_mod_cast hdn).trans (nat_le_inheritedProfile n d)
    have hcharge := mul_le_mul_of_nonneg_left hdR
      (show (0 : ℝ) ≤ 4 * ((κ : ℝ) + (κold : ℝ)) by positivity)
    rw [hr]
    dsimp [inheritedConstant]
    push_cast
    nlinarith only [hcharge, htime]

/-- Paper semiring NDN upper bound. The only algorithmic prerequisite is the
cited inherited rectangular solver with its own explicit rate and budgets. -/
theorem ndn_semiring_algorithm_exists :
    ∃ algorithm : MatrixAlgorithm.{u,u,u,u} n n d n S ownerA ownerB,
      algorithm.WordBound (c + eOld + 5) ∧ algorithm.OutputBound ((16 + κout) * n) ∧
      (algorithm.rounds : ℝ) ≤ semiringConstant κ κold K * semiringProfile n d := by
  obtain ⟨block, hbw, hbo, hbt⟩ := ndn_block_algorithm_exists hn hdn hS ownerA ownerB hA hB
  obtain ⟨old, how, hoo, hot⟩ := normalized_inherited_algorithm_exists
    hn hdn hS ownerA ownerB hA hB inherited holdA holdB hword hout K htime
  have hbword := wordBound_mono block (by omega : 0 < n)
    (by omega : c + 5 ≤ c + eOld + 5) hbw
  have howord := wordBound_mono old (by omega : 0 < n)
    (by omega : c + eOld + 4 ≤ c + eOld + 5) how
  have hbout := outputBound_mono block (Nat.mul_le_mul_right n
    (by omega : 16 ≤ 16 + κout)) hbo
  have hoout := outputBound_mono old (Nat.mul_le_mul_right n
    (by omega : κout ≤ 16 + κout)) hoo
  refine ⟨MatrixAlgorithm.fastest block old,
    MatrixAlgorithm.fastest_word_bound block old _ hbword howord,
    MatrixAlgorithm.fastest_output_bound block old _ hbout hoout, ?_⟩
  apply MatrixAlgorithm.fastest_cost block old (blockProfile n d) (inheritedProfile n d)
    (blockConstant κ) (inheritedConstant κ κold K)
    (blockProfile_nonneg n d) (inheritedProfile_nonneg n d)
  · simpa only [blockConstant, blockProfile, mul_assoc] using hbt
  · exact hot

/-- Adding the cited square primitive gives the third NDN branch. For the
field theorem take p = 2 - 2/omega + eta with eta strictly positive. The theorem
is stated for semirings because the construction needs no additional algebra. -/
theorem ndn_three_branch_algorithm_exists {κsqin κsqout R cq : ℕ}
    (square : DNDUpperBound.SquarePrimitive.{u,u,u} S n κsqin κsqout R)
    [Fintype square.Payload] (hQ : Fintype.card square.Payload ≤ n ^ cq)
    (p : ℝ) (hp : 1 ≤ p) (Ksq : ℝ) (hSq : (R : ℝ) ≤ Ksq * (n : ℝ) ^ p) :
    ∃ algorithm : MatrixAlgorithm.{u,u,u,u} n n d n S ownerA ownerB,
      algorithm.WordBound (c + eOld + cq + 6) ∧
      algorithm.OutputBound ((16 + κout + κsqout) * n) ∧
      (algorithm.rounds : ℝ) ≤
        max (semiringConstant κ κold K) (4 * ((κ : ℝ) + (κsqin : ℝ)) + Ksq) *
          fieldProfile n d p := by
  obtain ⟨two, htw, hto, htt⟩ := ndn_semiring_algorithm_exists
    hn hdn hS ownerA ownerB hA hB inherited holdA holdB hword hout K htime
  obtain ⟨sq, hsr, _, hsw, hso, _⟩ := SquarePadding.exists_algorithm
    hn hdn square hS hQ ownerA ownerB hA hB
  have hst : (sq.rounds : ℝ) ≤
      (4 * ((κ : ℝ) + (κsqin : ℝ)) + Ksq) * (n : ℝ) ^ p := by
    rw [hsr]
    exact UpperBoundFamilies.square_padding_real_bound n d R κ κsqin
      (by omega) hdn p hp Ksq hSq
  have htword := wordBound_mono two (by omega : 0 < n)
    (by omega : c + eOld + 5 ≤ c + eOld + cq + 6) htw
  have hsword := wordBound_mono sq (by omega : 0 < n)
    (by omega : c + cq + 4 ≤ c + eOld + cq + 6) hsw
  have htout := outputBound_mono two (Nat.mul_le_mul_right n
    (by omega : 16 + κout ≤ 16 + κout + κsqout)) hto
  have hsout := outputBound_mono sq (Nat.mul_le_mul_right n
    (by omega : κsqout ≤ 16 + κout + κsqout)) hso
  exact ⟨MatrixAlgorithm.fastest two sq,
    MatrixAlgorithm.fastest_word_bound two sq _ htword hsword,
    MatrixAlgorithm.fastest_output_bound two sq _ htout hsout,
    MatrixAlgorithm.fastest_cost two sq (semiringProfile n d) ((n : ℝ) ^ p)
      (semiringConstant κ κold K) (4 * ((κ : ℝ) + (κsqin : ℝ)) + Ksq)
      (semiringProfile_nonneg n d) (Real.rpow_nonneg (Nat.cast_nonneg _) _) htt hst⟩

end NDN

section DND

open DNDUpperLayout

/-- Paper DND upper bounds as an actual matrix algorithm. Square multiplication
and vector aggregation are the explicit cited primitives; their rates are
stated separately from correctness. In particular the aggregation cost uses
the original n, and every message alphabet is polynomial in that same n. -/
theorem dnd_algorithm_exists {n d κ κin κout Rsq Ragg c cq ca : ℕ}
    {S : Type u} [Semiring S] [Fintype S]
    (hn : 1 < n) (hd : 0 < d) (hdn : d ≤ n)
    (square : DNDUpperBound.SquarePrimitive.{u,u,u} S d κin κout Rsq)
    (aggregation : DNDUpperBound.VectorAggregationPrimitive.{u,u,u}
      S (count n d) d Ragg (rootGroup n d))
    [Fintype square.Payload] [Fintype aggregation.Payload]
    (hS : Fintype.card S ≤ n ^ c) (hQ : Fintype.card square.Payload ≤ n ^ cq)
    (hAgg : Fintype.card aggregation.Payload ≤ n ^ ca)
    (ownerA : Fin d → Fin n → Fin n) (ownerB : Fin n → Fin d → Fin n)
    (hA : ∀ node, (Finset.univ.filter
      (fun p : Fin d × Fin n => ownerA p.1 p.2 = node)).card ≤ κ * d)
    (hB : ∀ node, (Finset.univ.filter
      (fun p : Fin n × Fin d => ownerB p.1 p.2 = node)).card ≤ κ * d)
    (p : ℝ) (hp : 1 ≤ p) (Csq Cagg : ℝ) (hCsq : 0 ≤ Csq) (hCagg : 0 ≤ Cagg)
    (hSq : (Rsq : ℝ) ≤ Csq * (d : ℝ) ^ p)
    (hAggregation : (Ragg : ℝ) ≤ Cagg * ((d : ℝ) + Real.log (n : ℝ))) :
    ∃ algorithm : MatrixAlgorithm.{u,u,u,u} n d n d S ownerA ownerB,
      algorithm.WordBound (c + cq + ca + 6) ∧ algorithm.OutputBound d ∧
      algorithm.rounds = DNDUpperBound.rounds d κ κin κout Rsq Ragg ∧
      (algorithm.rounds : ℝ) ≤
        (((4 * κ + 8 * κin + 4 * κout + 4 : ℕ) : ℝ) + 4 * Csq + 4 * Cagg) *
          ((d : ℝ) ^ p + Real.log (n : ℝ)) := by
  classical
  obtain ⟨program, hw, ho, _, hc⟩ := DNDUpperBound.exists_word_program
    hn hd hdn square aggregation hS hQ hAgg ownerA ownerB hA hB
  let algorithm : MatrixAlgorithm.{u,u,u,u} n d n d S ownerA ownerB := {
    View := ScheduledProtocol.Lookup (InputPacket n d) S
    State := DNDUpperBound.PipelineState n d Rsq Ragg S
      square.State square.Payload aggregation.State aggregation.Payload
    Payload := DNDUpperBound.Word n d S square.Payload aggregation.Payload
    payloadFinite := inferInstance
    rounds := DNDUpperBound.rounds d κ κin κout Rsq Ragg
    ownerOut := DNDUpperBound.outputOwner hdn
    initialView := DNDUpperBound.initialView ownerA ownerB
    locality := DNDUpperBound.initialView_locality ownerA ownerB
    program := program
    execute := fun A B => Classical.choose (hc A B)
    correct := fun A B => Classical.choose_spec (hc A B)
  }
  exact ⟨algorithm, hw, ho, rfl, UpperBoundFamilies.dnd_real_bound
    n d Rsq Ragg κ κin κout (by omega) (by omega) p hp Csq Cagg hCsq hCagg hSq hAggregation⟩

end DND

end RectangularMM.MainUpperBounds
