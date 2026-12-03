module
public import RectangularMM.DNDReduction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Conditional round bounds from constructed reductions

Square hardness is an explicit hypothesis about actual local programs over the
same algebra. It quantifies over balanced, fixed input/output owners and requires
initial-view locality. The derived rectangular bounds invoke the constructed
DND reduction; its cost is never assumed as a black-box reduction premise.

A literal asymptotic lower bound and exclusion of fixed polynomial improvements
are different assumptions. The results below retain their constants and word
alphabet budgets explicitly.
-/

open scoped BigOperators
open Filter Asymptotics

universe u

namespace RectangularMM.ConditionalBounds

abbrev SquareMatrix (n : ℕ) (S : Type*) := Matrix (Fin n) (Fin n) S

def BalancedOwner (n κ : ℕ) (owner : Fin n → Fin n → Fin n) : Prop :=
  ∀ node, (Finset.univ.filter (fun ij : Fin n × Fin n => owner ij.1 ij.2 = node)).card ≤ κ * n

/-- A local initial view may be any function of the entries actually owned by
that processor, but cannot contain input-dependent information from elsewhere. -/
def LocalSquareView {n : ℕ} {S View : Type*}
    (ownerA ownerB : Fin n → Fin n → Fin n)
    (view : SquareMatrix n S → SquareMatrix n S → Fin n → View) : Prop :=
  ∀ node A A' B B',
    (∀ i k, ownerA i k = node → A i k = A' i k) →
    (∀ k j, ownerB k j = node → B k j = B' k j) →
    view A B node = view A' B' node

/-- Pointwise square hardness for one specified algebra and word budget.
The program is fixed before matrix values. Correctness concerns actual legal
executions and assigned matrix outputs, not an information inequality. -/
def SquareHardness (n : ℕ) (S : Type u) [Semiring S]
    (wordExponent κinput κoutput : ℕ) (lower : ℝ) : Prop :=
  ∀ (View State Payload : Type u) [Fintype Payload] (rounds : ℕ)
    (ownerA ownerB ownerC : Fin n → Fin n → Fin n),
    BalancedOwner n κinput ownerA →
    BalancedOwner n κinput ownerB →
    BalancedOwner n κoutput ownerC →
    ∀ (view : SquareMatrix n S → SquareMatrix n S → Fin n → View),
      LocalSquareView ownerA ownerB view →
      ∀ (program : Network.Program (Fin n) View State Payload (SquareMatrix n S) rounds),
        Fintype.card Payload ≤ n ^ wordExponent →
        (∀ A B, ∃ run : program.Execution (view A B),
          ∀ node i j, ownerC i j = node → run.output node i j = (A * B) i j) →
        lower ≤ (rounds : ℝ)

/-- The finite hardness transfer uses the actual DND program construction.
Its message alphabet is bounded by the constructed exponent e+C+5. -/
theorem dnd_hardness_transfer
    {n d time κ : ℕ} {S State Payload : Type u}
    [Semiring S] [Fintype S] [Fintype Payload]
    (oracle : DNDReduction.Oracle n d time κ S State Payload)
    (hn : 1 < n) (hd : 0 < d) (hdn : d ≤ n) (hlarge : 8 * κ * κ ≤ n)
    (κsquare κoutput a b C e : ℕ) (ha : 0 < a) (hb : 0 < b)
    (halphabet : n ^ a ≤ Fintype.card S ^ b)
    (hscalar : Fintype.card S ≤ n ^ e)
    (hobservation : 1 + n * Fintype.card Payload ≤ n ^ C)
    (squareA squareB ownerSquare : Fin n → Fin n → Fin n)
    (hA : BalancedOwner n κsquare squareA)
    (hB : BalancedOwner n κsquare squareB)
    (hOut : BalancedOwner n κoutput ownerSquare)
    (lower : ℝ)
    (hhard : SquareHardness n S (e + C + 5) κsquare κoutput lower) :
    lower ≤ (DNDReduction.costConstant κsquare κ κoutput b C *
      (BlockPadding.blockCount n d * BlockPadding.blockCount n d) * time : ℕ) := by
  obtain ⟨R, TotalState, code, hcost, hword, hcorrect⟩ :=
    DNDReduction.exists_square_program oracle hn hd hdn hlarge κsquare κoutput a b C e
      ha hb halphabet hscalar hobservation squareA squareB ownerSquare hA hB hOut
  have hlocal : LocalSquareView squareA squareB
      (DNDReduction.initialStores oracle squareA squareB) := by
    intro node A A' B B' heA heB
    exact DNDReduction.initialStores_locality oracle squareA squareB A A' B B' node heA heB
  have hR := hhard (DNDReduction.Store n d S) TotalState (DNDReduction.Word n d S Payload)
    R squareA squareB ownerSquare hA hB hOut _ hlocal code hword hcorrect
  exact hR.trans (by exact_mod_cast hcost)

/-- The padded block volume inequality, cast without natural division. -/
theorem block_volume_real (n d : ℕ) (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n) :
    (BlockPadding.blockCount n d : ℝ) ^ 2 * (d : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by
  have h := BlockPadding.padded_volume n d hn hd hdn
  simp only [pow_two]
  have h' : (BlockPadding.blockCount n d * BlockPadding.blockCount n d) * (d * d) ≤
      4 * (n * n) := by simpa only [Nat.mul_assoc] using h
  exact_mod_cast h'

/-- A real-exponent oracle upper bound passes through the actual padded
quadratic call count, with the ceiling cost visible as the factor four. -/
theorem block_saving_bound (n d K time R : ℕ)
    (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n)
    (c p ε : ℝ) (hc : 0 ≤ c)
    (hcost : R ≤ K * (BlockPadding.blockCount n d * BlockPadding.blockCount n d) * time)
    (htime : (time : ℝ) ≤ c * (d : ℝ) ^ 2 / (n : ℝ) ^ (2 - p + ε)) :
    (R : ℝ) ≤ 4 * (K : ℝ) * c * (n : ℝ) ^ (p - ε) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hpow : 0 < (n : ℝ) ^ (2 - p + ε) := Real.rpow_pos_of_pos hnR _
  have hvolume := block_volume_real n d hn hd hdn
  have hcostR : (R : ℝ) ≤ (K : ℝ) * (BlockPadding.blockCount n d : ℝ) ^ 2 * (time : ℝ) := by
    simp only [pow_two]
    exact_mod_cast hcost
  have hcancel : (n : ℝ) ^ 2 / (n : ℝ) ^ (2 - p + ε) = (n : ℝ) ^ (p - ε) := by
    rw [← Real.rpow_two, ← Real.rpow_sub hnR]
    congr 1
    ring
  calc
    (R : ℝ) ≤ (K : ℝ) * (BlockPadding.blockCount n d : ℝ) ^ 2 * (time : ℝ) := hcostR
    _ ≤ (K : ℝ) * (BlockPadding.blockCount n d : ℝ) ^ 2 *
        (c * (d : ℝ) ^ 2 / (n : ℝ) ^ (2 - p + ε)) :=
      mul_le_mul_of_nonneg_left htime (by positivity)
    _ = ((K : ℝ) * c) *
        ((BlockPadding.blockCount n d : ℝ) ^ 2 * (d : ℝ) ^ 2) /
          (n : ℝ) ^ (2 - p + ε) := by ring
    _ ≤ ((K : ℝ) * c) * (4 * (n : ℝ) ^ 2) / (n : ℝ) ^ (2 - p + ε) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hvolume (by positivity)) hpow.le
    _ = 4 * (K : ℝ) * c * ((n : ℝ) ^ 2 / (n : ℝ) ^ (2 - p + ε)) := by ring
    _ = _ := by rw [hcancel]

/-- The literal lower-bound transfer, with all constants and real powers
retained. No subtraction of an uncharged preprocessing term is used. -/
theorem block_power_hardness (n d K time : ℕ)
    (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n) (c p : ℝ)
    (hhard : c * (n : ℝ) ^ p ≤
      (K : ℝ) * (BlockPadding.blockCount n d : ℝ) ^ 2 * (time : ℝ)) :
    c * ((d : ℝ) ^ 2 / (n : ℝ) ^ (2 - p)) ≤ 4 * (K : ℝ) * (time : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnp : 0 < (n : ℝ) ^ p := Real.rpow_pos_of_pos hnR _
  have hnrest : 0 < (n : ℝ) ^ (2 - p) := Real.rpow_pos_of_pos hnR _
  have hvolume := block_volume_real n d hn hd hdn
  have hscaled := mul_le_mul_of_nonneg_right hhard (sq_nonneg (d : ℝ))
  have hupper := mul_le_mul_of_nonneg_left hvolume
    (show 0 ≤ (K : ℝ) * (time : ℝ) by positivity)
  have hpower : (n : ℝ) ^ p * (n : ℝ) ^ (2 - p) = (n : ℝ) ^ 2 := by
    rw [← Real.rpow_add hnR]
    have he : p + (2 - p) = (2 : ℝ) := by ring
    rw [he, Real.rpow_two]
  have hfinal : c * (n : ℝ) ^ p * (d : ℝ) ^ 2 ≤ 4 * (K : ℝ) * (n : ℝ) ^ 2 * (time : ℝ) := by
    calc
      _ ≤ (K : ℝ) * (BlockPadding.blockCount n d : ℝ) ^ 2 * (time : ℝ) * (d : ℝ) ^ 2 := hscaled
      _ = (K : ℝ) * (time : ℝ) *
          ((BlockPadding.blockCount n d : ℝ) ^ 2 * (d : ℝ) ^ 2) := by ring
      _ ≤ (K : ℝ) * (time : ℝ) * (4 * (n : ℝ) ^ 2) := hupper
      _ = _ := by ring
  have hmul : (n : ℝ) ^ p * (c * (d : ℝ) ^ 2) ≤
      (n : ℝ) ^ p * (4 * (K : ℝ) * (n : ℝ) ^ (2 - p) * (time : ℝ)) := by
    calc
      _ = c * (n : ℝ) ^ p * (d : ℝ) ^ 2 := by ring
      _ ≤ 4 * (K : ℝ) * (n : ℝ) ^ 2 * (time : ℝ) := hfinal
      _ = _ := by rw [← hpower]; ring
  have hcancel := le_of_mul_le_mul_left hmul hnp
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hnrest).mpr
  nlinarith only [hcancel]

/-- A square algorithm is actual code, local initial information, and correct
legal executions. Runtime is part of the code; no runtime estimate is assumed. -/
structure SquareProgram (n : ℕ) (S : Type u) [Semiring S]
    (wordExponent κinput κoutput : ℕ) where
  View : Type u
  State : Type u
  Payload : Type u
  payloadFinite : Fintype Payload
  time : ℕ
  ownerA : Fin n → Fin n → Fin n
  ownerB : Fin n → Fin n → Fin n
  ownerC : Fin n → Fin n → Fin n
  inputA_bound : BalancedOwner n κinput ownerA
  inputB_bound : BalancedOwner n κinput ownerB
  output_bound : BalancedOwner n κoutput ownerC
  view : SquareMatrix n S → SquareMatrix n S → Fin n → View
  locality : LocalSquareView ownerA ownerB view
  program : Network.Program (Fin n) View State Payload (SquareMatrix n S) time
  word_bound : @Fintype.card Payload payloadFinite ≤ n ^ wordExponent
  correct : ∀ A B, ∃ run : program.Execution (view A B),
    ∀ node i j, ownerC i j = node → run.output node i j = (A * B) i j

theorem SquareProgram.hardness {n wordExponent κinput κoutput : ℕ}
    {S : Type u} [Semiring S] (code : SquareProgram n S wordExponent κinput κoutput)
    (lower : ℝ) (hhard : SquareHardness n S wordExponent κinput κoutput lower) :
    lower ≤ (code.time : ℝ) := by
  let : Fintype code.Payload := code.payloadFinite
  exact hhard code.View code.State code.Payload code.time code.ownerA code.ownerB code.ownerC
    code.inputA_bound code.inputB_bound code.output_bound code.view code.locality
    code.program code.word_bound code.correct

/-- These are the source oracle's ordinary model assumptions. In particular,
the structure contains no square reduction or reduction-cost hypothesis. -/
structure DNDInstance (n d time κ a b C e : ℕ) (S State Payload : Type u)
    [Semiring S] [Fintype S] [Fintype Payload] where
  oracle : DNDReduction.Oracle n d time κ S State Payload
  n_gt_one : 1 < n
  d_pos : 0 < d
  d_le_n : d ≤ n
  large : 8 * κ * κ ≤ n
  alphabet_lower : n ^ a ≤ Fintype.card S ^ b
  alphabet_upper : Fintype.card S ≤ n ^ e
  observation_bound : 1 + n * Fintype.card Payload ≤ n ^ C

/-- Canonical row owners make the balanced-layout class nonempty whenever
the declared balance constants are at least one. -/
theorem rowOwner_balanced (n κ : ℕ) (hκ : 1 ≤ κ) :
    BalancedOwner n κ (fun i _ => i) := by
  intro node
  have hset : (Finset.univ.filter (fun ij : Fin n × Fin n => ij.1 = node)) =
      ({node} : Finset (Fin n)) ×ˢ Finset.univ := by
    ext ij
    rcases ij with ⟨i, j⟩
    simp [eq_comm]
  rw [hset]
  simp only [Finset.card_product, Finset.card_singleton, Finset.card_univ,
    Fintype.card_fin, one_mul]
  simpa only [one_mul] using Nat.mul_le_mul_right n hκ

/-- Package the genuinely constructed square program, with canonical balanced
square owners. Its cost is derived from DNDReduction.exists_square_program. -/
theorem dnd_square_witness
    {n d time κ a b C e : ℕ} {S State Payload : Type u}
    [Semiring S] [Fintype S] [Fintype Payload]
    (inst : DNDInstance n d time κ a b C e S State Payload)
    (κsquare κoutput : ℕ) (hκsquare : 1 ≤ κsquare) (hκoutput : 1 ≤ κoutput)
    (ha : 0 < a) (hb : 0 < b) :
    ∃ code : SquareProgram n S (e + C + 5) κsquare κoutput,
      code.time ≤ DNDReduction.costConstant κsquare κ κoutput b C *
        (BlockPadding.blockCount n d * BlockPadding.blockCount n d) * time := by
  obtain ⟨R, TotalState, program, hcost, hword, hcorrect⟩ :=
    DNDReduction.exists_square_program inst.oracle inst.n_gt_one inst.d_pos inst.d_le_n inst.large
      κsquare κoutput a b C e ha hb inst.alphabet_lower inst.alphabet_upper inst.observation_bound
      (fun i _ => i) (fun i _ => i) (fun i _ => i)
      (rowOwner_balanced n κsquare hκsquare) (rowOwner_balanced n κsquare hκsquare)
      (rowOwner_balanced n κoutput hκoutput)
  refine ⟨
    { View := DNDReduction.Store n d S
      State := TotalState
      Payload := DNDReduction.Word n d S Payload
      payloadFinite := inferInstance
      time := R
      ownerA := fun i _ => i
      ownerB := fun i _ => i
      ownerC := fun i _ => i
      inputA_bound := rowOwner_balanced n κsquare hκsquare
      inputB_bound := rowOwner_balanced n κsquare hκsquare
      output_bound := rowOwner_balanced n κoutput hκoutput
      view := DNDReduction.initialStores inst.oracle (fun i _ => i) (fun i _ => i)
      locality := ?_
      program := program
      word_bound := hword
      correct := hcorrect }, hcost⟩
  intro node A A' B B' heA heB
  exact DNDReduction.initialStores_locality inst.oracle _ _ A A' B B' node heA heB

/-- Forward saving implication with actual square code as its conclusion.
The stronger p-epsilon exponent is retained; halving the saving is optional. -/
theorem dnd_saving_witness
    {n d time κ a b C e : ℕ} {S State Payload : Type u}
    [Semiring S] [Fintype S] [Fintype Payload]
    (inst : DNDInstance n d time κ a b C e S State Payload)
    (κsquare κoutput : ℕ) (hκsquare : 1 ≤ κsquare) (hκoutput : 1 ≤ κoutput)
    (ha : 0 < a) (hb : 0 < b) (c p ε : ℝ) (hc : 0 ≤ c)
    (htime : (time : ℝ) ≤ c * (d : ℝ) ^ 2 / (n : ℝ) ^ (2 - p + ε)) :
    ∃ code : SquareProgram n S (e + C + 5) κsquare κoutput,
      (code.time : ℝ) ≤ 4 * (DNDReduction.costConstant κsquare κ κoutput b C : ℝ) *
        c * (n : ℝ) ^ (p - ε) := by
  obtain ⟨code, hcost⟩ := dnd_square_witness inst κsquare κoutput hκsquare hκoutput ha hb
  refine ⟨code, ?_⟩
  exact block_saving_bound n d _ time code.time (Nat.zero_lt_of_lt inst.n_gt_one) inst.d_pos inst.d_le_n c p ε hc hcost htime

/-- Literal power hardness gives the claimed rectangular lower-bound scale
for the same algebra and an explicitly sufficient square word budget. -/
theorem dnd_power_hardness
    {n d time κ a b C e : ℕ} {S State Payload : Type u}
    [Semiring S] [Fintype S] [Fintype Payload]
    (inst : DNDInstance n d time κ a b C e S State Payload)
    (κsquare κoutput : ℕ) (hκsquare : 1 ≤ κsquare) (hκoutput : 1 ≤ κoutput)
    (ha : 0 < a) (hb : 0 < b) (c p : ℝ)
    (hhard : SquareHardness n S (e + C + 5) κsquare κoutput (c * (n : ℝ) ^ p)) :
    c * ((d : ℝ) ^ 2 / (n : ℝ) ^ (2 - p)) ≤
      4 * (DNDReduction.costConstant κsquare κ κoutput b C : ℝ) * (time : ℝ) := by
  obtain ⟨code, hcost⟩ := dnd_square_witness inst κsquare κoutput hκsquare hκoutput ha hb
  have hcode := code.hardness _ hhard
  have hcostR : (code.time : ℝ) ≤
      (DNDReduction.costConstant κsquare κ κoutput b C : ℝ) *
        (BlockPadding.blockCount n d : ℝ) ^ 2 * (time : ℝ) := by
    simp only [pow_two]
    exact_mod_cast hcost
  exact block_power_hardness n d _ time (Nat.zero_lt_of_lt inst.n_gt_one) inst.d_pos inst.d_le_n c p (hcode.trans hcostR)

/-- The semiring exponent specialization, with all actual program data kept. -/
theorem dnd_semiring_saving
    {n d time κ a b C e : ℕ} {S State Payload : Type u}
    [Semiring S] [Fintype S] [Fintype Payload]
    (inst : DNDInstance n d time κ a b C e S State Payload)
    (κsquare κoutput : ℕ) (hκsquare : 1 ≤ κsquare) (hκoutput : 1 ≤ κoutput)
    (ha : 0 < a) (hb : 0 < b) (c ε : ℝ) (hc : 0 ≤ c)
    (htime : (time : ℝ) ≤ c * (d : ℝ) ^ 2 / (n : ℝ) ^ ((2 : ℝ) / 3 + ε)) :
    ∃ code : SquareProgram n S (e + C + 5) κsquare κoutput,
      (code.time : ℝ) ≤ 4 * (DNDReduction.costConstant κsquare κ κoutput b C : ℝ) *
        c * (n : ℝ) ^ ((4 : ℝ) / 3 - ε) := by
  apply dnd_saving_witness inst κsquare κoutput hκsquare hκoutput ha hb c ((4 : ℝ) / 3) ε hc
  norm_num at *
  exact htime

/-- The field exponent specialization uses a field oracle over the same S.
No assertion about all fields is inferred from a hypothesis about this one. -/
theorem dnd_field_saving
    {n d time κ a b C e : ℕ} {S State Payload : Type u}
    [Field S] [Fintype S] [Fintype Payload]
    (inst : DNDInstance n d time κ a b C e S State Payload)
    (κsquare κoutput : ℕ) (hκsquare : 1 ≤ κsquare) (hκoutput : 1 ≤ κoutput)
    (ha : 0 < a) (hb : 0 < b) (ω c ε : ℝ) (_hω : 2 ≤ ω) (hc : 0 ≤ c)
    (htime : (time : ℝ) ≤ c * (d : ℝ) ^ 2 / (n : ℝ) ^ (2 / ω + ε)) :
    ∃ code : SquareProgram n S (e + C + 5) κsquare κoutput,
      (code.time : ℝ) ≤ 4 * (DNDReduction.costConstant κsquare κ κoutput b C : ℝ) *
        c * (n : ℝ) ^ (2 - 2 / ω - ε) := by
  apply dnd_saving_witness inst κsquare κoutput hκsquare hκoutput ha hb c (2 - 2 / ω) ε hc
  have he : (2 : ℝ) - (2 - 2 / ω) + ε = 2 / ω + ε := by ring
  simpa only [he] using htime

end RectangularMM.ConditionalBounds
