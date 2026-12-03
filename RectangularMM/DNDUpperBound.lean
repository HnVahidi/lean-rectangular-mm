module

public import RectangularMM.DNDUpperViews
public import RectangularMM.Parallel
public import RectangularMM.PayloadEncoding
public import RectangularMM.ProgramAdapters

@[expose] public section

/-! # Constructive DND upper bound from the explicit cited prerequisites
One fixed program routes the original inputs, runs the padded square groups,
routes partial output rows, and aggregates them. The two grouped executions
use at most two virtual roles per physical processor. All phase boundaries are
local maps, and all four phases use one tagged word alphabet.
-/

open scoped BigOperators

namespace RectangularMM.DNDUpperBound

open DNDUpperLayout Network

abbrev SquareWord (n d : ℕ) (Payload : Type*) := GroupedExecution.Tag (Role n d) Payload
abbrev AggregationWord (n d : ℕ) (Payload : Type*) := GroupedExecution.Tag (AggregationRole n d) Payload
abbrev Word (n d : ℕ) (S SquarePayload AggregationPayload : Type*) :=
  (InputPacket n d × S) ⊕ (SquareWord n d SquarePayload ⊕
    ((RowPacket n d × S) ⊕ AggregationWord n d AggregationPayload))

namespace Codecs
variable {A B C D : Type*}

def first (x : A) : A ⊕ (B ⊕ (C ⊕ D)) := .inl x
def second (x : B) : A ⊕ (B ⊕ (C ⊕ D)) := .inr (.inl x)
def third (x : C) : A ⊕ (B ⊕ (C ⊕ D)) := .inr (.inr (.inl x))
def fourth (x : D) : A ⊕ (B ⊕ (C ⊕ D)) := .inr (.inr (.inr x))

def decodeFirst : A ⊕ (B ⊕ (C ⊕ D)) → Option A
  | .inl x => some x
  | .inr _ => none
def decodeSecond : A ⊕ (B ⊕ (C ⊕ D)) → Option B
  | .inr (.inl x) => some x
  | _ => none
def decodeThird : A ⊕ (B ⊕ (C ⊕ D)) → Option C
  | .inr (.inr (.inl x)) => some x
  | _ => none
def decodeFourth : A ⊕ (B ⊕ (C ⊕ D)) → Option D
  | .inr (.inr (.inr x)) => some x
  | _ => none

end Codecs

def inputDegree (d κ κin : ℕ) : ℕ := (2 * κ + 4 * κin) * d
def rowDegree (d κout : ℕ) : ℕ := (2 * κout + 2) * d
def rounds (d κ κin κout R_sq R_agg : ℕ) : ℕ :=
  2 * inputDegree d κ κin + (R_sq * 4 + (2 * rowDegree d κout + R_agg * 4))

section Pipeline

variable {n d κ κin κout R_sq R_agg : ℕ} {S : Type*} [Semiring S]

abbrev PipelineState (n d R_sq R_agg : ℕ) (S SqState SqPayload AggState AggPayload : Type*) :=
  ScheduledProtocol.State (InputPacket n d) S ×
    (GroupedExecution.PrefixState (Role n d) SqState SqPayload R_sq ×
      (ScheduledProtocol.State (RowPacket n d) S ×
        GroupedExecution.PrefixState (AggregationRole n d) AggState AggPayload R_agg))

noncomputable def squareVirtualProgram (square : SquarePrimitive S d κin κout R_sq) :
    Program (Role n d) (SquareView d S) square.State square.Payload
      (Matrix (Fin d) (Fin d) S) R_sq :=
  Parallel.program (fun _ : Fin (count n d) => square.program)

noncomputable def aggregationVirtualProgram
    (aggregation : VectorAggregationPrimitive S (count n d) d R_agg (rootGroup n d)) :
    Program (AggregationRole n d) (Fin d → S) aggregation.State aggregation.Payload
      (Fin d → S) R_agg :=
  Parallel.program (fun _ : Fin d => aggregation.program)

noncomputable def inputProgram (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n)
    (square : SquarePrimitive S d κin κout R_sq)
    (aggregation : VectorAggregationPrimitive S (count n d) d R_agg (rootGroup n d))
    (ownerA : Fin d → Fin n → Fin n) (ownerB : Fin n → Fin d → Fin n)
    (slot : InputPacket n d → Fin (2 * inputDegree d κ κin)) :
    Program (Fin n) (ScheduledProtocol.Lookup (InputPacket n d) S)
      (ScheduledProtocol.State (InputPacket n d) S) (Word n d S square.Payload aggregation.Payload)
      (GroupedExecution.Owned (Role n d) (SquareView d S)) (2 * inputDegree d κ κin) :=
  ((ScheduledProtocol.program (inputSource ownerA ownerB)
      (inputDestination hn hd hdn square.ownerA square.ownerB) slot).mapOutput
    (prepareSquareViews hn hd hdn square.ownerA square.ownerB)).mapPayload
      Codecs.first Codecs.decodeFirst

noncomputable def squareProgram (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n)
    (square : SquarePrimitive S d κin κout R_sq)
    (aggregation : VectorAggregationPrimitive S (count n d) d R_agg (rootGroup n d)) :
    Program (Fin n) (GroupedExecution.Owned (Role n d) (SquareView d S))
      (GroupedExecution.PrefixState (Role n d) square.State square.Payload R_sq)
      (Word n d S square.Payload aggregation.Payload)
      (ScheduledProtocol.Lookup (RowPacket n d) S) (R_sq * 4) :=
  ((GroupedExecution.groupedProgram (squareVirtualProgram (n := n) square)
      (placement hn hd hdn)).mapOutput (prepareRowPackets hn hd hdn square.ownerOut)).mapPayload
        Codecs.second Codecs.decodeSecond

noncomputable def rowsProgram (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n)
    (square : SquarePrimitive S d κin κout R_sq)
    (aggregation : VectorAggregationPrimitive S (count n d) d R_agg (rootGroup n d))
    (slot : RowPacket n d → Fin (2 * rowDegree d κout)) :
    Program (Fin n) (ScheduledProtocol.Lookup (RowPacket n d) S)
      (ScheduledProtocol.State (RowPacket n d) S) (Word n d S square.Payload aggregation.Payload)
      (GroupedExecution.Owned (AggregationRole n d) (Fin d → S)) (2 * rowDegree d κout) :=
  ((ScheduledProtocol.program (rowSource hn hd hdn square.ownerOut)
      (rowDestination hn hd hdn) slot).mapOutput (prepareAggregationViews hn hd hdn)).mapPayload
        Codecs.third Codecs.decodeThird

noncomputable def aggregationProgram (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n)
    (square : SquarePrimitive S d κin κout R_sq)
    (aggregation : VectorAggregationPrimitive S (count n d) d R_agg (rootGroup n d)) :
    Program (Fin n) (GroupedExecution.Owned (AggregationRole n d) (Fin d → S))
      (GroupedExecution.PrefixState (AggregationRole n d) aggregation.State aggregation.Payload R_agg)
      (Word n d S square.Payload aggregation.Payload) (Matrix (Fin d) (Fin d) S) (R_agg * 4) :=
  ((GroupedExecution.groupedProgram (aggregationVirtualProgram aggregation)
      (aggregationPlacement hn hd hdn)).mapOutput (finish hdn)).mapPayload
        Codecs.fourth Codecs.decodeFourth

noncomputable def code (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n)
    (square : SquarePrimitive S d κin κout R_sq)
    (aggregation : VectorAggregationPrimitive S (count n d) d R_agg (rootGroup n d))
    (ownerA : Fin d → Fin n → Fin n) (ownerB : Fin n → Fin d → Fin n)
    (inputSlot : InputPacket n d → Fin (2 * inputDegree d κ κin))
    (rowSlot : RowPacket n d → Fin (2 * rowDegree d κout)) :
    Program (Fin n) (ScheduledProtocol.Lookup (InputPacket n d) S)
      (PipelineState n d R_sq R_agg S square.State square.Payload aggregation.State aggregation.Payload)
      (Word n d S square.Payload aggregation.Payload) (Matrix (Fin d) (Fin d) S)
      (rounds d κ κin κout R_sq R_agg) :=
  (inputProgram hn hd hdn square aggregation ownerA ownerB inputSlot).seq
    ((squareProgram hn hd hdn square aggregation).seq
      ((rowsProgram hn hd hdn square aggregation rowSlot).seq
        (aggregationProgram hn hd hdn square aggregation)))

noncomputable def inputExecution (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n)
    (square : SquarePrimitive S d κin κout R_sq)
    (aggregation : VectorAggregationPrimitive S (count n d) d R_agg (rootGroup n d))
    (ownerA : Fin d → Fin n → Fin n) (ownerB : Fin n → Fin d → Fin n)
    (slot : InputPacket n d → Fin (2 * inputDegree d κ κin))
    (hlegal : StaticRouting.LegalOn Finset.univ (inputSource ownerA ownerB)
      (inputDestination hn hd hdn square.ownerA square.ownerB) slot)
    (A : Matrix (Fin d) (Fin n) S) (B : Matrix (Fin n) (Fin d) S) :
    (inputProgram hn hd hdn square aggregation ownerA ownerB slot).Execution (initialView ownerA ownerB A B) :=
  ((ScheduledProtocol.execution (inputSource ownerA ownerB)
      (inputDestination hn hd hdn square.ownerA square.ownerB) slot hlegal (inputValues A B)).mapOutput
    (prepareSquareViews hn hd hdn square.ownerA square.ownerB)).mapPayload
      Codecs.first Codecs.decodeFirst (fun _ => rfl)

theorem inputExecution_output (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n)
    (square : SquarePrimitive S d κin κout R_sq)
    (aggregation : VectorAggregationPrimitive S (count n d) d R_agg (rootGroup n d))
    (ownerA : Fin d → Fin n → Fin n) (ownerB : Fin n → Fin d → Fin n)
    (slot : InputPacket n d → Fin (2 * inputDegree d κ κin))
    (hlegal : StaticRouting.LegalOn Finset.univ (inputSource ownerA ownerB)
      (inputDestination hn hd hdn square.ownerA square.ownerB) slot)
    (A : Matrix (Fin d) (Fin n) S) (B : Matrix (Fin n) (Fin d) S) :
    (inputExecution hn hd hdn square aggregation ownerA ownerB slot hlegal A B).output =
      GroupedExecution.ownedValues (placement hn hd hdn) (fun role : Role n d =>
        squareInitialView square.ownerA square.ownerB (leftSquare A role.1) (rightSquare B role.1) role.2) := by
  apply prepareSquareViews_correct hn hd hdn square.ownerA square.ownerB A B
  exact ScheduledProtocol.output_exact _ _ slot hlegal (inputValues A B)

noncomputable def squareVirtualExecution (square : SquarePrimitive S d κin κout R_sq)
    (A : Matrix (Fin d) (Fin n) S) (B : Matrix (Fin n) (Fin d) S) :
    (squareVirtualProgram (n := n) square).Execution (fun role : Role n d =>
      squareInitialView square.ownerA square.ownerB (leftSquare A role.1) (rightSquare B role.1) role.2) :=
  Parallel.execution (fun _ : Fin (count n d) => square.program) _
    (fun g => square.execute (leftSquare A g) (rightSquare B g))

theorem squareVirtualExecution_correct (square : SquarePrimitive S d κin κout R_sq)
    (A : Matrix (Fin d) (Fin n) S) (B : Matrix (Fin n) (Fin d) S)
    (g : Fin (count n d)) (i j : Fin d) :
    (squareVirtualExecution square A B).output (g, square.ownerOut i j) i j =
      partialProduct A B g i j := by
  exact square.correct (leftSquare A g) (rightSquare B g) (square.ownerOut i j) i j rfl

noncomputable def squareExecution (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n)
    (square : SquarePrimitive S d κin κout R_sq)
    (aggregation : VectorAggregationPrimitive S (count n d) d R_agg (rootGroup n d))
    (A : Matrix (Fin d) (Fin n) S) (B : Matrix (Fin n) (Fin d) S) :
    (squareProgram hn hd hdn square aggregation).Execution
      (GroupedExecution.ownedValues (placement hn hd hdn) (fun role : Role n d =>
        squareInitialView square.ownerA square.ownerB (leftSquare A role.1) (rightSquare B role.1) role.2)) :=
  ((GroupedExecution.groupedExecution (squareVirtualProgram (n := n) square)
      (placement hn hd hdn) (placement_injective hn hd hdn) (squareVirtualExecution square A B)).mapOutput
    (prepareRowPackets hn hd hdn square.ownerOut)).mapPayload
      Codecs.second Codecs.decodeSecond (fun _ => rfl)

theorem squareExecution_output (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n)
    (square : SquarePrimitive S d κin κout R_sq)
    (aggregation : VectorAggregationPrimitive S (count n d) d R_agg (rootGroup n d))
    (A : Matrix (Fin d) (Fin n) S) (B : Matrix (Fin n) (Fin d) S) :
    (squareExecution hn hd hdn square aggregation A B).output =
      ScheduledProtocol.sourceView (rowSource hn hd hdn square.ownerOut) (rowValues A B) := by
  change (fun physical => prepareRowPackets hn hd hdn square.ownerOut physical
    ((GroupedExecution.groupedExecution (squareVirtualProgram (n := n) square)
      (placement hn hd hdn) (placement_injective hn hd hdn) (squareVirtualExecution square A B)).output physical)) = _
  rw [GroupedExecution.groupedExecution_output]
  exact prepareRowPackets_correct hn hd hdn square.ownerOut A B _ (squareVirtualExecution_correct square A B)

noncomputable def rowsExecution (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n)
    (square : SquarePrimitive S d κin κout R_sq)
    (aggregation : VectorAggregationPrimitive S (count n d) d R_agg (rootGroup n d))
    (slot : RowPacket n d → Fin (2 * rowDegree d κout))
    (hlegal : StaticRouting.LegalOn Finset.univ (rowSource hn hd hdn square.ownerOut)
      (rowDestination hn hd hdn) slot)
    (A : Matrix (Fin d) (Fin n) S) (B : Matrix (Fin n) (Fin d) S) :
    (rowsProgram hn hd hdn square aggregation slot).Execution
      (ScheduledProtocol.sourceView (rowSource hn hd hdn square.ownerOut) (rowValues A B)) :=
  ((ScheduledProtocol.execution (rowSource hn hd hdn square.ownerOut) (rowDestination hn hd hdn)
      slot hlegal (rowValues A B)).mapOutput (prepareAggregationViews hn hd hdn)).mapPayload
        Codecs.third Codecs.decodeThird (fun _ => rfl)

theorem rowsExecution_output (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n)
    (square : SquarePrimitive S d κin κout R_sq)
    (aggregation : VectorAggregationPrimitive S (count n d) d R_agg (rootGroup n d))
    (slot : RowPacket n d → Fin (2 * rowDegree d κout))
    (hlegal : StaticRouting.LegalOn Finset.univ (rowSource hn hd hdn square.ownerOut)
      (rowDestination hn hd hdn) slot)
    (A : Matrix (Fin d) (Fin n) S) (B : Matrix (Fin n) (Fin d) S) :
    (rowsExecution hn hd hdn square aggregation slot hlegal A B).output =
      GroupedExecution.ownedValues (aggregationPlacement hn hd hdn) (aggregationViews A B) := by
  apply prepareAggregationViews_correct hn hd hdn A B
  exact ScheduledProtocol.output_exact _ _ slot hlegal (rowValues A B)

noncomputable def aggregationVirtualExecution
    (aggregation : VectorAggregationPrimitive S (count n d) d R_agg (rootGroup n d))
    (A : Matrix (Fin d) (Fin n) S) (B : Matrix (Fin n) (Fin d) S) :
    (aggregationVirtualProgram aggregation).Execution (aggregationViews A B) :=
  Parallel.execution (fun _ : Fin d => aggregation.program) (aggregationViews A B)
    (fun i => aggregation.execute (fun g => aggregationViews A B (i, g)))

theorem aggregationVirtualExecution_correct
    (aggregation : VectorAggregationPrimitive S (count n d) d R_agg (rootGroup n d))
    (A : Matrix (Fin d) (Fin n) S) (B : Matrix (Fin n) (Fin d) S) (i j : Fin d) :
    (aggregationVirtualExecution aggregation A B).output (i, rootGroup n d) j =
      ∑ g, partialProduct A B g i j := by
  exact aggregation.correct (fun g => aggregationViews A B (i, g)) j

noncomputable def aggregationExecution (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n)
    (square : SquarePrimitive S d κin κout R_sq)
    (aggregation : VectorAggregationPrimitive S (count n d) d R_agg (rootGroup n d))
    (A : Matrix (Fin d) (Fin n) S) (B : Matrix (Fin n) (Fin d) S) :
    (aggregationProgram hn hd hdn square aggregation).Execution
      (GroupedExecution.ownedValues (aggregationPlacement hn hd hdn) (aggregationViews A B)) :=
  ((GroupedExecution.groupedExecution (aggregationVirtualProgram aggregation)
      (aggregationPlacement hn hd hdn) (aggregationPlacement_injective hn hd hdn)
      (aggregationVirtualExecution aggregation A B)).mapOutput (finish hdn)).mapPayload
        Codecs.fourth Codecs.decodeFourth (fun _ => rfl)

theorem aggregationExecution_correct (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n)
    (square : SquarePrimitive S d κin κout R_sq)
    (aggregation : VectorAggregationPrimitive S (count n d) d R_agg (rootGroup n d))
    (A : Matrix (Fin d) (Fin n) S) (B : Matrix (Fin n) (Fin d) S)
    (physical : Fin n) (i j : Fin d) (howner : outputOwner hdn i j = physical) :
    (aggregationExecution hn hd hdn square aggregation A B).output physical i j = (A * B) i j := by
  change finish hdn physical
    ((GroupedExecution.groupedExecution (aggregationVirtualProgram aggregation)
      (aggregationPlacement hn hd hdn) (aggregationPlacement_injective hn hd hdn)
      (aggregationVirtualExecution aggregation A B)).output physical) i j = _
  rw [GroupedExecution.groupedExecution_output]
  exact finish_correct hn hd hdn A B _ (aggregationVirtualExecution_correct aggregation A B) physical i j howner

/-- Compose the four actual executions. Each equality at a phase boundary is
proved from the preceding local output; no matrix data move there for free. -/
theorem code_has_execution (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n)
    (square : SquarePrimitive S d κin κout R_sq)
    (aggregation : VectorAggregationPrimitive S (count n d) d R_agg (rootGroup n d))
    (ownerA : Fin d → Fin n → Fin n) (ownerB : Fin n → Fin d → Fin n)
    (inputSlot : InputPacket n d → Fin (2 * inputDegree d κ κin))
    (rowSlot : RowPacket n d → Fin (2 * rowDegree d κout))
    (hinput : StaticRouting.LegalOn Finset.univ (inputSource ownerA ownerB)
      (inputDestination hn hd hdn square.ownerA square.ownerB) inputSlot)
    (hrow : StaticRouting.LegalOn Finset.univ (rowSource hn hd hdn square.ownerOut)
      (rowDestination hn hd hdn) rowSlot)
    (A : Matrix (Fin d) (Fin n) S) (B : Matrix (Fin n) (Fin d) S) :
    ∃ run : (code hn hd hdn square aggregation ownerA ownerB inputSlot rowSlot).Execution
        (initialView ownerA ownerB A B),
      ∀ node i j, outputOwner hdn i j = node → run.output node i j = (A * B) i j := by
  let first := inputExecution hn hd hdn square aggregation ownerA ownerB inputSlot hinput A B
  let secondBase := squareExecution hn hd hdn square aggregation A B
  have hfirst := inputExecution_output hn hd hdn square aggregation ownerA ownerB inputSlot hinput A B
  let second := GroupedExecution.changeViews secondBase hfirst.symm
  have hsecond : second.output = ScheduledProtocol.sourceView
      (rowSource hn hd hdn square.ownerOut) (rowValues A B) :=
    (GroupedExecution.changeViews_output secondBase hfirst.symm).trans
      (squareExecution_output hn hd hdn square aggregation A B)
  let thirdBase := rowsExecution hn hd hdn square aggregation rowSlot hrow A B
  let third := GroupedExecution.changeViews thirdBase hsecond.symm
  have hthird : third.output = GroupedExecution.ownedValues
      (aggregationPlacement hn hd hdn) (aggregationViews A B) :=
    (GroupedExecution.changeViews_output thirdBase hsecond.symm).trans
      (rowsExecution_output hn hd hdn square aggregation rowSlot hrow A B)
  let fourthBase := aggregationExecution hn hd hdn square aggregation A B
  let fourth := GroupedExecution.changeViews fourthBase hthird.symm
  refine ⟨first.seq (second.seq (third.seq fourth)), ?_⟩
  intro node i j howner
  have hfinal : (first.seq (second.seq (third.seq fourth))).output node = fourthBase.output node := by
    rw [Program.Execution.seq_output, Program.Execution.seq_output, Program.Execution.seq_output]
    exact congrFun (GroupedExecution.changeViews_output fourthBase hthird.symm) node
  exact (congrArg (fun matrix => matrix i j) hfinal).trans
    (aggregationExecution_correct hn hd hdn square aggregation A B node i j howner)

/-- The cited square and vector primitives determine one DND program before
any input matrices. Both static routing schedules are derived from proved
loads, and every input pair receives an actual legal execution. -/
theorem exists_program (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n)
    (square : SquarePrimitive S d κin κout R_sq)
    (aggregation : VectorAggregationPrimitive S (count n d) d R_agg (rootGroup n d))
    (ownerA : Fin d → Fin n → Fin n) (ownerB : Fin n → Fin d → Fin n)
    (hA : ∀ node, (Finset.univ.filter (fun p : Fin d × Fin n => ownerA p.1 p.2 = node)).card ≤ κ * d)
    (hB : ∀ node, (Finset.univ.filter (fun p : Fin n × Fin d => ownerB p.1 p.2 = node)).card ≤ κ * d) :
    ∃ program : Program (Fin n) (ScheduledProtocol.Lookup (InputPacket n d) S)
        (PipelineState n d R_sq R_agg S square.State square.Payload aggregation.State aggregation.Payload)
        (Word n d S square.Payload aggregation.Payload) (Matrix (Fin d) (Fin d) S)
        (rounds d κ κin κout R_sq R_agg),
      ∀ A : Matrix (Fin d) (Fin n) S, ∀ B : Matrix (Fin n) (Fin d) S,
        ∃ run : program.Execution (initialView ownerA ownerB A B),
          ∀ node i j, outputOwner hdn i j = node → run.output node i j = (A * B) i j := by
  classical
  have hinitial (node : Fin n) :
      (Finset.univ.filter (fun p : InputPacket n d => inputSource ownerA ownerB p = node)).card ≤
        inputDegree d κ κin :=
    (input_source_load ownerA ownerB hA hB node).trans
      (Nat.mul_le_mul_right d (by omega : 2 * κ ≤ 2 * κ + 4 * κin))
  have hsquare (node : Fin n) :
      (Finset.univ.filter (fun p : InputPacket n d =>
        inputDestination hn hd hdn square.ownerA square.ownerB p = node)).card ≤ inputDegree d κ κin :=
    (input_destination_load hn hd hdn square.ownerA square.ownerB
      square.input_loadA square.input_loadB node).trans
      (Nat.mul_le_mul_right d (by omega : 4 * κin ≤ 2 * κ + 4 * κin))
  obtain ⟨inputSlot, hinput⟩ := StaticRouting.exists_schedule (inputSource ownerA ownerB)
    (inputDestination hn hd hdn square.ownerA square.ownerB) (inputDegree d κ κin) hinitial hsquare
  have hpartial (node : Fin n) :
      (Finset.univ.filter (fun p : RowPacket n d => rowSource hn hd hdn square.ownerOut p = node)).card ≤
        rowDegree d κout :=
    (row_source_load hn hd hdn square.ownerOut square.output_load node).trans
      (Nat.mul_le_mul_right d (by omega : 2 * κout ≤ 2 * κout + 2))
  have hrows (node : Fin n) :
      (Finset.univ.filter (fun p : RowPacket n d => rowDestination hn hd hdn p = node)).card ≤
        rowDegree d κout :=
    (row_destination_load hn hd hdn node).trans
      (Nat.mul_le_mul_right d (by omega : 2 ≤ 2 * κout + 2))
  obtain ⟨rowSlot, hrow⟩ := StaticRouting.exists_schedule (rowSource hn hd hdn square.ownerOut)
    (rowDestination hn hd hdn) (rowDegree d κout) hpartial hrows
  refine ⟨code hn hd hdn square aggregation ownerA ownerB inputSlot rowSlot, ?_⟩
  intro A B
  exact code_has_execution hn hd hdn square aggregation ownerA ownerB inputSlot rowSlot hinput hrow A B

theorem rounds_eq (d κ κin κout R_sq R_agg : ℕ) :
    rounds d κ κin κout R_sq R_agg =
      (4 * κ + 8 * κin + 4 * κout + 4) * d + 4 * R_sq + 4 * R_agg := by
  simp only [rounds, inputDegree, rowDegree]
  nlinarith

theorem rounds_le_cost (d κ κin κout R_sq R_agg : ℕ) :
    rounds d κ κin κout R_sq R_agg ≤
      (4 * κ + 8 * κin + 4 * κout + 8) * (d + R_sq + R_agg) := by
  rw [rounds_eq]
  have hd := Nat.mul_le_mul_right d
    (show 4 * κ + 8 * κin + 4 * κout + 4 ≤ 4 * κ + 8 * κin + 4 * κout + 8 by omega)
  have hs := Nat.mul_le_mul_right R_sq
    (show 4 ≤ 4 * κ + 8 * κin + 4 * κout + 8 by omega)
  have ha := Nat.mul_le_mul_right R_agg
    (show 4 ≤ 4 * κ + 8 * κin + 4 * κout + 8 by omega)
  nlinarith only [hd, hs, ha]

theorem output_load (hdn : d ≤ n) (node : Fin n) :
    (Finset.univ.filter (fun ij : Fin d × Fin d => outputOwner hdn ij.1 ij.2 = node)).card ≤ d := by
  classical
  have h := Finset.card_le_card_of_injOn
    (s := Finset.univ.filter (fun ij : Fin d × Fin d => outputOwner hdn ij.1 ij.2 = node))
    (t := Finset.univ) (fun ij => ij.2) (fun _ _ => Finset.mem_univ _) (by
      intro p hp q hq heq
      apply Prod.ext
      · have hcast := (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm
        apply Fin.ext
        simpa only [outputOwner, Fin.val_castLE] using congrArg Fin.val hcast
      · exact heq)
  simpa only [Finset.card_univ, Fintype.card_fin] using h

omit [Semiring S] in
/-- Every tag and packet label is charged. The primitive payload bounds are
relative to the original n physical processors, not the smaller group size d. -/
theorem payload_card_le {Q A : Type*} [Fintype S] [Fintype Q] [Fintype A]
    {c cq ca : ℕ} (hn : 1 < n) (hd : 0 < d) (hdn : d ≤ n)
    (hS : Fintype.card S ≤ n ^ c) (hQ : Fintype.card Q ≤ n ^ cq)
    (hA : Fintype.card A ≤ n ^ ca) :
    Fintype.card (Word n d S Q A) ≤ n ^ (c + cq + ca + 6) := by
  have hnpos : 0 < n := by omega
  have hn2 : 2 ≤ n := by omega
  have hdnMul := Nat.mul_le_mul_right n hdn
  have hnCube := Nat.mul_le_mul_left (n * n) hn2
  have hroleNum : count n d * d ≤ n ^ 2 := by
    have hp := padded_size hnpos hd hdn
    have hs := Nat.mul_le_mul_left n hn2
    nlinarith only [hp, hs]
  have hrole : Fintype.card (Role n d) ≤ n ^ 2 := by
    simpa only [Role, Fintype.card_prod, Fintype.card_fin] using hroleNum
  have hagrole : Fintype.card (AggregationRole n d) ≤ n ^ 2 := by
    simpa only [AggregationRole, Fintype.card_prod, Fintype.card_fin, Nat.mul_comm] using hroleNum
  have hinputNum : d * n + n * d ≤ n ^ 3 := by nlinarith only [hdnMul, hnCube]
  have hinput : Fintype.card (InputPacket n d) ≤ n ^ 3 := by
    simpa only [InputPacket, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] using hinputNum
  have hrowNum : count n d * (d * d) ≤ n ^ 3 := by
    have hp := Nat.mul_le_mul_right d (padded_size hnpos hd hdn)
    nlinarith only [hp, hdnMul, hnCube]
  have hrow : Fintype.card (RowPacket n d) ≤ n ^ 3 := by
    simpa only [RowPacket, Fintype.card_prod, Fintype.card_fin] using hrowNum
  have hfirst : Fintype.card (InputPacket n d × S) ≤ n ^ (c + 3) := by
    calc
      _ = Fintype.card (InputPacket n d) * Fintype.card S := Fintype.card_prod _ _
      _ ≤ n ^ 3 * n ^ c := Nat.mul_le_mul hinput hS
      _ = _ := by simp only [← pow_add]; congr 1; omega
  have hsecond : Fintype.card (SquareWord n d Q) ≤ n ^ (cq + 4) := by
    calc
      _ = Fintype.card (Role n d) * (Fintype.card (Role n d) * Fintype.card Q) := by
        simp only [SquareWord, GroupedExecution.Tag, Fintype.card_prod]
      _ ≤ n ^ 2 * (n ^ 2 * n ^ cq) := Nat.mul_le_mul hrole (Nat.mul_le_mul hrole hQ)
      _ = _ := by simp only [← pow_add]; congr 1; omega
  have hthird : Fintype.card (RowPacket n d × S) ≤ n ^ (c + 3) := by
    calc
      _ = Fintype.card (RowPacket n d) * Fintype.card S := Fintype.card_prod _ _
      _ ≤ n ^ 3 * n ^ c := Nat.mul_le_mul hrow hS
      _ = _ := by simp only [← pow_add]; congr 1; omega
  have hfourth : Fintype.card (AggregationWord n d A) ≤ n ^ (ca + 4) := by
    calc
      _ = Fintype.card (AggregationRole n d) * (Fintype.card (AggregationRole n d) * Fintype.card A) := by
        simp only [AggregationWord, GroupedExecution.Tag, Fintype.card_prod]
      _ ≤ n ^ 2 * (n ^ 2 * n ^ ca) := Nat.mul_le_mul hagrole (Nat.mul_le_mul hagrole hA)
      _ = _ := by simp only [← pow_add]; congr 1; omega
  let E := c + cq + ca + 4
  have h1 := hfirst.trans (Nat.pow_le_pow_right hnpos (show c + 3 ≤ E by dsimp [E]; omega))
  have h2 := hsecond.trans (Nat.pow_le_pow_right hnpos (show cq + 4 ≤ E by dsimp [E]; omega))
  have h3 := hthird.trans (Nat.pow_le_pow_right hnpos (show c + 3 ≤ E by dsimp [E]; omega))
  have h4 := hfourth.trans (Nat.pow_le_pow_right hnpos (show ca + 4 ≤ E by dsimp [E]; omega))
  have hnFour : 4 ≤ n ^ 2 := by nlinarith
  calc
    _ = Fintype.card (InputPacket n d × S) + (Fintype.card (SquareWord n d Q) +
        (Fintype.card (RowPacket n d × S) + Fintype.card (AggregationWord n d A))) := by
      simp only [Word, Fintype.card_sum]
    _ ≤ 4 * n ^ E := by omega
    _ ≤ n ^ 2 * n ^ E := Nat.mul_le_mul_right (n ^ E) hnFour
    _ = _ := by simp only [← pow_add]; congr 1; dsimp [E]; omega

/-- Complete finite word-alphabet form of the DND algorithm: both cited
prerequisites are visible, while construction, legal execution, padding,
balanced outputs and the full O(d + R_sq + R_agg) cost are conclusions. -/
theorem exists_word_program [Fintype S] {c cq ca : ℕ}
    (hn : 1 < n) (hd : 0 < d) (hdn : d ≤ n)
    (square : SquarePrimitive S d κin κout R_sq)
    (aggregation : VectorAggregationPrimitive S (count n d) d R_agg (rootGroup n d))
    [Fintype square.Payload] [Fintype aggregation.Payload]
    (hS : Fintype.card S ≤ n ^ c)
    (hQ : Fintype.card square.Payload ≤ n ^ cq)
    (hAgg : Fintype.card aggregation.Payload ≤ n ^ ca)
    (ownerA : Fin d → Fin n → Fin n) (ownerB : Fin n → Fin d → Fin n)
    (hA : ∀ node, (Finset.univ.filter (fun p : Fin d × Fin n => ownerA p.1 p.2 = node)).card ≤ κ * d)
    (hB : ∀ node, (Finset.univ.filter (fun p : Fin n × Fin d => ownerB p.1 p.2 = node)).card ≤ κ * d) :
    ∃ program : Program (Fin n) (ScheduledProtocol.Lookup (InputPacket n d) S)
        (PipelineState n d R_sq R_agg S square.State square.Payload aggregation.State aggregation.Payload)
        (Word n d S square.Payload aggregation.Payload) (Matrix (Fin d) (Fin d) S)
        (rounds d κ κin κout R_sq R_agg),
      Fintype.card (Word n d S square.Payload aggregation.Payload) ≤ n ^ (c + cq + ca + 6) ∧
      (∀ node : Fin n, (Finset.univ.filter
        (fun ij : Fin d × Fin d => outputOwner hdn ij.1 ij.2 = node)).card ≤ d) ∧
      rounds d κ κin κout R_sq R_agg ≤
        (4 * κ + 8 * κin + 4 * κout + 8) * (d + R_sq + R_agg) ∧
      ∀ A : Matrix (Fin d) (Fin n) S, ∀ B : Matrix (Fin n) (Fin d) S,
        ∃ run : program.Execution (initialView ownerA ownerB A B),
          ∀ node i j, outputOwner hdn i j = node → run.output node i j = (A * B) i j := by
  obtain ⟨program, hprogram⟩ := exists_program (show 0 < n by omega) hd hdn
    square aggregation ownerA ownerB hA hB
  exact ⟨program, payload_card_le hn hd hdn hS hQ hAgg, output_load hdn,
    rounds_le_cost d κ κin κout R_sq R_agg, hprogram⟩

end Pipeline

end RectangularMM.DNDUpperBound
