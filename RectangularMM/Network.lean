module

public import RectangularMM.CanonicalDND
public import RectangularMM.LocalProtocol
public import RectangularMM.DistributedLowerBound
public import RectangularMM.DNDLowerBound

@[expose] public section

/-!
# Global deterministic low-bandwidth executions

A program chooses its outgoing destination and payload from its own local state.
An execution records all states and actual legal message deliveries. Initial
states contain only the supplied local views; transitions read only that state
and one incoming observation. No public communication schedule is assumed.

The lower-bound bridge below derives the local encoding/decoding interface from
these operational equations. In particular, correctness of matrix multiplication
is not assumed to imply an information bound: the information bound is proved
by the independently formalized exposure and counting theorems.
-/

open scoped BigOperators

namespace RectangularMM.Network

open RectangularMM.Communication

/-- A deterministic synchronous program with unrestricted local computation.
The round index and processor name are public; private data enter only through
that processor's local state. -/
structure Program (Node View State Payload Output : Type*) (rounds : ℕ) where
  init : Node → View → State
  send : Fin rounds → Node → State → Option (Node × Payload)
  step : Fin rounds → Node → State → Observation Node Payload → State
  finish : Node → State → Output

namespace Program

variable {Node View State Payload Output : Type*} {rounds : ℕ}

/-- The local receiver induced by a global program at one processor. -/
def receiver (program : Program Node View State Payload Output rounds) (node : Node) :
    LocalProtocol.Receiver View State Node Payload Output rounds where
  init := program.init node
  step time state incoming := program.step time node state incoming
  finish := program.finish node

/-- A complete execution, with local initialization, locally determined sends,
exact delivery, and state transitions. The two optional message maps in each
`LegalRound` enforce at most one send and receive per processor. -/
structure Execution (program : Program Node View State Payload Output rounds)
    (views : Node → View) where
  state : Fin (rounds + 1) → Node → State
  traffic : Fin rounds → CanonicalDND.LegalRound Node Payload
  initial : ∀ node, state 0 node = program.init node (views node)
  outgoing : ∀ time node,
    (traffic time).outgoing node = program.send time node (state time.castSucc node)
  noSelfSend : ∀ time node payload,
    (traffic time).outgoing node ≠ some (node, payload)
  transition : ∀ time node,
    state time.succ node =
      program.step time node (state time.castSucc node) ((traffic time).incoming node)

namespace Execution

variable {program : Program Node View State Payload Output rounds} {views : Node → View}

/-- Incoming observations include the actual sender and distinguish silence. -/
def incoming (execution : program.Execution views) (node : Node) :
    Transcript Node Payload rounds :=
  fun time => (execution.traffic time).incoming node

/-- Each global execution induces an actual local execution of the receiver. -/
def localExecution (execution : program.Execution views) (node : Node) :
    (program.receiver node).Execution (views node) (execution.incoming node) where
  state time := execution.state time node
  initial := execution.initial node
  transition time := execution.transition time node

/-- The output physically held at the end of the execution. -/
def output (execution : program.Execution views) (node : Node) : Output :=
  program.finish node (execution.state (Fin.last rounds) node)

/-- A processor's output is determined by its local initial view and its actual
incoming observations; this follows from the transition equations. -/
theorem output_eq_run (execution : program.Execution views) (node : Node) :
    execution.output node =
      (program.receiver node).run (views node) (execution.incoming node) := by
  exact (execution.localExecution node).output_eq_run

/-- Identical initial views and incoming observations force identical outputs,
even when the two executions choose different messages elsewhere. -/
theorem output_eq_of_local_history {otherViews : Node → View}
    (execution : program.Execution views) (other : program.Execution otherViews)
    (node : Node) (hview : views node = otherViews node)
    (hhistory : execution.incoming node = other.incoming node) :
    execution.output node = other.output node := by
  rw [execution.output_eq_run, other.output_eq_run, hview, hhistory]

end Execution

/-- Unrestricted local postprocessing adds no communication rounds. -/
def mapOutput {Output' : Type*}
    (program : Program Node View State Payload Output rounds)
    (f : Node → Output → Output') : Program Node View State Payload Output' rounds where
  init := program.init
  send := program.send
  step := program.step
  finish node state := f node (program.finish node state)

namespace Execution

variable {program : Program Node View State Payload Output rounds} {views : Node → View}

/-- Reuse exactly the same states and network deliveries when changing only
local output computation. -/
def mapOutput {Output' : Type*} (execution : program.Execution views)
    (f : Node → Output → Output') : (program.mapOutput f).Execution views where
  state := execution.state
  traffic := execution.traffic
  initial := execution.initial
  outgoing := execution.outgoing
  noSelfSend := execution.noSelfSend
  transition := execution.transition

@[simp] theorem mapOutput_output {Output' : Type*} (execution : program.Execution views)
    (f : Node → Output → Output') (node : Node) :
    (execution.mapOutput f).output node = f node (execution.output node) := rfl

end Execution
end Program

/-- The repaired NDN lower bound applies to actual deterministic global
executions with arbitrary fixed output owners and balanced initial knowledge.
Every correctness assumption concerns multiplication, never the lower bound. -/
theorem ndn_execution_round_bound
    {S View State Payload : Type*} [Semiring S] [Fintype S] [Fintype Payload]
    (n d κ rounds a b C : ℕ) (hn : 1 < n) (hd : 0 < d)
    (hlarge : (8 * κ) * (8 * κ) ≤ n)
    (owner : Fin n → Fin n → Fin n)
    (knownA : Fin n → Fin n → Finset (Fin d))
    (knownB : Fin n → Finset (Fin d × Fin n))
    (hknownA : ∀ p, (∑ i, (knownA p i).card) ≤ κ * d)
    (hknownB : ∀ p, (knownB p).card ≤ κ * d)
    (ha : 0 < a) (hb : 0 < b)
    (halphabet : n ^ a ≤ Fintype.card S ^ b)
    (hobservation : 1 + n * Fintype.card Payload ≤ n ^ C)
    (view : Fin n → Matrix (Fin n) (Fin d) S → Matrix (Fin d) (Fin n) S → View)
    (program : Program (Fin n) View State Payload (Matrix (Fin n) (Fin n) S) rounds)
    (execute : ∀ A B, program.Execution (fun p => view p A B))
    (locality : ∀ p A A' B B',
      (∀ i k, k ∈ knownA p i → A i k = A' i k) →
      (∀ k j, (k, j) ∈ knownB p → B k j = B' k j) → view p A B = view p A' B')
    (correct : ∀ A B p i j, owner i j = p →
      (execute A B).output p i j = (A * B) i j) :
    a * Nat.sqrt n * min d (Nat.sqrt n) ≤ 8 * b * C * rounds := by
  apply distributed_rectangular_sqrt_round_bound n d κ rounds a b C hn hd hlarge
    owner knownA knownB hknownA hknownB ha hb halphabet hobservation view
    (fun p A B => (execute A B).incoming p)
    (fun p initial history => (program.receiver p).run initial history) locality
  intro p A B i j howner
  have h := correct A B p i j howner
  rw [Program.Execution.output_eq_run] at h
  exact h


/-- The direct DND information bound also holds for actual legal global
executions, with no fixed communication schedule required. -/
theorem dnd_execution_round_bound
    {S View State Payload : Type*} [Semiring S] [Fintype S] [Fintype Payload]
    (n d κ rounds a b C : ℕ) (hn : 1 < n) (hd : 0 < d) (hdn : d ≤ n)
    (hlarge : 8 * κ * κ ≤ n)
    (owner : Fin d → Fin d → Fin n)
    (knownA : Fin n → Finset (Fin d × Fin n))
    (knownB : Fin n → Finset (Fin n × Fin d))
    (hknownA : ∀ p, (knownA p).card ≤ κ * d)
    (hknownB : ∀ p, (knownB p).card ≤ κ * d)
    (ha : 0 < a) (hb : 0 < b)
    (halphabet : n ^ a ≤ Fintype.card S ^ b)
    (hobservation : 1 + n * Fintype.card Payload ≤ n ^ C)
    (view : Fin n → Matrix (Fin d) (Fin n) S → Matrix (Fin n) (Fin d) S → View)
    (program : Program (Fin n) View State Payload (Matrix (Fin d) (Fin d) S) rounds)
    (execute : ∀ A B, program.Execution (fun p => view p A B))
    (locality : ∀ p A A' B B',
      (∀ i k, (i, k) ∈ knownA p → A i k = A' i k) →
      (∀ k j, (k, j) ∈ knownB p → B k j = B' k j) → view p A B = view p A' B')
    (correct : ∀ A B p i j, owner i j = p →
      (execute A B).output p i j = (A * B) i j) :
    a * d * d ≤ 4 * b * C * rounds * n := by
  apply distributed_dnd_round_bound n d κ rounds a b C hn hd hdn hlarge
    owner knownA knownB hknownA hknownB ha hb halphabet hobservation view
    (fun p A B => (execute A B).incoming p)
    (fun p initial history => (program.receiver p).run initial history) locality
  intro p A B i j howner
  have h := correct A B p i j howner
  rw [Program.Execution.output_eq_run] at h
  exact h

end RectangularMM.Network
