module

public import RectangularMM.Communication

@[expose] public section

/-!
# Deterministic local receiver semantics

A receiver has an arbitrary state space, a fixed initialization function, a
deterministic transition for each round, and a final output function. An
incoming observation includes the sender and payload, or observable silence.
The recurrence below explicitly executes these transitions. We prove that every
state trajectory satisfying the local transition equations equals the canonical
execution, and derive finite information bounds for recoverable inputs.

This is local semantics, not a complete network model. In particular, this file
does not prove that a global execution obeys the one-send/one-receive restriction,
that global routing delivers a particular transcript, or that matrix outputs
expose independent unknown entries. Applications must establish those facts
separately. A receiver's choices to send can be encoded in its state and local
transition; any externally visible response to those choices must occur in the
incoming observation rather than serving as an uncounted information channel.
-/

namespace RectangularMM.LocalProtocol

open RectangularMM.Communication

/-- A deterministic receiver with unrestricted local state and computation.
`View` describes its initially available information. -/
structure Receiver (View State Node Payload Output : Type*) (rounds : ℕ) where
  init : View → State
  step : Fin rounds → State → Observation Node Payload → State
  finish : State → Output

namespace Receiver

variable {View State Node Payload Output : Type*} {rounds : ℕ}
variable (receiver : Receiver View State Node Payload Output rounds)

/-- Execute the first `r` transitions. Values beyond `rounds` stay constant,
making this a total recurrence while preserving the specified finite run. -/
def runPrefix (view : View) (trace : Transcript Node Payload rounds) : ℕ → State
  | 0 => receiver.init view
  | r + 1 =>
      if hr : r < rounds then
        receiver.step ⟨r, hr⟩ (runPrefix view trace r) (trace ⟨r, hr⟩)
      else runPrefix view trace r

@[simp]
theorem runPrefix_zero (view : View) (trace : Transcript Node Payload rounds) :
    receiver.runPrefix view trace 0 = receiver.init view := rfl

/-- A run performs exactly the specified deterministic transition at each
valid round, using the observation from that round. -/
theorem runPrefix_succ (view : View) (trace : Transcript Node Payload rounds)
    (r : ℕ) (hr : r < rounds) :
    receiver.runPrefix view trace (r + 1) =
      receiver.step ⟨r, hr⟩ (receiver.runPrefix view trace r) (trace ⟨r, hr⟩) := by
  simp only [runPrefix, dif_pos hr]

/-- Prefix causality: the state after r rounds is determined by the initial
state and observations strictly before r. Future observations are irrelevant. -/
theorem runPrefix_eq_of_history
    {view₁ view₂ : View} {trace₁ trace₂ : Transcript Node Payload rounds}
    (hinitial : receiver.init view₁ = receiver.init view₂) (r : ℕ) :
    (∀ i : Fin rounds, i.val < r → trace₁ i = trace₂ i) →
      receiver.runPrefix view₁ trace₁ r = receiver.runPrefix view₂ trace₂ r := by
  induction r with
  | zero =>
      intro _
      exact hinitial
  | succ r ih =>
      intro htrace
      have hprior : receiver.runPrefix view₁ trace₁ r =
          receiver.runPrefix view₂ trace₂ r :=
        ih (fun i hi => htrace i (Nat.lt_succ_of_lt hi))
      simp only [runPrefix]
      split
      · rename_i hr
        rw [hprior, htrace ⟨r, hr⟩ (Nat.lt_succ_self r)]
      · exact hprior

/-- The receiver's final output after the given number of rounds. -/
def run (view : View) (trace : Transcript Node Payload rounds) : Output :=
  receiver.finish (receiver.runPrefix view trace rounds)

/-- Equal initial states and equal complete transcripts imply equal outputs. -/
theorem run_eq_of_history
    {view₁ view₂ : View} {trace₁ trace₂ : Transcript Node Payload rounds}
    (hinitial : receiver.init view₁ = receiver.init view₂)
    (htrace : trace₁ = trace₂) :
    receiver.run view₁ trace₁ = receiver.run view₂ trace₂ := by
  apply congrArg receiver.finish
  apply receiver.runPrefix_eq_of_history hinitial
  intro i _
  exact congrFun htrace i

/-- A supplied local execution records all states and satisfies the actual
initialization and transition equations. This is not an assumed information
bound or an assumed factorization of the final output. -/
structure Execution (view : View) (trace : Transcript Node Payload rounds) where
  state : Fin (rounds + 1) → State
  initial : state 0 = receiver.init view
  transition : ∀ i : Fin rounds,
    state i.succ = receiver.step i (state i.castSucc) (trace i)

namespace Execution

variable {receiver} {view : View} {trace : Transcript Node Payload rounds}

/-- Uniqueness of deterministic local executions, proved one transition at
a time. The state space is not assumed finite. -/
theorem state_eq_runPrefix (execution : receiver.Execution view trace)
    (i : Fin (rounds + 1)) :
    execution.state i = receiver.runPrefix view trace i.val := by
  induction i using Fin.induction with
  | zero => exact execution.initial
  | succ i ih =>
      change execution.state i.succ = receiver.runPrefix view trace (i.val + 1)
      rw [execution.transition, ih, receiver.runPrefix_succ view trace i.val i.isLt]
      rfl

/-- Every locally valid trajectory has the output computed by the recurrence. -/
theorem output_eq_run (execution : receiver.Execution view trace) :
    receiver.finish (execution.state (Fin.last rounds)) = receiver.run view trace := by
  exact congrArg receiver.finish (execution.state_eq_runPrefix (Fin.last rounds))

end Execution

/-- The recurrence itself provides a trajectory satisfying the local equations. -/
def canonicalExecution (view : View) (trace : Transcript Node Payload rounds) :
    receiver.Execution view trace where
  state i := receiver.runPrefix view trace i.val
  initial := rfl
  transition i := receiver.runPrefix_succ view trace i.val i.isLt

/-- Recoverable inputs are bounded by the initial-view alphabet times the
incoming-transcript alphabet. Initial information is charged explicitly. -/
theorem recoverable_input_capacity
    {X : Type*} [Fintype X] [Fintype View] [Fintype Node] [Fintype Payload]
    (initialView : X → View) (incoming : X → Transcript Node Payload rounds)
    (decode : Output → X)
    (correct : ∀ x, decode (receiver.run (initialView x) (incoming x)) = x) :
    Fintype.card X ≤ Fintype.card View *
      (1 + Fintype.card Node * Fintype.card Payload) ^ rounds := by
  let encode : X → View × Transcript Node Payload rounds :=
    fun x => (initialView x, incoming x)
  have hinjective : Function.Injective encode := by
    intro x y h
    have hview : initialView x = initialView y := congrArg Prod.fst h
    have htrace : incoming x = incoming y := congrArg Prod.snd h
    calc
      x = decode (receiver.run (initialView x) (incoming x)) := (correct x).symm
      _ = decode (receiver.run (initialView y) (incoming y)) := by rw [hview, htrace]
      _ = y := correct y
  simpa only [Fintype.card_prod, transcript_card] using
    Fintype.card_le_of_injective encode hinjective

/-- Capacity for any supplied executions that satisfy the local transition
equations and recover the input, using the proved execution-uniqueness bridge. -/
theorem execution_recoverable_input_capacity
    {X : Type*} [Fintype X] [Fintype View] [Fintype Node] [Fintype Payload]
    (initialView : X → View) (incoming : X → Transcript Node Payload rounds)
    (executions : ∀ x, receiver.Execution (initialView x) (incoming x))
    (decode : Output → X)
    (correct : ∀ x,
      decode (receiver.finish ((executions x).state (Fin.last rounds))) = x) :
    Fintype.card X ≤ Fintype.card View *
      (1 + Fintype.card Node * Fintype.card Payload) ^ rounds := by
  apply receiver.recoverable_input_capacity initialView incoming decode
  intro x
  rw [← (executions x).output_eq_run]
  exact correct x

/-- Specialization to k independent unknown q-ary entries. The finite View
factor charges the initial information even when it varies with the input. -/
theorem recoverable_vector_capacity_with_view
    [Fintype View] [Fintype Node] [Fintype Payload]
    (q k : ℕ) (initialView : (Fin k → Fin q) → View)
    (incoming : (Fin k → Fin q) → Transcript Node Payload rounds)
    (decode : Output → (Fin k → Fin q))
    (correct : ∀ x, decode (receiver.run (initialView x) (incoming x)) = x) :
    q ^ k ≤ Fintype.card View *
      (1 + Fintype.card Node * Fintype.card Payload) ^ rounds := by
  simpa only [Fintype.card_pi_const, Fintype.card_fin] using
    receiver.recoverable_input_capacity initialView incoming decode correct

/-- When the receiver's initial view is fixed, it carries no information about
the unknown entries, so the additional View factor is unnecessary. -/
theorem recoverable_vector_capacity_fixed_view
    [Fintype Node] [Fintype Payload]
    (q k : ℕ) (view : View)
    (incoming : (Fin k → Fin q) → Transcript Node Payload rounds)
    (decode : Output → (Fin k → Fin q))
    (correct : ∀ x, decode (receiver.run view (incoming x)) = x) :
    q ^ k ≤ (1 + Fintype.card Node * Fintype.card Payload) ^ rounds := by
  exact Communication.recoverable_vector_capacity q k rounds incoming
    (fun trace => decode (receiver.run view trace)) correct

end Receiver
end RectangularMM.LocalProtocol
