module

public import RectangularMM.Network

@[expose] public section

/-! # Uniqueness of legal deterministic global executions
Exact delivery fixes every incoming observation, including silence, once the
local outgoing actions are fixed. Thus an execution witness cannot introduce
favorable nondeterministic behavior into an algorithm specification.
-/

namespace RectangularMM.CanonicalDND.LegalRound

variable {Node Payload : Type*}

theorem incoming_eq_of_outgoing_eq (first second : LegalRound Node Payload)
    (h : first.outgoing = second.outgoing) : first.incoming = second.incoming := by
  funext node
  cases hfirst : first.incoming node with
  | none =>
    cases hsecond : second.incoming node with
    | none => rfl
    | some message =>
      obtain ⟨sender, payload⟩ := message
      have hout := (second.delivered sender node payload).mpr hsecond
      rw [← h] at hout
      have hin := (first.delivered sender node payload).mp hout
      rw [hfirst] at hin
      contradiction
  | some message =>
    obtain ⟨sender, payload⟩ := message
    have hout := (first.delivered sender node payload).mpr hfirst
    rw [h] at hout
    exact ((second.delivered sender node payload).mp hout).symm

end RectangularMM.CanonicalDND.LegalRound

namespace RectangularMM.Network.Program.Execution

variable {Node View State Payload Output : Type*} {rounds : ℕ}
    {program : Program Node View State Payload Output rounds} {views : Node → View}

/-- For fixed initial local views, every legal execution has exactly the same
state at every processor and every time. -/
theorem state_unique (first second : program.Execution views) : first.state = second.state := by
  funext time
  induction time using Fin.induction with
  | zero =>
    funext node
    exact (first.initial node).trans (second.initial node).symm
  | succ time ih =>
    have hout : (first.traffic time).outgoing = (second.traffic time).outgoing := by
      funext node
      rw [first.outgoing, second.outgoing, congrFun ih node]
    have hin := (first.traffic time).incoming_eq_of_outgoing_eq (second.traffic time) hout
    funext node
    rw [first.transition, second.transition, congrFun ih node, congrFun hin node]

/-- Choosing an execution witness cannot change the computed answer. -/
theorem output_unique (first second : program.Execution views) : first.output = second.output := by
  funext node
  change program.finish node (first.state (Fin.last rounds) node) =
    program.finish node (second.state (Fin.last rounds) node)
  rw [state_unique first second]

end RectangularMM.Network.Program.Execution
