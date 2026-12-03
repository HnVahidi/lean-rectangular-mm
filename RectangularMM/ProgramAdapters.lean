module

public import RectangularMM.Network

@[expose] public section

/-! # Local program adapters
All transformations below operate independently at each processor and preserve
actual network traffic and the number of rounds. They provide no free remote data.
-/

universe vLift

namespace RectangularMM.Network.Program

variable {Node View View' State Payload Output Extra : Type*} {rounds : ℕ}

/-- Change each processor's initial input using a local function. -/
def mapView (program : Program Node View State Payload Output rounds)
    (f : Node → View' → View) : Program Node View' State Payload Output rounds where
  init node input := program.init node (f node input)
  send := program.send
  step := program.step
  finish := program.finish

/-- Retain local data across a subroutine without revealing it to the subroutine. -/
def withMemory (program : Program Node View State Payload Output rounds) :
    Program Node (Extra × View) (Extra × State) Payload (Extra × Output) rounds where
  init node input := (input.1, program.init node input.2)
  send time node state := program.send time node state.2
  step time node state incoming := (state.1, program.step time node state.2 incoming)
  finish node state := (state.1, program.finish node state.2)

/-- Universe lifting changes only the representation of local state. -/
def liftState (program : Program Node View State Payload Output rounds) :
    Program Node View (ULift.{vLift} State) Payload Output rounds where
  init node input := ⟨program.init node input⟩
  send time node state := program.send time node state.down
  step time node state incoming := ⟨program.step time node state.down incoming⟩
  finish node state := program.finish node state.down

/-- An arbitrary local computation is a zero-round program. -/
def pure (f : Node → View → Output) : Program Node View View Payload Output 0 where
  init _ input := input
  send time := Fin.elim0 time
  step time := Fin.elim0 time
  finish := f

namespace Execution

variable {program : Program Node View State Payload Output rounds}

/-- Change only the spelling of an equal local-view array. -/
def rebaseViews {views otherViews : Node → View}
    (execution : program.Execution views) (h : otherViews = views) :
    program.Execution otherViews := h.symm ▸ execution

@[simp] theorem rebaseViews_output {views otherViews : Node → View}
    (execution : program.Execution views) (h : otherViews = views) (node : Node) :
    (execution.rebaseViews h).output node = execution.output node := by
  cases h
  rfl

/-- Execute a local input adapter before the original program. -/
def mapView (f : Node → View' → View) (views : Node → View')
    (execution : program.Execution (fun node => f node (views node))) :
    (program.mapView f).Execution views where
  state := execution.state
  traffic := execution.traffic
  initial := execution.initial
  outgoing := execution.outgoing
  noSelfSend := execution.noSelfSend
  transition := execution.transition

@[simp] theorem mapView_output (f : Node → View' → View) (views : Node → View')
    (execution : program.Execution (fun node => f node (views node))) (node : Node) :
    (execution.mapView f views).output node = execution.output node := rfl

/-- Retaining memory does not alter any message or local subroutine state. -/
def withMemory {views : Node → View} (execution : program.Execution views)
    (memory : Node → Extra) :
    (program.withMemory (Extra := Extra)).Execution (fun node => (memory node, views node)) where
  state time node := (memory node, execution.state time node)
  traffic := execution.traffic
  initial node := congrArg (fun state => (memory node, state)) (execution.initial node)
  outgoing := execution.outgoing
  noSelfSend := execution.noSelfSend
  transition time node :=
    congrArg (fun state => (memory node, state)) (execution.transition time node)

@[simp] theorem withMemory_output {views : Node → View}
    (execution : program.Execution views) (memory : Node → Extra) (node : Node) :
    (execution.withMemory memory).output node = (memory node, execution.output node) := rfl

/-- Lift every state of a concrete execution. -/
def liftState {views : Node → View} (execution : program.Execution views) :
    (show Program Node View (ULift.{vLift} State) Payload Output rounds from program.liftState).Execution views where
  state time node := ⟨execution.state time node⟩
  traffic := execution.traffic
  initial node := congrArg ULift.up (execution.initial node)
  outgoing := execution.outgoing
  noSelfSend := execution.noSelfSend
  transition time node := congrArg ULift.up (execution.transition time node)

@[simp] theorem liftState_output {views : Node → View}
    (execution : program.Execution views) (node : Node) :
    (execution.liftState).output node = execution.output node := rfl

/-- The actual execution of a zero-round local program. -/
def pure (f : Node → View → Output) (views : Node → View) :
    (Program.pure (Payload := Payload) f).Execution views where
  state _ := views
  traffic time := Fin.elim0 time
  initial _ := rfl
  outgoing time := Fin.elim0 time
  noSelfSend time := Fin.elim0 time
  transition time := Fin.elim0 time

@[simp] theorem pure_output (f : Node → View → Output) (views : Node → View) (node : Node) :
    (Execution.pure (Payload := Payload) f views).output node = f node (views node) := rfl

end Execution
end RectangularMM.Network.Program
