module

public import RectangularMM.Network

@[expose] public section

/-! # Parallel execution on disjoint processor groups
The group label is preserved by every send. Each processor sees only its own
input and state, and an actual family of executions yields one legal execution
on product-labelled processors with the same round count.
-/

namespace RectangularMM.Parallel

open RectangularMM.CanonicalDND RectangularMM.Communication RectangularMM.Network

variable {Group Node View State Payload Output : Type*} {R : ℕ}

def embedObservation (group : Group) : Observation Node Payload → Observation (Group × Node) Payload :=
  Option.map (fun message => ((group, message.1), message.2))

def projectObservation : Observation (Group × Node) Payload → Observation Node Payload :=
  Option.map (fun message => (message.1.2, message.2))

theorem embedObservation_iff (group other : Group) (message : Observation Node Payload)
    (node : Node) (value : Payload) :
    embedObservation group message = some ((other, node), value) ↔
      group = other ∧ message = some (node, value) := by
  cases message with
  | none => simp [embedObservation]
  | some message => cases message; simp [embedObservation, and_assoc]

@[simp] theorem project_embed (group : Group) (message : Observation Node Payload) :
    projectObservation (embedObservation group message) = message := by
  cases message <;> rfl

def legalRound (rounds : Group → LegalRound Node Payload) : LegalRound (Group × Node) Payload where
  outgoing node := embedObservation node.1 ((rounds node.1).outgoing node.2)
  incoming node := embedObservation node.1 ((rounds node.1).incoming node.2)
  delivered := by
    classical
    rintro ⟨g, sender⟩ ⟨h, receiver⟩ value
    rw [embedObservation_iff, embedObservation_iff]
    by_cases heq : g = h
    · subst h
      simpa using (rounds g).delivered sender receiver value
    · simp [heq, Ne.symm heq]

def program (codes : Group → Program Node View State Payload Output R) :
    Program (Group × Node) View State Payload Output R where
  init node input := (codes node.1).init node.2 input
  send time node state := embedObservation node.1 ((codes node.1).send time node.2 state)
  step time node state incoming :=
    (codes node.1).step time node.2 state (projectObservation incoming)
  finish node state := (codes node.1).finish node.2 state

def execution (codes : Group → Program Node View State Payload Output R)
    (views : Group × Node → View)
    (runs : ∀ group, (codes group).Execution (fun node => views (group, node))) :
    (program codes).Execution views where
  state time node := (runs node.1).state time node.2
  traffic time := legalRound (fun group => (runs group).traffic time)
  initial node := (runs node.1).initial node.2
  outgoing time node := by
    change embedObservation node.1 (((runs node.1).traffic time).outgoing node.2) = _
    rw [(runs node.1).outgoing]
    rfl
  noSelfSend time node value := by
    intro h
    have hs := (embedObservation_iff node.1 node.1 _ node.2 value).mp h
    exact (runs node.1).noSelfSend time node.2 value hs.2
  transition time node := by
    change (runs node.1).state time.succ node.2 =
      (codes node.1).step time node.2 ((runs node.1).state time.castSucc node.2)
        (projectObservation (embedObservation node.1 (((runs node.1).traffic time).incoming node.2)))
    rw [project_embed]
    exact (runs node.1).transition time node.2

@[simp] theorem execution_output (codes : Group → Program Node View State Payload Output R)
    (views : Group × Node → View)
    (runs : ∀ group, (codes group).Execution (fun node => views (group, node)))
    (group : Group) (node : Node) :
    (execution codes views runs).output (group, node) = (runs group).output node := rfl

end RectangularMM.Parallel
