module

public import RectangularMM.Network

@[expose] public section

/-! # Faithful payload encodings
Different protocol phases can use a common tagged word alphabet. Encoding never
changes the sender, receiver, silence, state trajectory or round count.
-/

namespace RectangularMM.Communication

variable {Node Payload Word : Type*}

def encodeObservation (encode : Payload → Word) :
    Observation Node Payload → Observation Node Word :=
  Option.map (fun message => (message.1, encode message.2))

def decodeObservation (decode : Word → Option Payload) :
    Observation Node Word → Observation Node Payload :=
  fun incoming => incoming.bind fun message =>
    (decode message.2).map fun payload => (message.1, payload)

theorem encodeObservation_eq_some (encode : Payload → Word)
    (message : Observation Node Payload) (node : Node) (word : Word) :
    encodeObservation encode message = some (node, word) ↔
      ∃ payload, message = some (node, payload) ∧ encode payload = word := by
  cases message with
  | none => simp [encodeObservation]
  | some message =>
    rcases message with ⟨sender, payload⟩
    constructor
    · intro h
      have hp : sender = node ∧ encode payload = word :=
        Prod.mk.inj (Option.some.inj h)
      exact ⟨payload, by rw [hp.1], hp.2⟩
    · rintro ⟨value, hmessage, hword⟩
      rw [hmessage]
      simp [encodeObservation, hword]

@[simp] theorem decode_encode_observation (encode : Payload → Word)
    (decode : Word → Option Payload) (h : ∀ value, decode (encode value) = some value)
    (message : Observation Node Payload) :
    decodeObservation decode (encodeObservation encode message) = message := by
  cases message with
  | none => rfl
  | some message => simp [decodeObservation, encodeObservation, h]

end RectangularMM.Communication

namespace RectangularMM.CanonicalDND.LegalRound

open RectangularMM.Communication

variable {Node Payload Word : Type*}

/-- Encoding payloads preserves exact delivery and both port capacities. -/
def mapPayload (round : LegalRound Node Payload) (encode : Payload → Word) :
    LegalRound Node Word where
  outgoing node := encodeObservation encode (round.outgoing node)
  incoming node := encodeObservation encode (round.incoming node)
  delivered sender receiver word := by
    simp only [encodeObservation_eq_some]
    constructor
    · rintro ⟨payload, hmessage, hword⟩
      exact ⟨payload, (round.delivered sender receiver payload).mp hmessage, hword⟩
    · rintro ⟨payload, hmessage, hword⟩
      exact ⟨payload, (round.delivered sender receiver payload).mpr hmessage, hword⟩

theorem mapPayload_no_self_send (round : LegalRound Node Payload)
    (encode : Payload → Word) (h : ∀ node payload, round.outgoing node ≠ some (node, payload)) :
    ∀ node word, (round.mapPayload encode).outgoing node ≠ some (node, word) := by
  intro node word hmessage
  obtain ⟨payload, hp, _⟩ := (encodeObservation_eq_some encode _ node word).mp hmessage
  exact h node payload hp

end RectangularMM.CanonicalDND.LegalRound

namespace RectangularMM.Network.Program

open RectangularMM.Communication

variable {Node View State Payload Word Output : Type*} {rounds : ℕ}

/-- The encoded program uses only its own state and the decoded incoming word.
Words outside the encoding's image are treated as silence. -/
def mapPayload (program : Program Node View State Payload Output rounds)
    (encode : Payload → Word) (decode : Word → Option Payload) :
    Program Node View State Word Output rounds where
  init := program.init
  send time node state := encodeObservation encode (program.send time node state)
  step time node state incoming := program.step time node state (decodeObservation decode incoming)
  finish := program.finish

namespace Execution

variable {program : Program Node View State Payload Output rounds} {views : Node → View}

/-- A left-invertible payload encoding preserves every actual execution. -/
def mapPayload (execution : program.Execution views)
    (encode : Payload → Word) (decode : Word → Option Payload)
    (h : ∀ value, decode (encode value) = some value) :
    (program.mapPayload encode decode).Execution views where
  state := execution.state
  traffic time := (execution.traffic time).mapPayload encode
  initial := execution.initial
  outgoing time node := by
    change encodeObservation encode ((execution.traffic time).outgoing node) =
      encodeObservation encode (program.send time node (execution.state time.castSucc node))
    rw [execution.outgoing]
  noSelfSend time := (execution.traffic time).mapPayload_no_self_send encode (execution.noSelfSend time)
  transition time node := by
    change execution.state time.succ node =
      program.step time node (execution.state time.castSucc node)
        (decodeObservation decode (encodeObservation encode ((execution.traffic time).incoming node)))
    rw [decode_encode_observation encode decode h]
    exact execution.transition time node

@[simp] theorem mapPayload_output (execution : program.Execution views)
    (encode : Payload → Word) (decode : Word → Option Payload)
    (h : ∀ value, decode (encode value) = some value) (node : Node) :
    (execution.mapPayload encode decode h).output node = execution.output node := rfl

end Execution
end RectangularMM.Network.Program
