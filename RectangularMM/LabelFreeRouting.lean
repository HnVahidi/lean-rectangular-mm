module

public import RectangularMM.ScheduledProtocol
public import RectangularMM.PayloadEncoding

@[expose] public section

/-! # Static routing without transmitting packet identifiers
The source, destination and slot of every packet are public. A receiver recovers
the packet identifier from its own node name and the public round index. Only
the value is sent. Thus arbitrary finite packet counts and per-node loads do
not require larger words; the payload alphabet is exactly the value alphabet.
-/

namespace RectangularMM.LabelFreeRouting

open ScheduledProtocol Communication

variable {Packet Node Value : Type*} [Fintype Packet] [DecidableEq Packet] [DecidableEq Node]

/-- The public receive slot determines the unique packet label, without
communicating that label or reading any private global input. -/
noncomputable def program {rounds : ℕ}
    (source destination : Packet → Node) (slot : Packet → Fin rounds) :
    Network.Program Node (Lookup Packet Value) (State Packet Value)
      Value (Lookup Packet Value) rounds where
  init := (ScheduledProtocol.program source destination slot).init
  send time node state := encodeObservation Prod.snd
    ((ScheduledProtocol.program source destination slot).send time node state)
  step time node state incoming :=
    (state.1, match incoming with
      | none => state.2
      | some (_, value) =>
        match OnlineRouting.selectPacket (OnlineRouting.incomingPred source destination slot time node) with
        | none => state.2
        | some packet => Function.update state.2 packet (some value))
  finish := (ScheduledProtocol.program source destination slot).finish

/-- On actual scheduled messages, public label recovery produces precisely
what the labelled auxiliary execution would have stored. -/
theorem step_erased {rounds : ℕ}
    (source destination : Packet → Node) (slot : Packet → Fin rounds)
    (hlegal : StaticRouting.LegalOn Finset.univ source destination slot)
    (value : Packet → Value) (time : Fin rounds) (node : Node) (state : State Packet Value) :
    (program source destination slot).step time node state
      (encodeObservation Prod.snd (OnlineRouting.scheduleIncoming source destination slot value time node)) =
    (ScheduledProtocol.program source destination slot).step time node state
      (OnlineRouting.scheduleIncoming source destination slot value time node) := by
  cases incoming : OnlineRouting.scheduleIncoming source destination slot value time node with
  | none => simp [program, ScheduledProtocol.program, encodeObservation]
  | some message =>
    obtain ⟨sender, packet, word⟩ := message
    have hp := (OnlineRouting.scheduleIncoming_eq_some_iff source destination slot hlegal
      value time sender node packet word).mp incoming
    have hselected := (OnlineRouting.selectPacket_eq_some_iff
      (OnlineRouting.incomingPred source destination slot time node)
      (OnlineRouting.incomingPred_unique source destination slot hlegal time node) packet).mpr
      ⟨hp.1, hp.2.1, hp.2.2.2.1⟩
    simp [program, ScheduledProtocol.program, encodeObservation, hselected]

/-- The same concrete local states form a legal value-only execution. Exact
message erasure is checked against the new program's own transition equations. -/
noncomputable def execution {rounds : ℕ}
    (source destination : Packet → Node) (slot : Packet → Fin rounds)
    (hlegal : StaticRouting.LegalOn Finset.univ source destination slot)
    (value : Packet → Value) :
    (program source destination slot).Execution (sourceView source value) where
  state := (ScheduledProtocol.execution source destination slot hlegal value).state
  traffic time := ((ScheduledProtocol.execution source destination slot hlegal value).traffic time).mapPayload Prod.snd
  initial := (ScheduledProtocol.execution source destination slot hlegal value).initial
  outgoing time node := by
    change encodeObservation Prod.snd
        (((ScheduledProtocol.execution source destination slot hlegal value).traffic time).outgoing node) =
      encodeObservation Prod.snd ((ScheduledProtocol.program source destination slot).send time node
        ((ScheduledProtocol.execution source destination slot hlegal value).state time.castSucc node))
    rw [(ScheduledProtocol.execution source destination slot hlegal value).outgoing]
  noSelfSend time :=
    ((ScheduledProtocol.execution source destination slot hlegal value).traffic time).mapPayload_no_self_send
      Prod.snd ((ScheduledProtocol.execution source destination slot hlegal value).noSelfSend time)
  transition time node := by
    have h := (ScheduledProtocol.execution source destination slot hlegal value).transition time node
    change _ = (program source destination slot).step time node
      ((ScheduledProtocol.execution source destination slot hlegal value).state time.castSucc node)
      (encodeObservation Prod.snd (OnlineRouting.scheduleIncoming source destination slot value time node))
    rw [step_erased source destination slot hlegal value]
    exact h

/-- Every labelled occurrence reaches its destination although the identifier
was never part of a transmitted word. Local copies and silence are preserved. -/
theorem output_exact {rounds : ℕ}
    (source destination : Packet → Node) (slot : Packet → Fin rounds)
    (hlegal : StaticRouting.LegalOn Finset.univ source destination slot)
    (value : Packet → Value) (node : Node) (packet : Packet) :
    (execution source destination slot hlegal value).output node packet =
      if destination packet = node then some (value packet) else none := by
  exact ScheduledProtocol.output_exact source destination slot hlegal value node packet

theorem packet_available {rounds : ℕ}
    (source destination : Packet → Node) (slot : Packet → Fin rounds)
    (hlegal : StaticRouting.LegalOn Finset.univ source destination slot)
    (value : Packet → Value) (packet : Packet) :
    (execution source destination slot hlegal value).output (destination packet) packet = some (value packet) := by
  rw [output_exact]
  simp

/-- The unrestricted finite operational form of the paper's static
redistribution lemma: O(D) rounds with Value-sized messages, independently of
the number of packet labels and without a polynomial-load hypothesis. -/
theorem exists_routing_program
    (source destination : Packet → Node) (D : ℕ)
    (hout : ∀ node, (Finset.univ.filter (fun packet => source packet = node)).card ≤ D)
    (hin : ∀ node, (Finset.univ.filter (fun packet => destination packet = node)).card ≤ D) :
    ∃ code : Network.Program Node (Lookup Packet Value) (State Packet Value)
        Value (Lookup Packet Value) (2 * D),
      ∀ value : Packet → Value,
        ∃ run : code.Execution (sourceView source value),
          ∀ node packet, run.output node packet =
            if destination packet = node then some (value packet) else none := by
  obtain ⟨slot, hlegal⟩ := StaticRouting.exists_schedule source destination D hout hin
  refine ⟨program source destination slot, ?_⟩
  intro value
  exact ⟨execution source destination slot hlegal value,
    output_exact source destination slot hlegal value⟩

end RectangularMM.LabelFreeRouting
