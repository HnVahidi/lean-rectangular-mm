module

public import RectangularMM.OnlineRouting
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-!
# Finite simulation of one-send/one-receive virtual traffic

A fixed injective placement `V → P × Fin s` gives each virtual processor a
physical host and a distinct local slot at that host. Actual outgoing and
incoming packet loads are at most `s`. The explicit schedule uses the pair of
sender and receiver local slots, hence `s*s` physical rounds per virtual round.
It neither assumes a legal schedule nor colors a private traffic graph for free.

Network payloads contain the virtual sender, virtual receiver, and original
payload. Packets whose endpoints share a physical host are copied locally.
Exact event characterizations establish delivery, uniqueness, and silence;
the outgoing characterization uses only the virtual sends at that physical host.

The resulting finite legal trace is not a theorem about composing adaptive
program states. Those states must stay frozen until the complete batch is
delivered. The load bounds supply an interface for a later online router; they
alone do not give a uniformly O(s) distributed routing algorithm. This explicit
construction has quadratic overhead, which is constant for bounded `s`.
-/

namespace RectangularMM.Simulation

open RectangularMM.CanonicalDND

/-- One actual message, retaining both virtual endpoint names and its value. -/
@[ext] structure Packet {V Payload : Type*} (round : LegalRound V Payload) where
  sender : V
  receiver : V
  value : Payload
  sent : round.outgoing sender = some (receiver, value)

theorem packet_sender_injective {V Payload : Type*} (round : LegalRound V Payload) :
    Function.Injective (fun p : Packet round => p.sender) := by
  intro p q h
  have hp : round.outgoing q.sender = some (p.receiver, p.value) := by
    simpa only [h] using p.sent
  have heq := round.outgoing_unique hp q.sent
  exact Packet.ext h heq.1 heq.2

theorem packet_receiver_injective {V Payload : Type*} (round : LegalRound V Payload) :
    Function.Injective (fun p : Packet round => p.receiver) := by
  intro p q h
  have hp : round.outgoing p.sender = some (q.receiver, p.value) := by
    simpa only [h] using p.sent
  exact packet_sender_injective round (round.incoming_unique hp q.sent).1

/-- Finiteness comes from actual one-message-per-sender traffic, not a finite
payload alphabet. -/
noncomputable instance packetFintype {V Payload : Type*} [Fintype V]
    (round : LegalRound V Payload) : Fintype (Packet round) :=
  Fintype.ofInjective (fun p => p.sender) (packet_sender_injective round)

section Placement

variable {V P Payload : Type*} {s : ℕ}

def source (placement : V → P × Fin s) {round : LegalRound V Payload}
    (p : Packet round) : P := (placement p.sender).1

def destination (placement : V → P × Fin s) {round : LegalRound V Payload}
    (p : Packet round) : P := (placement p.receiver).1

/-- The public pair of local endpoint slots, encoded as a linear time index. -/
def slot (placement : V → P × Fin s) (sender receiver : V) : Fin (s * s) :=
  finProdFinEquiv ((placement sender).2, (placement receiver).2)

def packetTime (placement : V → P × Fin s) {round : LegalRound V Payload}
    (p : Packet round) : Fin (s * s) := slot placement p.sender p.receiver

def tag {round : LegalRound V Payload} (p : Packet round) : V × V × Payload :=
  (p.sender, p.receiver, p.value)

/-- Any injectively indexed occurrences at one host fit in its local slots. -/
theorem fiber_card_le_slots {I : Type*} [Fintype I] [DecidableEq P]
    (placement : V → P × Fin s) (hplacement : Function.Injective placement)
    (point : I → V) (hpoint : Function.Injective point) (host : P) :
    (Finset.univ.filter (fun i => (placement (point i)).1 = host)).card ≤ s := by
  classical
  let selected := Finset.univ.filter (fun i => (placement (point i)).1 = host)
  let localSlot : ↥selected → Fin s := fun i => (placement (point i.val)).2
  have hinj : Function.Injective localSlot := by
    intro i j h
    apply Subtype.ext
    apply hpoint
    apply hplacement
    apply Prod.ext
    · exact (Finset.mem_filter.mp i.property).2.trans
        (Finset.mem_filter.mp j.property).2.symm
    · exact h
  have hcard := Fintype.card_le_of_injective localSlot hinj
  simpa only [Fintype.card_coe, Fintype.card_fin] using hcard

variable [Fintype V]

/-- Grouping a legal virtual round does not create more than s sends per host. -/
theorem outgoing_load_le_slots [DecidableEq P] (round : LegalRound V Payload)
    (placement : V → P × Fin s) (hplacement : Function.Injective placement) (host : P) :
    (Finset.univ.filter (fun p : Packet round => source placement p = host)).card ≤ s := by
  exact fiber_card_le_slots placement hplacement _ (packet_sender_injective round) host

/-- The incoming bound follows from actual virtual delivery and receiver
uniqueness, not from an assumed physical scheduling primitive. -/
theorem incoming_load_le_slots [DecidableEq P] (round : LegalRound V Payload)
    (placement : V → P × Fin s) (hplacement : Function.Injective placement) (host : P) :
    (Finset.univ.filter (fun p : Packet round => destination placement p = host)).card ≤ s := by
  exact fiber_card_le_slots placement hplacement _ (packet_receiver_injective round) host

/-- Sharing a physical port and a pair-slot forces the original packet to be
the same. This proves the schedule from the virtual traffic itself. -/
theorem slot_legal (round : LegalRound V Payload)
    (placement : V → P × Fin s) (hplacement : Function.Injective placement) :
    StaticRouting.LegalOn Finset.univ (source placement) (destination placement)
      (packetTime placement : Packet round → Fin (s * s)) := by
  classical
  intro p _ q _ ht hc
  let e : Fin s × Fin s ≃ Fin (s * s) := finProdFinEquiv
  have hpair : ((placement p.sender).2, (placement p.receiver).2) =
      ((placement q.sender).2, (placement q.receiver).2) := e.injective ht
  rcases hc with hs | hd
  · apply packet_sender_injective round
    apply hplacement
    exact Prod.ext hs (congrArg (fun x : Fin s × Fin s => x.1) hpair)
  · apply packet_receiver_injective round
    apply hplacement
    exact Prod.ext hd (congrArg (fun x : Fin s × Fin s => x.2) hpair)

noncomputable def physicalOutgoing (round : LegalRound V Payload)
    (placement : V → P × Fin s) (t : Fin (s * s)) (host : P) :
    Option (P × (V × V × Payload)) := by
  classical
  exact (OnlineRouting.selectPacket
    (OnlineRouting.outgoingPred (source placement) (destination placement)
      (packetTime placement : Packet round → Fin (s * s)) t host)).map
    (fun p => (destination placement p, tag p))

noncomputable def physicalIncoming (round : LegalRound V Payload)
    (placement : V → P × Fin s) (t : Fin (s * s)) (host : P) :
    Option (P × (V × V × Payload)) := by
  classical
  exact (OnlineRouting.selectPacket
    (OnlineRouting.incomingPred (source placement) (destination placement)
      (packetTime placement : Packet round → Fin (s * s)) t host)).map
    (fun p => (source placement p, tag p))

/-- An actual physical round with one optional send and receive and exact
delivery. Within-host packets are excluded from both network maps. -/
noncomputable def physicalRound (round : LegalRound V Payload)
    (placement : V → P × Fin s) (hplacement : Function.Injective placement)
    (t : Fin (s * s)) : LegalRound P (V × V × Payload) where
  outgoing := physicalOutgoing round placement t
  incoming := physicalIncoming round placement t
  delivered sender receiver message := by
    classical
    unfold physicalOutgoing physicalIncoming
    rw [OnlineRouting.selectPacket_map_eq_some_iff _
      (OnlineRouting.outgoingPred_unique _ _ _ (slot_legal round placement hplacement) t sender)]
    rw [OnlineRouting.selectPacket_map_eq_some_iff _
      (OnlineRouting.incomingPred_unique _ _ _ (slot_legal round placement hplacement) t receiver)]
    constructor
    · rintro ⟨p, hp, heq⟩
      have he : destination placement p = receiver := congrArg Prod.fst heq
      have hv : tag p = message := congrArg Prod.snd heq
      exact ⟨p, ⟨hp.1, he, hp.2.2⟩, Prod.ext hp.2.1 hv⟩
    · rintro ⟨p, hp, heq⟩
      have he : source placement p = sender := congrArg Prod.fst heq
      have hv : tag p = message := congrArg Prod.snd heq
      exact ⟨p, ⟨hp.1, he, hp.2.2⟩, Prod.ext hp.2.1 hv⟩

/-- Physical sends are characterized by a single hosted virtual processor's
outgoing message and the fixed placement. No other host's state is consulted. -/
theorem physical_outgoing_iff (round : LegalRound V Payload)
    (placement : V → P × Fin s) (hplacement : Function.Injective placement)
    (t : Fin (s * s)) (physicalSender physicalReceiver : P)
    (sender receiver : V) (value : Payload) :
    (physicalRound round placement hplacement t).outgoing physicalSender =
        some (physicalReceiver, (sender, receiver, value)) ↔
      round.outgoing sender = some (receiver, value) ∧
        (placement sender).1 = physicalSender ∧
        (placement receiver).1 = physicalReceiver ∧
        (placement sender).1 ≠ (placement receiver).1 ∧
        slot placement sender receiver = t := by
  classical
  change physicalOutgoing round placement t physicalSender = _ ↔ _
  unfold physicalOutgoing
  rw [OnlineRouting.selectPacket_map_eq_some_iff _
    (OnlineRouting.outgoingPred_unique _ _ _ (slot_legal round placement hplacement) t physicalSender)]
  constructor
  · rintro ⟨p, hp, heq⟩
    have hs : p.sender = sender := congrArg (fun x : P × (V × V × Payload) => x.2.1) heq
    have hd : p.receiver = receiver := congrArg (fun x : P × (V × V × Payload) => x.2.2.1) heq
    have hv : p.value = value := congrArg (fun x : P × (V × V × Payload) => x.2.2.2) heq
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa only [hs, hd, hv] using p.sent
    · simpa only [source, hs] using hp.2.1
    · simpa only [destination, hd] using congrArg Prod.fst heq
    · simpa only [source, destination, hs, hd] using hp.2.2
    · simpa only [packetTime, hs, hd] using hp.1
  · rintro ⟨hsent, hs, hd, hremote, ht⟩
    exact ⟨⟨sender, receiver, value, hsent⟩, ⟨ht, hs, hremote⟩, Prod.ext hd rfl⟩

theorem physical_incoming_iff (round : LegalRound V Payload)
    (placement : V → P × Fin s) (hplacement : Function.Injective placement)
    (t : Fin (s * s)) (physicalSender physicalReceiver : P)
    (sender receiver : V) (value : Payload) :
    (physicalRound round placement hplacement t).incoming physicalReceiver =
        some (physicalSender, (sender, receiver, value)) ↔
      round.outgoing sender = some (receiver, value) ∧
        (placement sender).1 = physicalSender ∧
        (placement receiver).1 = physicalReceiver ∧
        (placement sender).1 ≠ (placement receiver).1 ∧
        slot placement sender receiver = t := by
  rw [← (physicalRound round placement hplacement t).delivered]
  exact physical_outgoing_iff round placement hplacement t _ _ _ _ _

/-- Changing all other hosts' virtual sends cannot change this host's
physical outgoing action. The selector definition therefore requires no
omniscient access to remote private states. -/
theorem physical_outgoing_locality (left right : LegalRound V Payload)
    (placement : V → P × Fin s) (hplacement : Function.Injective placement)
    (t : Fin (s * s)) (host : P)
    (hlocal : ∀ sender, (placement sender).1 = host →
      left.outgoing sender = right.outgoing sender) :
    (physicalRound left placement hplacement t).outgoing host =
      (physicalRound right placement hplacement t).outgoing host := by
  cases hleft : (physicalRound left placement hplacement t).outgoing host with
  | none =>
    cases hright : (physicalRound right placement hplacement t).outgoing host with
    | none => rfl
    | some message =>
      rcases message with ⟨target, sender, receiver, value⟩
      have h := (physical_outgoing_iff right placement hplacement t host target sender receiver value).mp hright
      have hs : left.outgoing sender = some (receiver, value) :=
        (hlocal sender h.2.1).trans h.1
      have hout := (physical_outgoing_iff left placement hplacement t host target sender receiver value).mpr
        ⟨hs, h.2⟩
      rw [hleft] at hout
      cases hout
  | some message =>
    rcases message with ⟨target, sender, receiver, value⟩
    have h := (physical_outgoing_iff left placement hplacement t host target sender receiver value).mp hleft
    have hs : right.outgoing sender = some (receiver, value) :=
      (hlocal sender h.2.1).symm.trans h.1
    exact ((physical_outgoing_iff right placement hplacement t host target sender receiver value).mpr
      ⟨hs, h.2⟩).symm

theorem physical_no_self_send (round : LegalRound V Payload)
    (placement : V → P × Fin s) (hplacement : Function.Injective placement)
    (t : Fin (s * s)) :
    ∀ host message, (physicalRound round placement hplacement t).outgoing host ≠
      some (host, message) := by
  rintro host ⟨sender, receiver, value⟩ h
  have hs := (physical_outgoing_iff round placement hplacement t host host sender receiver value).mp h
  exact hs.2.2.2.1 (hs.2.1.trans hs.2.2.1.symm)

/-- Explicit cardinal send capacity for the actual nonlocal packets. -/
theorem physical_send_capacity [DecidableEq P] (round : LegalRound V Payload)
    (placement : V → P × Fin s) (hplacement : Function.Injective placement)
    (t : Fin (s * s)) (host : P) :
    (Finset.univ.filter (fun p : Packet round => packetTime placement p = t ∧
      source placement p = host ∧ source placement p ≠ destination placement p)).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro p hp q hq
  exact OnlineRouting.outgoingPred_unique _ _ _ (slot_legal round placement hplacement) t host
    p q (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2

/-- Explicit cardinal receive capacity for the actual nonlocal packets. -/
theorem physical_receive_capacity [DecidableEq P] (round : LegalRound V Payload)
    (placement : V → P × Fin s) (hplacement : Function.Injective placement)
    (t : Fin (s * s)) (host : P) :
    (Finset.univ.filter (fun p : Packet round => packetTime placement p = t ∧
      destination placement p = host ∧ source placement p ≠ destination placement p)).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro p hp q hq
  exact OnlineRouting.incomingPred_unique _ _ _ (slot_legal round placement hplacement) t host
    p q (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2

/-- A colocated virtual message is copied from its sender's actual outgoing
record in the same pair-slot; it consumes no physical network port. -/
noncomputable def localCopy (round : LegalRound V Payload)
    (placement : V → P × Fin s) (t : Fin (s * s)) (sender receiver : V) :
    Option Payload := by
  classical
  exact if (placement sender).1 = (placement receiver).1 ∧
      slot placement sender receiver = t then
    (round.outgoing sender).bind (fun message =>
      if message.1 = receiver then some message.2 else none)
    else none

omit [Fintype V] in
theorem localCopy_iff (round : LegalRound V Payload)
    (placement : V → P × Fin s) (t : Fin (s * s))
    (sender receiver : V) (value : Payload) :
    localCopy round placement t sender receiver = some value ↔
      round.outgoing sender = some (receiver, value) ∧
        (placement sender).1 = (placement receiver).1 ∧
        slot placement sender receiver = t := by
  classical
  by_cases hsame : (placement sender).1 = (placement receiver).1
  · by_cases ht : slot placement sender receiver = t
    · cases hsend : round.outgoing sender with
      | none => simp [localCopy, hsame, ht, hsend]
      | some message =>
        rcases message with ⟨target, payload⟩
        by_cases hd : target = receiver
        · simp [localCopy, hsame, ht, hsend, hd]
        · simp [localCopy, hsame, ht, hsend, hd]
    · simp [localCopy, hsame, ht]
  · simp [localCopy, hsame]

/-- Receipt consists of exact network delivery or an actual local copy. -/
def deliveryEvent (round : LegalRound V Payload)
    (placement : V → P × Fin s) (hplacement : Function.Injective placement)
    (t : Fin (s * s)) (sender receiver : V) (value : Payload) : Prop :=
  (physicalRound round placement hplacement t).incoming (placement receiver).1 =
      some ((placement sender).1, (sender, receiver, value)) ∨
    localCopy round placement t sender receiver = some value

/-- No packet is invented, sent to the wrong virtual node, or given a wrong
payload. This covers both remote messages and within-host copies. -/
theorem deliveryEvent_iff (round : LegalRound V Payload)
    (placement : V → P × Fin s) (hplacement : Function.Injective placement)
    (t : Fin (s * s)) (sender receiver : V) (value : Payload) :
    deliveryEvent round placement hplacement t sender receiver value ↔
      round.outgoing sender = some (receiver, value) ∧
        slot placement sender receiver = t := by
  constructor
  · rintro (hremote | hlocal)
    · have h := (physical_incoming_iff round placement hplacement t _ _ sender receiver value).mp hremote
      exact ⟨h.1, h.2.2.2.2⟩
    · have h := (localCopy_iff round placement t sender receiver value).mp hlocal
      exact ⟨h.1, h.2.2⟩
  · rintro ⟨hsent, ht⟩
    by_cases hsame : (placement sender).1 = (placement receiver).1
    · exact Or.inr ((localCopy_iff round placement t sender receiver value).mpr ⟨hsent, hsame, ht⟩)
    · exact Or.inl ((physical_incoming_iff round placement hplacement t _ _ sender receiver value).mpr
        ⟨hsent, rfl, rfl, hsame, ht⟩)

/-- Every actual virtual message is delivered exactly once in its s-squared
batch, including messages between virtual nodes on the same physical host. -/
theorem delivered_once (round : LegalRound V Payload)
    (placement : V → P × Fin s) (hplacement : Function.Injective placement)
    (sender receiver : V) (value : Payload)
    (hsent : round.outgoing sender = some (receiver, value)) :
    ∃! t : Fin (s * s), deliveryEvent round placement hplacement t sender receiver value := by
  refine ⟨slot placement sender receiver, ?_, ?_⟩
  · exact (deliveryEvent_iff round placement hplacement _ sender receiver value).mpr ⟨hsent, rfl⟩
  · intro t ht
    exact ((deliveryEvent_iff round placement hplacement t sender receiver value).mp ht).2.symm

/-- Silence at a virtual receiver is exactly the absence of any network or
local-copy receipt throughout its complete physical batch. -/
theorem silence_iff (round : LegalRound V Payload)
    (placement : V → P × Fin s) (hplacement : Function.Injective placement)
    (receiver : V) :
    round.incoming receiver = none ↔
      ∀ t sender value, ¬ deliveryEvent round placement hplacement t sender receiver value := by
  constructor
  · intro hnone t sender value hevent
    have hs := ((deliveryEvent_iff round placement hplacement t sender receiver value).mp hevent).1
    have hi := (round.delivered sender receiver value).mp hs
    rw [hnone] at hi
    cases hi
  · intro hnone
    cases hincoming : round.incoming receiver with
    | none => rfl
    | some message =>
      rcases message with ⟨sender, value⟩
      have hs := (round.delivered sender receiver value).mpr hincoming
      exact False.elim (hnone (slot placement sender receiver) sender value
        ((deliveryEvent_iff round placement hplacement _ sender receiver value).mpr ⟨hs, rfl⟩))

/-- The actual expanded finite legal traffic trace. Each virtual round gets
one consecutive batch of s*s physical slots; the tagged payload type is fixed
across the whole trace. -/
noncomputable def expandedTrace {T : ℕ} (trace : Fin T → LegalRound V Payload)
    (placement : V → P × Fin s) (hplacement : Function.Injective placement)
    (time : Fin (T * (s * s))) : LegalRound P (V × V × Payload) :=
  let pair : Fin T × Fin (s * s) := finProdFinEquiv.symm time
  physicalRound (trace pair.1) placement hplacement pair.2

theorem expandedTrace_apply {T : ℕ} (trace : Fin T → LegalRound V Payload)
    (placement : V → P × Fin s) (hplacement : Function.Injective placement)
    (time : Fin T) (localTime : Fin (s * s)) :
    expandedTrace trace placement hplacement (finProdFinEquiv (time, localTime)) =
      physicalRound (trace time) placement hplacement localTime := by
  simp only [expandedTrace, Equiv.symm_apply_apply]

theorem expandedTrace_no_self_send {T : ℕ} (trace : Fin T → LegalRound V Payload)
    (placement : V → P × Fin s) (hplacement : Function.Injective placement)
    (time : Fin (T * (s * s))) :
    ∀ host message, (expandedTrace trace placement hplacement time).outgoing host ≠
      some (host, message) := by
  exact physical_no_self_send _ placement hplacement _

/-- Receipt in the expanded trace, including the local copy at that slot. -/
def expandedDeliveryEvent {T : ℕ} (trace : Fin T → LegalRound V Payload)
    (placement : V → P × Fin s) (hplacement : Function.Injective placement)
    (time : Fin (T * (s * s))) (sender receiver : V) (value : Payload) : Prop :=
  (expandedTrace trace placement hplacement time).incoming (placement receiver).1 =
      some ((placement sender).1, (sender, receiver, value)) ∨
    let pair : Fin T × Fin (s * s) := finProdFinEquiv.symm time
    localCopy (trace pair.1) placement pair.2 sender receiver = some value

theorem expandedDeliveryEvent_iff {T : ℕ} (trace : Fin T → LegalRound V Payload)
    (placement : V → P × Fin s) (hplacement : Function.Injective placement)
    (time : Fin (T * (s * s))) (sender receiver : V) (value : Payload) :
    expandedDeliveryEvent trace placement hplacement time sender receiver value ↔
      (trace (finProdFinEquiv.symm time : Fin T × Fin (s * s)).1).outgoing sender =
        some (receiver, value) ∧
      slot placement sender receiver = (finProdFinEquiv.symm time : Fin T × Fin (s * s)).2 := by
  exact deliveryEvent_iff _ placement hplacement _ sender receiver value

/-- An original message is delivered exactly once in its own virtual round's
batch in the actual expanded trace. Restricting the batch is essential: a
different virtual round is allowed to send the same tagged value again. -/
theorem expanded_delivered_once {T : ℕ} (trace : Fin T → LegalRound V Payload)
    (placement : V → P × Fin s) (hplacement : Function.Injective placement)
    (time : Fin T) (sender receiver : V) (value : Payload)
    (hsent : (trace time).outgoing sender = some (receiver, value)) :
    ∃! actual : Fin (T * (s * s)),
      (finProdFinEquiv.symm actual : Fin T × Fin (s * s)).1 = time ∧
      expandedDeliveryEvent trace placement hplacement actual sender receiver value := by
  refine ⟨finProdFinEquiv (time, slot placement sender receiver), ?_, ?_⟩
  · refine ⟨by simp only [Equiv.symm_apply_apply], ?_⟩
    rw [expandedDeliveryEvent_iff]
    simp only [Equiv.symm_apply_apply]
    exact ⟨hsent, True.intro⟩
  · intro actual h
    apply (finProdFinEquiv : Fin T × Fin (s * s) ≃ Fin (T * (s * s))).symm.injective
    simp only [Equiv.symm_apply_apply]
    exact Prod.ext h.1
      ((expandedDeliveryEvent_iff trace placement hplacement actual sender receiver value).mp h.2).2.symm

end Placement

end RectangularMM.Simulation
