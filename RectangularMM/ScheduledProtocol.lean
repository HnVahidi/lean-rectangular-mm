module
public import RectangularMM.Network
public import RectangularMM.OnlineRouting

@[expose] public section

/-!
# Executable fixed packet schedules

The program sees only the values of packets whose source is its own node.
Public packet identifiers, destinations, and scheduled times determine sends;
message values are read from the local source lookup. Incoming values are
written into a separate receive lookup, so receiving cannot overwrite an
outgoing value. Local copies are available at initialization.

The execution below is constructed and its transition equations are proved.
Its routing correctness is a conclusion, not an assumption. Schedule legality
is the finite combinatorial premise supplied by StaticRouting or OnlineRouting.
-/

namespace RectangularMM.ScheduledProtocol

variable {Packet Node Value : Type*} [Fintype Packet]

abbrev Lookup (Packet Value : Type*) := Packet → Option Value
abbrev State (Packet Value : Type*) := Lookup Packet Value × Lookup Packet Value

/-- A node initially sees exactly its own source packets. -/
def sourceView [DecidableEq Node] (source : Packet → Node) (value : Packet → Value)
    (node : Node) : Lookup Packet Value :=
  fun p => if source p = node then some (value p) else none

omit [Fintype Packet] in
theorem sourceView_locality [DecidableEq Node]
    (source : Packet → Node) (value value' : Packet → Value) (node : Node)
    (hlocal : ∀ p, source p = node → value p = value' p) :
    sourceView source value node = sourceView source value' node := by
  funext p
  by_cases h : source p = node
  · simp [sourceView, h, hlocal p h]
  · simp [sourceView, h]

/-- The actual local program. It never reads a global payload function. -/
noncomputable def program [DecidableEq Node] [DecidableEq Packet] {rounds : ℕ}
    (source destination : Packet → Node) (slot : Packet → Fin rounds) :
    Network.Program Node (Lookup Packet Value) (State Packet Value)
      (Packet × Value) (Lookup Packet Value) rounds where
  init node view := (view, fun p => if destination p = node then view p else none)
  send time node state :=
    (OnlineRouting.selectPacket
      (OnlineRouting.outgoingPred source destination slot time node)).bind
      (fun p => (state.1 p).map (fun v => (destination p, (p, v))))
  step _time _node state incoming :=
    (state.1, match incoming with
      | none => state.2
      | some (_, (p, v)) => Function.update state.2 p (some v))
  finish _node state := state.2

/-- Closed form for the receive lookup after a prefix of the schedule.
This is used to construct and verify the actual execution. -/
def receivedPrefix [DecidableEq Node] {rounds : ℕ}
    (source destination : Packet → Node) (slot : Packet → Fin rounds)
    (value : Packet → Value) (t : ℕ) (node : Node) : Lookup Packet Value :=
  fun p => if destination p = node ∧ (source p = node ∨ (slot p).val < t)
    then some (value p) else none

omit [Fintype Packet] in
theorem receivedPrefix_unchanged [DecidableEq Node] {rounds : ℕ}
    (source destination : Packet → Node) (slot : Packet → Fin rounds)
    (value : Packet → Value) (t : Fin rounds) (node : Node) (p : Packet)
    (hne : slot p ≠ t) :
    receivedPrefix source destination slot value (t.val + 1) node p =
      receivedPrefix source destination slot value t.val node p := by
  have hval : (slot p).val ≠ t.val := fun h => hne (Fin.ext h)
  have hlt : (slot p).val < t.val + 1 ↔ (slot p).val < t.val := by omega
  simp only [receivedPrefix, hlt]

theorem receivedPrefix_step [DecidableEq Node] [DecidableEq Packet] {rounds : ℕ}
    (source destination : Packet → Node) (slot : Packet → Fin rounds)
    (hlegal : StaticRouting.LegalOn Finset.univ source destination slot)
    (value : Packet → Value) (t : Fin rounds) (node : Node) :
    receivedPrefix source destination slot value (t.val + 1) node =
      match OnlineRouting.scheduleIncoming source destination slot value t node with
      | none => receivedPrefix source destination slot value t.val node
      | some (_, (p, v)) =>
        Function.update (receivedPrefix source destination slot value t.val node) p (some v) := by
  classical
  cases hi : OnlineRouting.scheduleIncoming source destination slot value t node with
  | none =>
      funext p
      by_cases hd : destination p = node
      · by_cases hs : source p = node
        · simp [receivedPrefix, hd, hs]
        · have hremote : source p ≠ destination p := by simpa only [hd] using hs
          have hne : slot p ≠ t := by
            intro ht
            have hsome :=
              (OnlineRouting.scheduleIncoming_eq_some_iff source destination slot hlegal
                value t (source p) node p (value p)).mpr
                ⟨ht, hd, rfl, hremote, rfl⟩
            rw [hi] at hsome
            cases hsome
          exact receivedPrefix_unchanged source destination slot value t node p hne
      · simp [receivedPrefix, hd]
  | some message =>
      rcases message with ⟨sender, q, v⟩
      have hq := (OnlineRouting.scheduleIncoming_eq_some_iff source destination slot hlegal
        value t sender node q v).mp hi
      funext p
      change receivedPrefix source destination slot value (t.val + 1) node p =
        Function.update (receivedPrefix source destination slot value t.val node) q (some v) p
      by_cases hpq : p = q
      · subst p
        simp [receivedPrefix, hq.1, hq.2.1, hq.2.2.2.2]
      · rw [Function.update_of_ne hpq]
        by_cases hd : destination p = node
        · have hne : slot p ≠ t := by
            intro ht
            exact hpq (hlegal p (Finset.mem_univ _) q (Finset.mem_univ _)
              (ht.trans hq.1.symm) (Or.inr (hd.trans hq.2.1.symm)))
          exact receivedPrefix_unchanged source destination slot value t node p hne
        · simp [receivedPrefix, hd]

/-- The sender reads the chosen packet's value from its local source lookup.
This establishes the outgoing equation for the global execution. -/
theorem send_sourceView [DecidableEq Node] [DecidableEq Packet] {rounds : ℕ}
    (source destination : Packet → Node) (slot : Packet → Fin rounds)
    (hlegal : StaticRouting.LegalOn Finset.univ source destination slot)
    (value : Packet → Value) (t : Fin rounds) (node : Node)
    (received : Lookup Packet Value) :
    (program source destination slot).send t node
        (sourceView source value node, received) =
      OnlineRouting.scheduleOutgoing source destination slot value t node := by
  classical
  cases hs : OnlineRouting.selectPacket
      (OnlineRouting.outgoingPred source destination slot t node) with
  | none => simp [program, OnlineRouting.scheduleOutgoing, hs]
  | some p =>
      have hp := (OnlineRouting.selectPacket_eq_some_iff
        (OnlineRouting.outgoingPred source destination slot t node)
        (OnlineRouting.outgoingPred_unique source destination slot hlegal t node) p).mp hs
      simp [program, OnlineRouting.scheduleOutgoing, hs, sourceView, hp.2.1]

/-- Construct an actual legal global execution for the supplied packet values. -/
noncomputable def execution [DecidableEq Node] [DecidableEq Packet] {rounds : ℕ}
    (source destination : Packet → Node) (slot : Packet → Fin rounds)
    (hlegal : StaticRouting.LegalOn Finset.univ source destination slot)
    (value : Packet → Value) :
    (program source destination slot).Execution (sourceView source value) where
  state t node := (sourceView source value node,
    receivedPrefix source destination slot value t.val node)
  traffic := OnlineRouting.roundsFromSchedule source destination slot hlegal value
  initial node := by
    apply Prod.ext
    · rfl
    · funext p
      by_cases hd : destination p = node <;>
        simp [program, receivedPrefix, sourceView, hd]
  outgoing t node := (send_sourceView source destination slot hlegal value t node _).symm
  noSelfSend t node message := by
    rcases message with ⟨p, v⟩
    intro h
    have hs := (OnlineRouting.scheduleOutgoing_eq_some_iff source destination slot hlegal
      value t node node p v).mp h
    exact hs.2.2.2.1 (hs.2.1.trans hs.2.2.1.symm)
  transition t node := by
    apply Prod.ext
    · rfl
    · exact receivedPrefix_step source destination slot hlegal value t node

/-- Final state contains precisely the original packet values at their
designated destinations. Both remote packets and local copies are included. -/
theorem output_exact [DecidableEq Node] [DecidableEq Packet] {rounds : ℕ}
    (source destination : Packet → Node) (slot : Packet → Fin rounds)
    (hlegal : StaticRouting.LegalOn Finset.univ source destination slot)
    (value : Packet → Value) (node : Node) (p : Packet) :
    (execution source destination slot hlegal value).output node p =
      if destination p = node then some (value p) else none := by
  change receivedPrefix source destination slot value rounds node p = _
  simp only [receivedPrefix, (slot p).isLt, or_true, and_true]

/-- Every labelled packet is available at its destination at the end of the
constructed execution, with its value unchanged. -/
theorem packet_available [DecidableEq Node] [DecidableEq Packet] {rounds : ℕ}
    (source destination : Packet → Node) (slot : Packet → Fin rounds)
    (hlegal : StaticRouting.LegalOn Finset.univ source destination slot)
    (value : Packet → Value) (p : Packet) :
    (execution source destination slot hlegal value).output (destination p) p =
      some (value p) := by
  rw [output_exact]
  simp

/-- Finite operational redistribution theorem. Source and destination load
bounds yield one fixed local program, correct for every assignment of packet
values, with at most `2*D` rounds. The program is selected before the values. -/
theorem exists_routing_program [DecidableEq Node] [DecidableEq Packet]
    (source destination : Packet → Node) (D : ℕ)
    (hout : ∀ node, (Finset.univ.filter (fun p => source p = node)).card ≤ D)
    (hin : ∀ node, (Finset.univ.filter (fun p => destination p = node)).card ≤ D) :
    ∃ code : Network.Program Node (Lookup Packet Value) (State Packet Value)
        (Packet × Value) (Lookup Packet Value) (2 * D),
      ∀ value : Packet → Value,
        ∃ run : code.Execution (sourceView source value),
          ∀ node p, run.output node p =
            if destination p = node then some (value p) else none := by
  obtain ⟨slot, hlegal⟩ := StaticRouting.exists_schedule source destination D hout hin
  refine ⟨program source destination slot, ?_⟩
  intro value
  exact ⟨execution source destination slot hlegal value,
    output_exact source destination slot hlegal value⟩

end RectangularMM.ScheduledProtocol
