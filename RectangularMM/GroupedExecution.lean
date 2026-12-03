module

public import RectangularMM.Simulation
public import RectangularMM.Sequential

@[expose] public section

/-!
# Local programs implementing bounded-multiplicity simulation

Each physical processor receives only the optional views of its hosted virtual
processors. A batch freezes those processors' states, sends according to the
public pair of endpoint slots, and accumulates exact incoming observations.
The virtual transition is performed locally at the batch's finish. Sequential
composition initializes the next batch from that output at the same host.

The program definitions do not take a virtual execution or a correctness oracle.
A supplied actual virtual execution is used only to prove that these local
programs have a legal physical execution with identical virtual outputs.
-/

namespace RectangularMM.GroupedExecution

open RectangularMM.CanonicalDND RectangularMM.Communication RectangularMM.Network

variable {V P View State Payload Output : Type*} {s T : ℕ}

abbrev Tag (V Payload : Type*) := V × V × Payload
abbrev Owned (V X : Type*) := V → Option X

/-- Only values located at this host are supplied to it. -/
noncomputable def ownedValues (placement : V → P × Fin s) (values : V → View)
    (host : P) : Owned V View := by
  classical
  exact fun v => if (placement v).1 = host then some (values v) else none

theorem option_eq_of_some_iff {X : Type*} (left right : Option X)
    (h : ∀ x, left = some x ↔ right = some x) : left = right := by
  cases left with
  | none =>
    cases right with
    | none => rfl
    | some value => have bad := (h value).mpr rfl; cases bad
  | some value => exact ((h value).mp rfl).symm

def senderSlot (t : Fin (s * s)) : Fin s :=
  (finProdFinEquiv.symm t : Fin s × Fin s).1

theorem slot_sender (placement : V → P × Fin s) (sender receiver : V)
    (t : Fin (s * s)) (h : Simulation.slot placement sender receiver = t) :
    (placement sender).2 = senderSlot t := by
  have hp := congrArg (fun u => (finProdFinEquiv.symm u : Fin s × Fin s).1) h
  simpa only [Simulation.slot, Equiv.symm_apply_apply, senderSlot] using hp

variable [Fintype V]

/-- Select a virtual processor by its public host and local slot only. -/
noncomputable def hostedSender (placement : V → P × Fin s) (host : P)
    (t : Fin (s * s)) : Option V :=
  OnlineRouting.selectPacket (fun v => (placement v).1 = host ∧ (placement v).2 = senderSlot t)

theorem hostedSender_iff (placement : V → P × Fin s)
    (hplacement : Function.Injective placement) (host : P) (t : Fin (s * s)) (v : V) :
    hostedSender placement host t = some v ↔
      (placement v).1 = host ∧ (placement v).2 = senderSlot t := by
  apply OnlineRouting.selectPacket_eq_some_iff
  intro u w hu hw
  exact hplacement (Prod.ext (hu.1.trans hw.1.symm) (hu.2.trans hw.2.symm))

/-- The selected source consults only its own pending virtual send. -/
noncomputable def scheduledTag (placement : V → P × Fin s)
    (sends : V → Option (V × Payload)) (host : P) (t : Fin (s * s)) :
    Option (Tag V Payload) := by
  classical
  exact (hostedSender placement host t).bind fun sender =>
    (sends sender).bind fun message =>
      if Simulation.slot placement sender message.1 = t
      then some (sender, message.1, message.2) else none

theorem scheduledTag_iff (placement : V → P × Fin s)
    (hplacement : Function.Injective placement) (sends : V → Option (V × Payload))
    (host : P) (t : Fin (s * s)) (sender receiver : V) (value : Payload) :
    scheduledTag placement sends host t = some (sender, receiver, value) ↔
      sends sender = some (receiver, value) ∧ (placement sender).1 = host ∧
        Simulation.slot placement sender receiver = t := by
  classical
  unfold scheduledTag
  constructor
  · intro h
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨v, payload⟩, hv, h⟩ := Option.bind_eq_some_iff.mp h
    by_cases ht : Simulation.slot placement u v = t
    · simp only [ht, ite_true] at h
      obtain ⟨rfl, hpair⟩ := Prod.mk.inj (Option.some.inj h)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      exact ⟨hv, ((hostedSender_iff placement hplacement host t u).mp hu).1, ht⟩
    · simp [ht] at h
  · rintro ⟨hs, hh, ht⟩
    rw [(hostedSender_iff placement hplacement host t sender).mpr
      ⟨hh, slot_sender placement sender receiver t ht⟩]
    simp [hs, ht]

noncomputable def filterTag (pred : Tag V Payload → Prop) (message : Option (Tag V Payload)) :
    Option (Tag V Payload) := by
  classical
  exact message.filter (fun value => decide (pred value))

omit [Fintype V] in
theorem filterTag_iff (pred : Tag V Payload → Prop) (message : Option (Tag V Payload))
    (value : Tag V Payload) :
    filterTag pred message = some value ↔ message = some value ∧ pred value := by
  classical
  cases message with
  | none => simp [filterTag]
  | some x => simp [filterTag]

noncomputable def localTag (placement : V → P × Fin s) (host : P)
    (message : Option (Tag V Payload)) : Option (Tag V Payload) :=
  filterTag (fun value => (placement value.2.1).1 = host) message

noncomputable def networkSend (placement : V → P × Fin s) (host : P)
    (message : Option (Tag V Payload)) : Option (P × Tag V Payload) :=
  (filterTag (fun value => (placement value.2.1).1 ≠ host) message).map
    (fun value => ((placement value.2.1).1, value))

omit [Fintype V] in
theorem networkSend_iff (placement : V → P × Fin s) (host target : P)
    (message : Option (Tag V Payload)) (value : Tag V Payload) :
    networkSend placement host message = some (target, value) ↔
      message = some value ∧ (placement value.2.1).1 = target ∧
        (placement value.2.1).1 ≠ host := by
  unfold networkSend
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨tag, htag, heq⟩
    have ht : tag = value := congrArg Prod.snd heq
    subst tag
    have h := (filterTag_iff _ message value).mp htag
    exact ⟨h.1, congrArg Prod.fst heq, h.2⟩
  · rintro ⟨hm, hd, hr⟩
    exact ⟨value, (filterTag_iff _ message value).mpr ⟨hm, hr⟩, Prod.ext hd rfl⟩

/-- Recover the virtual observation addressed to one virtual receiver. -/
noncomputable def tagReceipt (message : Option (Tag V Payload)) (receiver : V) :
    Observation V Payload := by
  classical
  exact message.bind fun value =>
    if value.2.1 = receiver then some (value.1, value.2.2) else none

omit [Fintype V] in
theorem tagReceipt_iff (message : Option (Tag V Payload)) (sender receiver : V)
    (value : Payload) :
    tagReceipt message receiver = some (sender, value) ↔
      message = some (sender, receiver, value) := by
  classical
  cases message with
  | none => simp [tagReceipt]
  | some message =>
    rcases message with ⟨u, v, payload⟩
    by_cases h : v = receiver <;> simp [tagReceipt, h]

def computedSends (send : V → State → Option (V × Payload)) (states : Owned V State)
    (v : V) : Option (V × Payload) := (states v).bind (send v)

omit [Fintype V] in
theorem computedSends_owned (placement : V → P × Fin s)
    (send : V → State → Option (V × Payload)) (states : V → State)
    (host : P) (v : V) (h : (placement v).1 = host) :
    computedSends send (ownedValues placement states host) v = send v (states v) := by
  simp [computedSends, ownedValues, h]

theorem actual_scheduledTag_iff (round : LegalRound V Payload)
    (placement : V → P × Fin s) (hplacement : Function.Injective placement)
    (send : V → State → Option (V × Payload)) (states : V → State)
    (hactual : ∀ v, send v (states v) = round.outgoing v)
    (host : P) (t : Fin (s * s)) (sender receiver : V) (value : Payload) :
    scheduledTag placement (computedSends send (ownedValues placement states host)) host t =
        some (sender, receiver, value) ↔
      round.outgoing sender = some (receiver, value) ∧ (placement sender).1 = host ∧
        Simulation.slot placement sender receiver = t := by
  rw [scheduledTag_iff placement hplacement]
  constructor
  · rintro ⟨hs, hh, ht⟩
    rw [computedSends_owned placement send states host sender hh, hactual] at hs
    exact ⟨hs, hh, ht⟩
  · rintro ⟨hs, hh, ht⟩
    refine ⟨?_, hh, ht⟩
    rw [computedSends_owned placement send states host sender hh, hactual]
    exact hs

theorem actual_networkSend (round : LegalRound V Payload)
    (placement : V → P × Fin s) (hplacement : Function.Injective placement)
    (send : V → State → Option (V × Payload)) (states : V → State)
    (hactual : ∀ v, send v (states v) = round.outgoing v)
    (host : P) (t : Fin (s * s)) :
    networkSend placement host
      (scheduledTag placement (computedSends send (ownedValues placement states host)) host t) =
      (Simulation.physicalRound round placement hplacement t).outgoing host := by
  apply option_eq_of_some_iff
  rintro ⟨target, sender, receiver, value⟩
  rw [networkSend_iff, actual_scheduledTag_iff round placement hplacement send states hactual,
    Simulation.physical_outgoing_iff]
  constructor
  · rintro ⟨⟨hs, hh, ht⟩, hd, hr⟩
    exact ⟨hs, hh, hd, by intro h; exact hr (h.symm.trans hh), ht⟩
  · rintro ⟨hs, hh, hd, hr, ht⟩
    exact ⟨⟨hs, hh, ht⟩, hd, by intro h; exact hr (hh.trans h.symm)⟩

theorem actual_localReceipt_iff (round : LegalRound V Payload)
    (placement : V → P × Fin s) (hplacement : Function.Injective placement)
    (send : V → State → Option (V × Payload)) (states : V → State)
    (hactual : ∀ v, send v (states v) = round.outgoing v)
    (host : P) (t : Fin (s * s)) (sender receiver : V) (value : Payload) :
    tagReceipt (localTag placement host
      (scheduledTag placement (computedSends send (ownedValues placement states host)) host t)) receiver =
        some (sender, value) ↔
      round.outgoing sender = some (receiver, value) ∧ (placement sender).1 = host ∧
        (placement receiver).1 = host ∧ Simulation.slot placement sender receiver = t := by
  rw [tagReceipt_iff]
  unfold localTag
  rw [filterTag_iff, actual_scheduledTag_iff round placement hplacement send states hactual]
  constructor
  · rintro ⟨⟨hs, hh, ht⟩, hd⟩
    exact ⟨hs, hh, hd, ht⟩
  · rintro ⟨hs, hh, hd, ht⟩
    exact ⟨⟨hs, hh, ht⟩, hd⟩

theorem actual_remoteReceipt_iff (round : LegalRound V Payload)
    (placement : V → P × Fin s) (hplacement : Function.Injective placement)
    (host : P) (t : Fin (s * s)) (sender receiver : V) (value : Payload) :
    tagReceipt (((Simulation.physicalRound round placement hplacement t).incoming host).map
      Prod.snd) receiver = some (sender, value) ↔
      round.outgoing sender = some (receiver, value) ∧ (placement receiver).1 = host ∧
        (placement sender).1 ≠ (placement receiver).1 ∧
        Simulation.slot placement sender receiver = t := by
  rw [tagReceipt_iff, Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨physicalSender, message⟩, hi, heq⟩
    change message = (sender, receiver, value) at heq
    subst message
    have h := (Simulation.physical_incoming_iff round placement hplacement t
      physicalSender host sender receiver value).mp hi
    exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  · rintro ⟨hs, hd, hr, ht⟩
    exact ⟨((placement sender).1, (sender, receiver, value)),
      (Simulation.physical_incoming_iff round placement hplacement t
        _ host sender receiver value).mpr ⟨hs, rfl, hd, hr, ht⟩, rfl⟩

/-- The local receive operation combines the actual physical incoming record
with a message copied from a colocated virtual sender. -/
noncomputable def observe (incoming : Observation P (Tag V Payload))
    (localMessage : Option (Tag V Payload)) (receiver : V) : Observation V Payload :=
  (tagReceipt localMessage receiver).orElse fun _ => tagReceipt (incoming.map Prod.snd) receiver

theorem actual_observe_iff (round : LegalRound V Payload)
    (placement : V → P × Fin s) (hplacement : Function.Injective placement)
    (send : V → State → Option (V × Payload)) (states : V → State)
    (hactual : ∀ v, send v (states v) = round.outgoing v)
    (host : P) (t : Fin (s * s)) (sender receiver : V) (value : Payload) :
    observe (Simulation.physicalRound round placement hplacement t |>.incoming host)
      (localTag placement host
        (scheduledTag placement (computedSends send (ownedValues placement states host)) host t)) receiver =
        some (sender, value) ↔
      round.outgoing sender = some (receiver, value) ∧ (placement receiver).1 = host ∧
        Simulation.slot placement sender receiver = t := by
  let localMessage := localTag placement host
    (scheduledTag placement (computedSends send (ownedValues placement states host)) host t)
  change observe (Simulation.physicalRound round placement hplacement t |>.incoming host)
    localMessage receiver = some (sender, value) ↔ _
  constructor
  · intro h
    cases hl : tagReceipt localMessage receiver with
    | none =>
      have hr : tagReceipt (((Simulation.physicalRound round placement hplacement t).incoming host).map
          Prod.snd) receiver = some (sender, value) := by
        simpa [observe, hl] using h
      have hx := (actual_remoteReceipt_iff round placement hplacement host t sender receiver value).mp hr
      exact ⟨hx.1, hx.2.1, hx.2.2.2⟩
    | some message =>
      have hm : message = (sender, value) := by
        simpa [observe, hl] using h
      subst message
      have hx := (actual_localReceipt_iff round placement hplacement send states hactual
        host t sender receiver value).mp hl
      exact ⟨hx.1, hx.2.2.1, hx.2.2.2⟩
  · rintro ⟨hs, hd, ht⟩
    by_cases hh : (placement sender).1 = host
    · have hl := (actual_localReceipt_iff round placement hplacement send states hactual
        host t sender receiver value).mpr ⟨hs, hh, hd, ht⟩
      change tagReceipt localMessage receiver = some (sender, value) at hl
      simp [observe, hl]
    · have hr := (actual_remoteReceipt_iff round placement hplacement host t sender receiver value).mpr
        ⟨hs, hd, by intro he; exact hh (he.trans hd), ht⟩
      have hl : tagReceipt localMessage receiver = none := by
        cases hx : tagReceipt localMessage receiver with
        | none => rfl
        | some message =>
          rcases message with ⟨u, payload⟩
          have hp := (actual_localReceipt_iff round placement hplacement send states hactual
            host t u receiver payload).mp hx
          have hu := (round.incoming_unique hp.1 hs).1
          exact False.elim (hh (by simpa only [hu] using hp.2.1))
      simp [observe, hl, hr]

/-- This observation is used only in the execution witness and its invariant.
The physical program computes it from actual receipt, not from this definition. -/
noncomputable def selectedIncoming (round : LegalRound V Payload)
    (placement : V → P × Fin s) (selected : Fin (s * s) → Prop)
    (host : P) (receiver : V) : Observation V Payload := by
  classical
  exact if (placement receiver).1 = host then
    (round.incoming receiver).filter (fun message => decide (selected (Simulation.slot placement message.1 receiver)))
    else none

omit [Fintype V] in
theorem selectedIncoming_iff (round : LegalRound V Payload)
    (placement : V → P × Fin s) (selected : Fin (s * s) → Prop)
    (host : P) (sender receiver : V) (value : Payload) :
    selectedIncoming round placement selected host receiver = some (sender, value) ↔
      round.outgoing sender = some (receiver, value) ∧ (placement receiver).1 = host ∧
        selected (Simulation.slot placement sender receiver) := by
  classical
  rw [round.delivered]
  by_cases hh : (placement receiver).1 = host
  · simp [selectedIncoming, hh]
  · simp [selectedIncoming, hh]

theorem actual_observe (round : LegalRound V Payload)
    (placement : V → P × Fin s) (hplacement : Function.Injective placement)
    (send : V → State → Option (V × Payload)) (states : V → State)
    (hactual : ∀ v, send v (states v) = round.outgoing v)
    (host : P) (t : Fin (s * s)) (receiver : V) :
    observe (Simulation.physicalRound round placement hplacement t |>.incoming host)
      (localTag placement host
        (scheduledTag placement (computedSends send (ownedValues placement states host)) host t)) receiver =
      selectedIncoming round placement (fun slot => slot = t) host receiver := by
  apply option_eq_of_some_iff
  rintro ⟨sender, value⟩
  rw [actual_observe_iff round placement hplacement send states hactual,
    selectedIncoming_iff]

omit [Fintype V] in
theorem buffer_zero (round : LegalRound V Payload) (placement : V → P × Fin s)
    (host : P) (receiver : V) :
    selectedIncoming round placement (fun slot => slot.val < 0) host receiver = none := by
  classical
  simp [selectedIncoming]

omit [Fintype V] in
theorem buffer_complete (round : LegalRound V Payload) (placement : V → P × Fin s)
    (host : P) (receiver : V) (hh : (placement receiver).1 = host) :
    selectedIncoming round placement (fun slot => slot.val < s * s) host receiver =
      round.incoming receiver := by
  classical
  cases hi : round.incoming receiver with
  | none => simp [selectedIncoming, hh, hi]
  | some message => simp [selectedIncoming, hh, hi]

omit [Fintype V] in
theorem selectedIncoming_all (round : LegalRound V Payload) (placement : V → P × Fin s)
    (host : P) (receiver : V) (hh : (placement receiver).1 = host) :
    selectedIncoming round placement (fun _ => True) host receiver = round.incoming receiver := by
  classical
  cases hi : round.incoming receiver <;> simp [selectedIncoming, hh, hi, Option.filter]

omit [Fintype V] in
theorem buffer_step (round : LegalRound V Payload) (placement : V → P × Fin s)
    (host : P) (receiver : V) (t : Fin (s * s)) :
    (selectedIncoming round placement (fun slot => slot = t) host receiver).orElse
      (fun _ => selectedIncoming round placement (fun slot => slot.val < t.val) host receiver) =
      selectedIncoming round placement (fun slot => slot.val < t.val + 1) host receiver := by
  classical
  by_cases hh : (placement receiver).1 = host
  · cases hi : round.incoming receiver with
    | none => simp [selectedIncoming, hh, hi]
    | some message =>
      by_cases he : Simulation.slot placement message.1 receiver = t
      · simp [selectedIncoming, Option.filter, hh, hi, he]
      · have hne : (Simulation.slot placement message.1 receiver).val ≠ t.val :=
          fun h => he (Fin.ext h)
        by_cases hl : (Simulation.slot placement message.1 receiver).val < t.val
        · have hn : (Simulation.slot placement message.1 receiver).val < t.val + 1 := by omega
          simp [selectedIncoming, Option.filter, hh, hi, he, hl, hn]
        · have hn : ¬ (Simulation.slot placement message.1 receiver).val < t.val + 1 := by omega
          simp [selectedIncoming, Option.filter, hh, hi, he, hl, hn]
  · simp [selectedIncoming, hh]

/-- The batch keeps virtual states frozen; only its private incoming buffers
change while network slots execute. -/
@[ext] structure BatchState (V State Payload : Type*) where
  frozen : Owned V State
  buffer : V → Observation V Payload

noncomputable def batchProgram (placement : V → P × Fin s)
    (send : V → State → Option (V × Payload))
    (step : V → State → Observation V Payload → State) :
    Program P (Owned V State) (BatchState V State Payload) (Tag V Payload) (Owned V State) (s * s) := by
  classical
  exact {
    init := fun _ values => ⟨values, fun _ => none⟩
    send := fun t host state => networkSend placement host
      (scheduledTag placement (computedSends send state.frozen) host t)
    step := fun t host state incoming => ⟨state.frozen, fun receiver =>
      (observe incoming (localTag placement host
        (scheduledTag placement (computedSends send state.frozen) host t)) receiver).orElse
        fun _ => state.buffer receiver⟩
    finish := fun host state receiver => if (placement receiver).1 = host then
      (state.frozen receiver).map (fun value => step receiver value (state.buffer receiver)) else none
  }

noncomputable def batchExecution (round : LegalRound V Payload)
    (placement : V → P × Fin s) (hplacement : Function.Injective placement)
    (send : V → State → Option (V × Payload))
    (step : V → State → Observation V Payload → State) (states : V → State)
    (hactual : ∀ v, send v (states v) = round.outgoing v) :
    (batchProgram placement send step).Execution (ownedValues placement states) where
  state time host := ⟨ownedValues placement states host,
    selectedIncoming round placement (fun slot => slot.val < time.val) host⟩
  traffic := Simulation.physicalRound round placement hplacement
  initial host := by
    apply BatchState.ext
    · rfl
    · funext receiver
      exact buffer_zero round placement host receiver
  outgoing t host := by
    exact (actual_networkSend round placement hplacement send states hactual host t).symm
  noSelfSend := Simulation.physical_no_self_send round placement hplacement
  transition t host := by
    apply BatchState.ext
    · rfl
    · funext receiver
      change selectedIncoming round placement (fun slot => slot.val < t.val + 1) host receiver =
        (observe ((Simulation.physicalRound round placement hplacement t).incoming host)
          (localTag placement host
            (scheduledTag placement (computedSends send (ownedValues placement states host)) host t)) receiver).orElse
          (fun _ => selectedIncoming round placement (fun slot => slot.val < t.val) host receiver)
      rw [actual_observe round placement hplacement send states hactual]
      exact (buffer_step round placement host receiver t).symm

/-- The batch executes the genuine virtual transition, including a silent
observation when no message arrived; unowned states stay absent. -/
theorem batchExecution_output (round : LegalRound V Payload)
    (placement : V → P × Fin s) (hplacement : Function.Injective placement)
    (send : V → State → Option (V × Payload))
    (step : V → State → Observation V Payload → State) (states : V → State)
    (hactual : ∀ v, send v (states v) = round.outgoing v) (host : P) :
    (batchExecution round placement hplacement send step states hactual).output host =
      ownedValues placement (fun v => step v (states v) (round.incoming v)) host := by
  classical
  funext v
  by_cases hh : (placement v).1 = host
  · simp [Program.Execution.output, batchProgram, batchExecution, ownedValues, hh,
      selectedIncoming_all round placement host v hh]
  · simp [Program.Execution.output, batchProgram, batchExecution, ownedValues, hh]

/-- A public recurrence for the number of physical rounds; its equations agree
definitionally with the sequential-composition constructor. -/
def batchRounds (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => batchRounds s k + s * s

omit [Fintype V] in
theorem batchRounds_eq_mul (s k : ℕ) : batchRounds s k = k * (s * s) := by
  induction k with
  | zero => simp [batchRounds]
  | succ k ih => simp [batchRounds, ih, Nat.succ_mul]

/-- Sequential composition stores earlier local stage states. No state is
transferred for free at a boundary; the next input is the preceding local output. -/
def PrefixState (V State Payload : Type*) : ℕ → Type _
  | 0 => BatchState V State Payload
  | k + 1 => PrefixState V State Payload k × BatchState V State Payload

def virtualSend (program : Program V View State Payload Output T) (k : ℕ)
    (node : V) (state : State) : Option (V × Payload) :=
  if hk : k < T then program.send ⟨k, hk⟩ node state else none

def virtualStep (program : Program V View State Payload Output T) (k : ℕ)
    (node : V) (state : State) (incoming : Observation V Payload) : State :=
  if hk : k < T then program.step ⟨k, hk⟩ node state incoming else state

noncomputable def prefixProgram (program : Program V View State Payload Output T)
    (placement : V → P × Fin s) : (k : ℕ) →
    Program P (Owned V State) (PrefixState V State Payload k) (Tag V Payload)
      (Owned V State) (batchRounds s k)
  | 0 => {
      init := fun _ values => ⟨values, fun _ => none⟩
      send := fun t => Fin.elim0 t
      step := fun t => Fin.elim0 t
      finish := fun _ state => state.frozen
    }
  | k + 1 => (prefixProgram program placement k).seq
      (batchProgram placement (virtualSend program k) (virtualStep program k))

/-- Transport the stated initial view without changing an execution's states,
traffic, or outputs. -/
def changeViews {Node Input Memory Word Result : Type*} {R : ℕ}
    {program : Program Node Input Memory Word Result R} {views other : Node → Input}
    (execution : program.Execution views) (h : views = other) : program.Execution other := by
  cases h
  exact execution

omit [Fintype V] in
theorem changeViews_output {Node Input Memory Word Result : Type*} {R : ℕ}
    {program : Program Node Input Memory Word Result R} {views other : Node → Input}
    (execution : program.Execution views) (h : views = other) :
    (changeViews execution h).output = execution.output := by
  cases h
  rfl

theorem prefix_exists (program : Program V View State Payload Output T)
    (placement : V → P × Fin s) (hplacement : Function.Injective placement)
    {views : V → View} (execution : program.Execution views) (k : ℕ) (hk : k ≤ T) :
    ∃ run : (prefixProgram program placement k).Execution
        (ownedValues placement (execution.atTime 0)),
      run.output = ownedValues placement (execution.atTime k) := by
  revert hk
  induction k with
  | zero =>
    intro _
    let run : (prefixProgram program placement 0).Execution
        (ownedValues placement (execution.atTime 0)) := {
      state := fun _ host => ⟨ownedValues placement (execution.atTime 0) host, fun _ => none⟩
      traffic := fun t => Fin.elim0 t
      initial := fun _ => rfl
      outgoing := fun t => Fin.elim0 t
      noSelfSend := fun t => Fin.elim0 t
      transition := fun t => Fin.elim0 t
    }
    exact ⟨run, rfl⟩
  | succ k ih =>
    intro hk
    have hlt : k < T := by omega
    obtain ⟨prior, hprior⟩ := ih (by omega)
    have hsend (v : V) : virtualSend program k v (execution.atTime k v) =
        (execution.traffic ⟨k, hlt⟩).outgoing v := by
      simp only [virtualSend, hlt, dite_true]
      symm
      have hs := execution.outgoing ⟨k, hlt⟩ v
      rw [← execution.atTime_fin (⟨k, hlt⟩ : Fin T).castSucc v] at hs
      simpa only [Fin.val_castSucc] using hs
    let batch := batchExecution (execution.traffic ⟨k, hlt⟩) placement hplacement
      (virtualSend program k) (virtualStep program k) (execution.atTime k) hsend
    let next := changeViews batch hprior.symm
    refine ⟨prior.seq next, ?_⟩
    have hnext : (fun v => virtualStep program k v (execution.atTime k v)
        ((execution.traffic ⟨k, hlt⟩).incoming v)) = execution.atTime (k + 1) := by
      funext v
      simp only [virtualStep, hlt, dite_true]
      exact (execution.atTime_step ⟨k, hlt⟩ v).symm
    calc
      (prior.seq next).output = next.output := funext (Program.Execution.seq_output prior next)
      _ = batch.output := changeViews_output batch hprior.symm
      _ = ownedValues placement (fun v => virtualStep program k v (execution.atTime k v)
          ((execution.traffic ⟨k, hlt⟩).incoming v)) :=
        funext (batchExecution_output (execution.traffic ⟨k, hlt⟩) placement hplacement
          (virtualSend program k) (virtualStep program k) (execution.atTime k) hsend)
      _ = ownedValues placement (execution.atTime (k + 1)) := congrArg (ownedValues placement) hnext

/-- Initialize only hosted states from this physical processor's own input.
Even a malformed unowned view is ignored. -/
noncomputable def initialStates (program : Program V View State Payload Output T)
    (placement : V → P × Fin s) (host : P) (input : Owned V View) : Owned V State := by
  classical
  exact fun v => if (placement v).1 = host then (input v).map (program.init v) else none

omit [Fintype V] in
theorem initialStates_owned (program : Program V View State Payload Output T)
    (placement : V → P × Fin s) (views : V → View) (host : P) :
    initialStates program placement host (ownedValues placement views host) =
      ownedValues placement (fun v => program.init v (views v)) host := by
  classical
  funext v
  by_cases hh : (placement v).1 = host <;> simp [initialStates, ownedValues, hh]

/-- All communication is the explicit sequential batch code. Initialization
and finalization perform only local maps on optional owned data. -/
noncomputable def groupedRawProgram (program : Program V View State Payload Output T)
    (placement : V → P × Fin s) :
    Program P (Owned V View) (PrefixState V State Payload T) (Tag V Payload)
      (Owned V Output) (batchRounds s T) where
  init host input := (prefixProgram program placement T).init host
    (initialStates program placement host input)
  send := (prefixProgram program placement T).send
  step := (prefixProgram program placement T).step
  finish host state v := ((prefixProgram program placement T).finish host state v).map (program.finish v)

theorem groupedRaw_exists (program : Program V View State Payload Output T)
    (placement : V → P × Fin s) (hplacement : Function.Injective placement)
    {views : V → View} (execution : program.Execution views) :
    ∃ physical : (groupedRawProgram program placement).Execution (ownedValues placement views),
      physical.output = ownedValues placement execution.output := by
  obtain ⟨stages, hfinal⟩ := prefix_exists program placement hplacement execution T le_rfl
  let physical : (groupedRawProgram program placement).Execution (ownedValues placement views) := {
    state := stages.state
    traffic := stages.traffic
    initial := fun host => by
      change stages.state 0 host = (prefixProgram program placement T).init host
        (initialStates program placement host (ownedValues placement views host))
      have hi : execution.atTime 0 = fun v => program.init v (views v) :=
        funext (fun v => execution.atTime_zero v)
      rw [stages.initial, initialStates_owned, hi]
    outgoing := stages.outgoing
    noSelfSend := stages.noSelfSend
    transition := stages.transition
  }
  refine ⟨physical, ?_⟩
  classical
  funext host v
  change (stages.output host v).map (program.finish v) = _
  rw [hfinal]
  by_cases hh : (placement v).1 = host
  · simp [ownedValues, hh, execution.finish_atTime]
  · simp [ownedValues, hh]

def castProgram {Node Input Memory Word Result : Type*} {r q : ℕ}
    (h : r = q) (program : Program Node Input Memory Word Result r) :
    Program Node Input Memory Word Result q := h ▸ program

def castExecution {Node Input Memory Word Result : Type*} {r q : ℕ}
    (h : r = q) {program : Program Node Input Memory Word Result r}
    {views : Node → Input} (execution : program.Execution views) :
    (castProgram h program).Execution views := by
  cases h
  exact execution

omit [Fintype V] in
theorem castExecution_output {Node Input Memory Word Result : Type*} {r q : ℕ}
    (h : r = q) {program : Program Node Input Memory Word Result r}
    {views : Node → Input} (execution : program.Execution views) :
    (castExecution h execution).output = execution.output := by
  cases h
  rfl

/-- The complete local physical program, with exactly T*s*s rounds and
fixed tagged payload type. It is independent of the virtual input/execution. -/
noncomputable def groupedProgram (program : Program V View State Payload Output T)
    (placement : V → P × Fin s) :
    Program P (Owned V View) (PrefixState V State Payload T) (Tag V Payload)
      (Owned V Output) (T * (s * s)) :=
  castProgram (batchRounds_eq_mul s T) (groupedRawProgram program placement)

/-- Operational simulation of an arbitrary legal deterministic execution.
The witness satisfies the physical program's actual initialization, sends,
local transitions and network legality. The conclusion includes absence of
every unowned output, not only correctness at a chosen virtual processor. -/
theorem exists_grouped_execution (program : Program V View State Payload Output T)
    (placement : V → P × Fin s) (hplacement : Function.Injective placement)
    {views : V → View} (execution : program.Execution views) :
    ∃ physical : (groupedProgram program placement).Execution (ownedValues placement views),
      physical.output = ownedValues placement execution.output := by
  obtain ⟨physical, houtput⟩ := groupedRaw_exists program placement hplacement execution
  refine ⟨castExecution (batchRounds_eq_mul s T) physical, ?_⟩
  exact (castExecution_output (batchRounds_eq_mul s T) physical).trans houtput

/-- Every virtual output is held at its assigned physical host. No public
oracle traffic schedule is assumed, and no remote state is supplied initially. -/
theorem exists_grouped_execution_outputs (program : Program V View State Payload Output T)
    (placement : V → P × Fin s) (hplacement : Function.Injective placement)
    {views : V → View} (execution : program.Execution views) :
    ∃ physical : (groupedProgram program placement).Execution (ownedValues placement views),
      ∀ v, physical.output (placement v).1 v = some (execution.output v) := by
  obtain ⟨physical, houtput⟩ := exists_grouped_execution program placement hplacement execution
  refine ⟨physical, ?_⟩
  intro v
  rw [houtput]
  simp [ownedValues]

/-- Choose the execution witness already proved to satisfy the explicit local
physical program. The program itself has no access to this witness. -/
noncomputable def groupedExecution (program : Program V View State Payload Output T)
    (placement : V → P × Fin s) (hplacement : Function.Injective placement)
    {views : V → View} (execution : program.Execution views) :
    (groupedProgram program placement).Execution (ownedValues placement views) :=
  Classical.choose (exists_grouped_execution program placement hplacement execution)

theorem groupedExecution_output (program : Program V View State Payload Output T)
    (placement : V → P × Fin s) (hplacement : Function.Injective placement)
    {views : V → View} (execution : program.Execution views) :
    (groupedExecution program placement hplacement execution).output =
      ownedValues placement execution.output :=
  Classical.choose_spec (exists_grouped_execution program placement hplacement execution)

theorem groupedExecution_owned_output (program : Program V View State Payload Output T)
    (placement : V → P × Fin s) (hplacement : Function.Injective placement)
    {views : V → View} (execution : program.Execution views) (v : V) :
    (groupedExecution program placement hplacement execution).output (placement v).1 v =
      some (execution.output v) := by
  rw [groupedExecution_output]
  simp [ownedValues]

theorem groupedExecution_unowned_output (program : Program V View State Payload Output T)
    (placement : V → P × Fin s) (hplacement : Function.Injective placement)
    {views : V → View} (execution : program.Execution views) (host : P) (v : V)
    (h : (placement v).1 ≠ host) :
    (groupedExecution program placement hplacement execution).output host v = none := by
  rw [groupedExecution_output]
  simp [ownedValues, h]

end RectangularMM.GroupedExecution
