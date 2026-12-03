module

public import RectangularMM.OnlineRedistribution
public import RectangularMM.GroupedExecution

@[expose] public section

/-! # Adaptive virtual-processor simulation through the actual online router
Each host generates records only from its own frozen virtual states. A fixed
comparison network routes these private destinations through the implemented
OnlineRedistribution program. Only its pure sorting correctness is external.
The returned records determine the exact virtual incoming observation, including
silence and colocated messages. Sequential composition supplies all batches.
-/

namespace RectangularMM.OnlineGroupedExecution

open RectangularMM.CanonicalDND RectangularMM.Communication RectangularMM.Network

variable {n N s T : ℕ} {View State Message Output : Type*}

abbrev Payload (n N s : ℕ) (Message : Type*) :=
  OnlineRedistribution.Payload N s (Fin n) (Fin n × Message)

abbrev Records (n N s : ℕ) (Message : Type*) :=
  OnlineProtocol.View N s (Fin n) (Fin n × Message)

noncomputable def slotNode (placement : Fin n → Fin N × Fin s)
    (host : Fin N) (slot : Fin s) : Option (Fin n) :=
  OnlineRouting.selectPacket (fun v => placement v = (host, slot))

theorem slotNode_iff (placement : Fin n → Fin N × Fin s)
    (hplacement : Function.Injective placement) (host : Fin N) (slot : Fin s) (v : Fin n) :
    slotNode placement host slot = some v ↔ placement v = (host, slot) := by
  apply OnlineRouting.selectPacket_eq_some_iff
  intro u v hu hv
  exact hplacement (hu.trans hv.symm)

/-- A local array slot reads the state of the unique virtual node assigned to
it. Both the message value and its private destination come from that state. -/
noncomputable def records (placement : Fin n → Fin N × Fin s)
    (send : Fin n → State → Option (Fin n × Message)) (host : Fin N)
    (states : GroupedExecution.Owned (Fin n) State) : Records n N s Message :=
  fun slot => (slotNode placement host slot).bind fun sender =>
    (GroupedExecution.computedSends send states sender).map fun message =>
      (sender, (placement message.1).1, message)

theorem records_iff (placement : Fin n → Fin N × Fin s)
    (hplacement : Function.Injective placement)
    (send : Fin n → State → Option (Fin n × Message)) (host target : Fin N)
    (states : GroupedExecution.Owned (Fin n) State) (slot : Fin s)
    (sender receiver : Fin n) (value : Message) :
    records placement send host states slot = some (sender, target, receiver, value) ↔
      placement sender = (host, slot) ∧
        GroupedExecution.computedSends send states sender = some (receiver, value) ∧
        (placement receiver).1 = target := by
  unfold records
  rw [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨u, hu, hm⟩
    obtain ⟨message, hsend, heq⟩ := Option.map_eq_some_iff.mp hm
    have hs : u = sender := congrArg Prod.fst heq
    have hv : message = (receiver, value) := congrArg (fun record => record.2.2) heq
    subst u
    subst message
    exact ⟨(slotNode_iff placement hplacement host slot sender).mp hu,
      hsend, congrArg (fun record => record.2.1) heq⟩
  · rintro ⟨hp, hs, hd⟩
    exact ⟨sender, (slotNode_iff placement hplacement host slot sender).mpr hp,
      Option.map_eq_some_iff.mpr ⟨(receiver, value), hs, by simp only [hd]⟩⟩

noncomputable def recordViews (placement : Fin n → Fin N × Fin s)
    (send : Fin n → State → Option (Fin n × Message)) (states : Fin n → State) :
    Fin N → Records n N s Message :=
  fun host => records placement send host (GroupedExecution.ownedValues placement states host)

theorem actual_records_iff (round : LegalRound (Fin n) Message)
    (placement : Fin n → Fin N × Fin s) (hplacement : Function.Injective placement)
    (send : Fin n → State → Option (Fin n × Message)) (states : Fin n → State)
    (hactual : ∀ v, send v (states v) = round.outgoing v)
    (host target : Fin N) (slot : Fin s) (sender receiver : Fin n) (value : Message) :
    recordViews placement send states host slot = some (sender, target, receiver, value) ↔
      placement sender = (host, slot) ∧
        round.outgoing sender = some (receiver, value) ∧ (placement receiver).1 = target := by
  unfold recordViews
  rw [records_iff placement hplacement]
  constructor
  · rintro ⟨hp, hs, hd⟩
    rw [GroupedExecution.computedSends_owned placement send states host sender
      (congrArg Prod.fst hp), hactual] at hs
    exact ⟨hp, hs, hd⟩
  · rintro ⟨hp, hs, hd⟩
    refine ⟨hp, ?_, hd⟩
    rw [GroupedExecution.computedSends_owned placement send states host sender
      (congrArg Prod.fst hp), hactual]
    exact hs

theorem occurrence_spec (hs : 0 < s) (round : LegalRound (Fin n) Message)
    (placement : Fin n → Fin N × Fin s) (hplacement : Function.Injective placement)
    (send : Fin n → State → Option (Fin n × Message)) (states : Fin n → State)
    (hactual : ∀ v, send v (states v) = round.outgoing v)
    (p : OnlineProtocol.Occurrence hs (recordViews placement send states)) :
    let record := OnlineProtocol.recordOf hs (recordViews placement send states) p
    placement record.1 = (OnlineRouting.blockOwner hs p.val, OnlineRouting.deliveryTime hs p.val) ∧
      round.outgoing record.1 = some (record.2.2.1, record.2.2.2) ∧
      (placement record.2.2.1).1 = record.2.1 := by
  apply (actual_records_iff round placement hplacement send states hactual _ _ _ _ _ _).mp
  exact OnlineProtocol.recordOf_spec hs (recordViews placement send states) p

noncomputable def packetOfOccurrence (hs : 0 < s) (round : LegalRound (Fin n) Message)
    (placement : Fin n → Fin N × Fin s) (hplacement : Function.Injective placement)
    (send : Fin n → State → Option (Fin n × Message)) (states : Fin n → State)
    (hactual : ∀ v, send v (states v) = round.outgoing v)
    (p : OnlineProtocol.Occurrence hs (recordViews placement send states)) : Simulation.Packet round :=
  let record := OnlineProtocol.recordOf hs (recordViews placement send states) p
  ⟨record.1, record.2.2.1, record.2.2.2,
    (occurrence_spec hs round placement hplacement send states hactual p).2.1⟩

theorem packetOfOccurrence_injective (hs : 0 < s) (round : LegalRound (Fin n) Message)
    (placement : Fin n → Fin N × Fin s) (hplacement : Function.Injective placement)
    (send : Fin n → State → Option (Fin n × Message)) (states : Fin n → State)
    (hactual : ∀ v, send v (states v) = round.outgoing v) :
    Function.Injective (packetOfOccurrence hs round placement hplacement send states hactual) := by
  intro p q h
  have hsender := congrArg (fun packet : Simulation.Packet round => packet.sender) h
  have hp := (occurrence_spec hs round placement hplacement send states hactual p).1
  have hq := (occurrence_spec hs round placement hplacement send states hactual q).1
  have hcoords : (OnlineRouting.blockOwner hs p.val, OnlineRouting.deliveryTime hs p.val) =
      (OnlineRouting.blockOwner hs q.val, OnlineRouting.deliveryTime hs q.val) :=
    hp.symm.trans ((congrArg placement hsender).trans hq)
  apply Subtype.ext
  calc
    p.val = OnlineProtocol.position hs (OnlineRouting.blockOwner hs p.val)
        (OnlineRouting.deliveryTime hs p.val) := (OnlineProtocol.position_reconstruct hs p.val).symm
    _ = OnlineProtocol.position hs (OnlineRouting.blockOwner hs q.val)
        (OnlineRouting.deliveryTime hs q.val) :=
      congrArg (fun pair : Fin N × Fin s => OnlineProtocol.position hs pair.1 pair.2) hcoords
    _ = q.val := OnlineProtocol.position_reconstruct hs q.val

theorem packetOfOccurrence_destination (hs : 0 < s) (round : LegalRound (Fin n) Message)
    (placement : Fin n → Fin N × Fin s) (hplacement : Function.Injective placement)
    (send : Fin n → State → Option (Fin n × Message)) (states : Fin n → State)
    (hactual : ∀ v, send v (states v) = round.outgoing v)
    (p : OnlineProtocol.Occurrence hs (recordViews placement send states)) :
    Simulation.destination placement (packetOfOccurrence hs round placement hplacement send states hactual p) =
      OnlineRouting.destination (OnlineProtocol.destinationKey hs (recordViews placement send states)) p := by
  exact (occurrence_spec hs round placement hplacement send states hactual p).2.2.trans
    (OnlineProtocol.recordOf_destination hs (recordViews placement send states) p).symm

/-- The original unsorted records have bounded destination load because they
represent distinct actual virtual messages. No sorting or routing premise is
used to establish this input requirement. -/
theorem recordViews_load (hs : 0 < s) (round : LegalRound (Fin n) Message)
    (placement : Fin n → Fin N × Fin s) (hplacement : Function.Injective placement)
    (send : Fin n → State → Option (Fin n × Message)) (states : Fin n → State)
    (hactual : ∀ v, send v (states v) = round.outgoing v) (node : Fin N) :
    (Finset.univ.filter (fun r =>
      OnlineProtocol.destinationKey hs (recordViews placement send states) r = node.castSucc)).card ≤ s := by
  classical
  let views := recordViews placement send states
  let fiber := Finset.univ.filter (fun r => OnlineProtocol.destinationKey hs views r = node.castSucc)
  let asOccurrence : ↥fiber → OnlineProtocol.Occurrence hs views := fun r =>
    ⟨r.val, by
      have hk := (Finset.mem_filter.mp r.property).2
      simpa only [hk, Fin.val_castSucc] using node.isLt⟩
  let target := Finset.univ.filter (fun p : Simulation.Packet round => Simulation.destination placement p = node)
  let embed : ↥fiber → ↥target := fun r =>
    ⟨packetOfOccurrence hs round placement hplacement send states hactual (asOccurrence r), by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [packetOfOccurrence_destination]
      apply Fin.ext
      change (OnlineProtocol.destinationKey hs views r.val).val = node.val
      rw [(Finset.mem_filter.mp r.property).2]
      rfl⟩
  have hinj : Function.Injective embed := by
    intro p q h
    apply Subtype.ext
    have hpacket := congrArg Subtype.val h
    have hocc := packetOfOccurrence_injective hs round placement hplacement send states hactual hpacket
    exact congrArg (fun r : OnlineProtocol.Occurrence hs views => r.val) hocc
  have hcard : fiber.card ≤ target.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective embed hinj
  exact hcard.trans (Simulation.incoming_load_le_slots round placement hplacement node)

theorem destinationValues_iff (hs : 0 < s) (round : LegalRound (Fin n) Message)
    (placement : Fin n → Fin N × Fin s) (hplacement : Function.Injective placement)
    (send : Fin n → State → Option (Fin n × Message)) (states : Fin n → State)
    (hactual : ∀ v, send v (states v) = round.outgoing v)
    (host : Fin N) (sender receiver : Fin n) (value : Message) :
    (sender, receiver, value) ∈ OnlineProtocol.destinationValues hs (recordViews placement send states) host ↔
      round.outgoing sender = some (receiver, value) ∧ (placement receiver).1 = host := by
  rw [OnlineProtocol.destinationValues_mem_iff]
  constructor
  · rintro ⟨r, hr⟩
    have h := (actual_records_iff round placement hplacement send states hactual _ host _ sender receiver value).mp hr
    exact h.2
  · rintro ⟨hsent, hhost⟩
    refine ⟨OnlineProtocol.position hs (placement sender).1 (placement sender).2, ?_⟩
    rw [OnlineProtocol.flattened_position]
    exact (actual_records_iff round placement hplacement send states hactual _ host _ sender receiver value).mpr
      ⟨rfl, hsent, hhost⟩

/-- Decode only from the finite set physically returned to this processor. -/
noncomputable def readIncoming (values : Finset (Fin n × (Fin n × Message))) (receiver : Fin n) :
    Observation (Fin n) Message := by
  classical
  exact (OnlineRouting.selectPacket (Packet := ↥values) (fun record => record.val.2.1 = receiver)).map
    (fun record => (record.val.1, record.val.2.2))

theorem readIncoming_iff (values : Finset (Fin n × (Fin n × Message))) (receiver : Fin n)
    (hunique : ∀ p ∈ values, ∀ q ∈ values, p.2.1 = receiver → q.2.1 = receiver → p = q)
    (sender : Fin n) (value : Message) :
    readIncoming values receiver = some (sender, value) ↔ (sender, receiver, value) ∈ values := by
  classical
  unfold readIncoming
  rw [OnlineRouting.selectPacket_map_eq_some_iff _ (by
    intro p q hp hq
    exact Subtype.ext (hunique p.val p.property q.val q.property hp hq))]
  constructor
  · rintro ⟨p, hp, heq⟩
    have hs : p.val.1 = sender := congrArg (fun x : Fin n × Message => x.1) heq
    have hv : p.val.2.2 = value := congrArg (fun x : Fin n × Message => x.2) heq
    have hdata : p.val = (sender, receiver, value) :=
      Prod.ext hs (Prod.ext hp hv)
    simpa only [hdata] using p.property
  · intro hp
    exact ⟨⟨(sender, receiver, value), hp⟩, rfl, rfl⟩

theorem readIncoming_actual (hs : 0 < s) (round : LegalRound (Fin n) Message)
    (placement : Fin n → Fin N × Fin s) (hplacement : Function.Injective placement)
    (send : Fin n → State → Option (Fin n × Message)) (states : Fin n → State)
    (hactual : ∀ v, send v (states v) = round.outgoing v) (host : Fin N) (receiver : Fin n) :
    readIncoming (OnlineProtocol.destinationValues hs (recordViews placement send states) host) receiver =
      if (placement receiver).1 = host then round.incoming receiver else none := by
  classical
  have huniq : ∀ p ∈ OnlineProtocol.destinationValues hs (recordViews placement send states) host,
      ∀ q ∈ OnlineProtocol.destinationValues hs (recordViews placement send states) host,
      p.2.1 = receiver → q.2.1 = receiver → p = q := by
    rintro ⟨u, v, x⟩ hp ⟨u', v', x'⟩ hq hpr hqr
    change v = receiver at hpr
    change v' = receiver at hqr
    subst v
    subst v'
    have hp' := (destinationValues_iff hs round placement hplacement send states hactual host u receiver x).mp hp
    have hq' := (destinationValues_iff hs round placement hplacement send states hactual host u' receiver x').mp hq
    have heq := round.incoming_unique hp'.1 hq'.1
    exact Prod.ext heq.1 (Prod.ext rfl heq.2)
  apply GroupedExecution.option_eq_of_some_iff
  rintro ⟨sender, value⟩
  rw [readIncoming_iff _ receiver huniq, destinationValues_iff hs round placement hplacement send states hactual,
    round.delivered]
  by_cases h : (placement receiver).1 = host <;> simp [h]

abbrev RouterState (n N s : ℕ) (Message : Type*) (hs : 0 < s)
    (layers : List (SortingProtocol.Layer (N * s))) :=
  (SortingProtocol.compiled hs
    (OnlineProtocol.recordKey (n := N) (Label := Fin n) (Value := Fin n × Message)) layers).State ×
    OnlineProtocol.State N s (Fin n) (Fin n × Message)

abbrev BatchState (n N s : ℕ) (State Message : Type*) (hs : 0 < s)
    (layers : List (SortingProtocol.Layer (N * s))) :=
  GroupedExecution.Owned (Fin n) State × RouterState n N s Message hs layers

noncomputable def finish (placement : Fin n → Fin N × Fin s)
    (step : Fin n → State → Observation (Fin n) Message → State) (host : Fin N)
    (result : GroupedExecution.Owned (Fin n) State × Finset (Fin n × (Fin n × Message))) :
    GroupedExecution.Owned (Fin n) State := by
  classical
  exact fun receiver => if (placement receiver).1 = host then
    (result.1 receiver).map (fun state => step receiver state (readIncoming result.2 receiver)) else none

theorem finish_actual (hs : 0 < s) (round : LegalRound (Fin n) Message)
    (placement : Fin n → Fin N × Fin s) (hplacement : Function.Injective placement)
    (send : Fin n → State → Option (Fin n × Message))
    (step : Fin n → State → Observation (Fin n) Message → State) (states : Fin n → State)
    (hactual : ∀ v, send v (states v) = round.outgoing v) (host : Fin N) :
    finish placement step host (GroupedExecution.ownedValues placement states host,
      OnlineProtocol.destinationValues hs (recordViews placement send states) host) =
      GroupedExecution.ownedValues placement (fun v => step v (states v) (round.incoming v)) host := by
  classical
  funext v
  by_cases hh : (placement v).1 = host
  · simp only [finish, GroupedExecution.ownedValues, ite_eq_left hh, Option.map_some]
    rw [readIncoming_actual hs round placement hplacement send states hactual]
    simp only [ite_eq_left hh]
  · simp only [finish, GroupedExecution.ownedValues, ite_eq_right hh]

/-- One actual online routing batch, retaining the original local virtual
states in memory. The sorting certificate is not an argument to this code. -/
noncomputable def batchProgram (hs : 0 < s) (layers : List (SortingProtocol.Layer (N * s)))
    (placement : Fin n → Fin N × Fin s)
    (send : Fin n → State → Option (Fin n × Message))
    (step : Fin n → State → Observation (Fin n) Message → State) :
    Program (Fin N) (GroupedExecution.Owned (Fin n) State)
      (BatchState n N s State Message hs layers) (Payload n N s Message)
      (GroupedExecution.Owned (Fin n) State)
      (OnlineRedistribution.rounds (Label := Fin n) (Value := Fin n × Message) hs layers) :=
  (((OnlineRedistribution.program (Label := Fin n) (Value := Fin n × Message) hs layers).withMemory
      (Extra := GroupedExecution.Owned (Fin n) State)).mapView
    (fun host states => (states, records placement send host states))).mapOutput (finish placement step)

noncomputable def batchExecution (hs : 0 < s) (layers : List (SortingProtocol.Layer (N * s)))
    (hsorts : SortingProtocol.Sorts
      (OnlineProtocol.recordKey (n := N) (Label := Fin n) (Value := Fin n × Message)) layers)
    (round : LegalRound (Fin n) Message)
    (placement : Fin n → Fin N × Fin s) (hplacement : Function.Injective placement)
    (send : Fin n → State → Option (Fin n × Message))
    (step : Fin n → State → Observation (Fin n) Message → State) (states : Fin n → State)
    (hactual : ∀ v, send v (states v) = round.outgoing v) :
    (batchProgram hs layers placement send step).Execution (GroupedExecution.ownedValues placement states) :=
  (((OnlineRedistribution.execution hs layers hsorts (recordViews placement send states)
      (recordViews_load hs round placement hplacement send states hactual)).withMemory
        (GroupedExecution.ownedValues placement states)).mapView
    (fun host localStates => (localStates, records placement send host localStates))
      (GroupedExecution.ownedValues placement states)).mapOutput (finish placement step)

theorem batchExecution_output (hs : 0 < s) (layers : List (SortingProtocol.Layer (N * s)))
    (hsorts : SortingProtocol.Sorts
      (OnlineProtocol.recordKey (n := N) (Label := Fin n) (Value := Fin n × Message)) layers)
    (round : LegalRound (Fin n) Message)
    (placement : Fin n → Fin N × Fin s) (hplacement : Function.Injective placement)
    (send : Fin n → State → Option (Fin n × Message))
    (step : Fin n → State → Observation (Fin n) Message → State) (states : Fin n → State)
    (hactual : ∀ v, send v (states v) = round.outgoing v) (host : Fin N) :
    (batchExecution hs layers hsorts round placement hplacement send step states hactual).output host =
      GroupedExecution.ownedValues placement (fun v => step v (states v) (round.incoming v)) host := by
  change finish placement step host (GroupedExecution.ownedValues placement states host,
    (OnlineRedistribution.execution hs layers hsorts (recordViews placement send states)
      (recordViews_load hs round placement hplacement send states hactual)).output host) = _
  rw [OnlineRedistribution.output_exact]
  exact finish_actual hs round placement hplacement send step states hactual host

def batchTime (s length : ℕ) : ℕ := (length + 1) * (4 * s) + s

theorem batchTime_eq (s length : ℕ) : batchTime s length = 4 * s * (length + 1) + s := by
  simp only [batchTime, Nat.mul_comm]

noncomputable def accumulatedRounds (n : ℕ) (Message : Type*) (hs : 0 < s)
    (layers : List (SortingProtocol.Layer (N * s))) : ℕ → ℕ
  | 0 => 0
  | k + 1 => accumulatedRounds n Message hs layers k +
      OnlineRedistribution.rounds (Label := Fin n) (Value := Fin n × Message) hs layers

theorem accumulatedRounds_eq (n : ℕ) (Message : Type*) (hs : 0 < s)
    (layers : List (SortingProtocol.Layer (N * s))) (k : ℕ) :
    accumulatedRounds n Message hs layers k = k * batchTime s layers.length := by
  induction k with
  | zero => simp [accumulatedRounds]
  | succ k ih =>
    simp only [accumulatedRounds, ih, OnlineRedistribution.rounds_eq, batchTime, Nat.succ_mul]

def PrefixState (n N s : ℕ) (State Message : Type*) (hs : 0 < s)
    (layers : List (SortingProtocol.Layer (N * s))) : ℕ → Type _
  | 0 => GroupedExecution.Owned (Fin n) State × Records n N s Message
  | k + 1 => PrefixState n N s State Message hs layers k × BatchState n N s State Message hs layers

noncomputable def prefixProgram (program : Program (Fin n) View State Message Output T)
    (placement : Fin n → Fin N × Fin s) (hs : 0 < s)
    (layers : List (SortingProtocol.Layer (N * s))) : (k : ℕ) →
    Program (Fin N) (GroupedExecution.Owned (Fin n) State)
      (PrefixState n N s State Message hs layers k) (Payload n N s Message)
      (GroupedExecution.Owned (Fin n) State) (accumulatedRounds n Message hs layers k)
  | 0 => {
      init := fun _ values => (values, fun _ => none)
      send := fun time => Fin.elim0 time
      step := fun time => Fin.elim0 time
      finish := fun _ state => state.1
    }
  | k + 1 => (prefixProgram program placement hs layers k).seq
      (batchProgram hs layers placement (GroupedExecution.virtualSend program k)
        (GroupedExecution.virtualStep program k))

theorem prefix_exists (program : Program (Fin n) View State Message Output T)
    (placement : Fin n → Fin N × Fin s) (hplacement : Function.Injective placement) (hs : 0 < s)
    (layers : List (SortingProtocol.Layer (N * s)))
    (hsorts : SortingProtocol.Sorts
      (OnlineProtocol.recordKey (n := N) (Label := Fin n) (Value := Fin n × Message)) layers)
    {views : Fin n → View} (execution : program.Execution views) (k : ℕ) (hk : k ≤ T) :
    ∃ run : (prefixProgram program placement hs layers k).Execution
        (GroupedExecution.ownedValues placement (execution.atTime 0)),
      run.output = GroupedExecution.ownedValues placement (execution.atTime k) := by
  revert hk
  induction k with
  | zero =>
    intro _
    let run : (prefixProgram program placement hs layers 0).Execution
        (GroupedExecution.ownedValues placement (execution.atTime 0)) := {
      state := fun _ host => (GroupedExecution.ownedValues placement (execution.atTime 0) host, fun _ => none)
      traffic := fun time => Fin.elim0 time
      initial := fun _ => rfl
      outgoing := fun time => Fin.elim0 time
      noSelfSend := fun time => Fin.elim0 time
      transition := fun time => Fin.elim0 time
    }
    exact ⟨run, rfl⟩
  | succ k ih =>
    intro hk
    have hlt : k < T := by omega
    obtain ⟨prior, hprior⟩ := ih (by omega)
    have hsend (v : Fin n) : GroupedExecution.virtualSend program k v (execution.atTime k v) =
        (execution.traffic ⟨k, hlt⟩).outgoing v := by
      simp only [GroupedExecution.virtualSend, hlt, dite_true]
      symm
      have hv := execution.outgoing ⟨k, hlt⟩ v
      rw [← execution.atTime_fin (⟨k, hlt⟩ : Fin T).castSucc v] at hv
      simpa only [Fin.val_castSucc] using hv
    let batch := batchExecution hs layers hsorts (execution.traffic ⟨k, hlt⟩) placement hplacement
      (GroupedExecution.virtualSend program k) (GroupedExecution.virtualStep program k)
      (execution.atTime k) hsend
    let next := GroupedExecution.changeViews batch hprior.symm
    refine ⟨prior.seq next, ?_⟩
    have hnext : (fun v => GroupedExecution.virtualStep program k v (execution.atTime k v)
        ((execution.traffic ⟨k, hlt⟩).incoming v)) = execution.atTime (k + 1) := by
      funext v
      simp only [GroupedExecution.virtualStep, hlt, dite_true]
      exact (execution.atTime_step ⟨k, hlt⟩ v).symm
    calc
      (prior.seq next).output = next.output := funext (Program.Execution.seq_output prior next)
      _ = batch.output := GroupedExecution.changeViews_output batch hprior.symm
      _ = GroupedExecution.ownedValues placement
          (fun v => GroupedExecution.virtualStep program k v (execution.atTime k v)
            ((execution.traffic ⟨k, hlt⟩).incoming v)) :=
        funext (batchExecution_output hs layers hsorts (execution.traffic ⟨k, hlt⟩) placement hplacement
          (GroupedExecution.virtualSend program k) (GroupedExecution.virtualStep program k)
          (execution.atTime k) hsend)
      _ = GroupedExecution.ownedValues placement (execution.atTime (k + 1)) :=
        congrArg (GroupedExecution.ownedValues placement) hnext

noncomputable def groupedRawProgram (program : Program (Fin n) View State Message Output T)
    (placement : Fin n → Fin N × Fin s) (hs : 0 < s)
    (layers : List (SortingProtocol.Layer (N * s))) :
    Program (Fin N) (GroupedExecution.Owned (Fin n) View)
      (PrefixState n N s State Message hs layers T) (Payload n N s Message)
      (GroupedExecution.Owned (Fin n) Output) (accumulatedRounds n Message hs layers T) where
  init host input := (prefixProgram program placement hs layers T).init host
    (GroupedExecution.initialStates program placement host input)
  send := (prefixProgram program placement hs layers T).send
  step := (prefixProgram program placement hs layers T).step
  finish host state v := ((prefixProgram program placement hs layers T).finish host state v).map (program.finish v)

theorem groupedRaw_exists (program : Program (Fin n) View State Message Output T)
    (placement : Fin n → Fin N × Fin s) (hplacement : Function.Injective placement) (hs : 0 < s)
    (layers : List (SortingProtocol.Layer (N * s)))
    (hsorts : SortingProtocol.Sorts
      (OnlineProtocol.recordKey (n := N) (Label := Fin n) (Value := Fin n × Message)) layers)
    {views : Fin n → View} (execution : program.Execution views) :
    ∃ physical : (groupedRawProgram program placement hs layers).Execution
        (GroupedExecution.ownedValues placement views),
      physical.output = GroupedExecution.ownedValues placement execution.output := by
  obtain ⟨stages, hfinal⟩ := prefix_exists program placement hplacement hs layers hsorts execution T le_rfl
  let physical : (groupedRawProgram program placement hs layers).Execution
      (GroupedExecution.ownedValues placement views) := {
    state := stages.state
    traffic := stages.traffic
    initial := fun host => by
      change stages.state 0 host = (prefixProgram program placement hs layers T).init host
        (GroupedExecution.initialStates program placement host (GroupedExecution.ownedValues placement views host))
      have hi : execution.atTime 0 = fun v => program.init v (views v) :=
        funext (fun v => execution.atTime_zero v)
      rw [stages.initial, GroupedExecution.initialStates_owned, hi]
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
  · simp [GroupedExecution.ownedValues, hh, execution.finish_atTime]
  · simp [GroupedExecution.ownedValues, hh]

/-- One uniform physical program, selected before the virtual inputs. Private
destinations are computed from local state and handled by online routing. -/
noncomputable def groupedProgram (program : Program (Fin n) View State Message Output T)
    (placement : Fin n → Fin N × Fin s) (hs : 0 < s)
    (layers : List (SortingProtocol.Layer (N * s))) :
    Program (Fin N) (GroupedExecution.Owned (Fin n) View)
      (PrefixState n N s State Message hs layers T) (Payload n N s Message)
      (GroupedExecution.Owned (Fin n) Output) (T * batchTime s layers.length) :=
  GroupedExecution.castProgram (accumulatedRounds_eq n Message hs layers T)
    (groupedRawProgram program placement hs layers)

/-- The actual arbitrary-adaptive simulation theorem. Its sole external
algorithmic premise is pure correctness of the given fixed sorting network.
Network load bounds, routing correctness, local state transitions and the
exact physical cost have all been derived in this development. -/
theorem exists_grouped_execution (program : Program (Fin n) View State Message Output T)
    (placement : Fin n → Fin N × Fin s) (hplacement : Function.Injective placement) (hs : 0 < s)
    (layers : List (SortingProtocol.Layer (N * s)))
    (hsorts : SortingProtocol.Sorts
      (OnlineProtocol.recordKey (n := N) (Label := Fin n) (Value := Fin n × Message)) layers)
    {views : Fin n → View} (execution : program.Execution views) :
    ∃ physical : (groupedProgram program placement hs layers).Execution
        (GroupedExecution.ownedValues placement views),
      physical.output = GroupedExecution.ownedValues placement execution.output := by
  obtain ⟨physical, hout⟩ := groupedRaw_exists program placement hplacement hs layers hsorts execution
  refine ⟨GroupedExecution.castExecution (accumulatedRounds_eq n Message hs layers T) physical, ?_⟩
  exact (GroupedExecution.castExecution_output (accumulatedRounds_eq n Message hs layers T) physical).trans hout

noncomputable def groupedExecution (program : Program (Fin n) View State Message Output T)
    (placement : Fin n → Fin N × Fin s) (hplacement : Function.Injective placement) (hs : 0 < s)
    (layers : List (SortingProtocol.Layer (N * s)))
    (hsorts : SortingProtocol.Sorts
      (OnlineProtocol.recordKey (n := N) (Label := Fin n) (Value := Fin n × Message)) layers)
    {views : Fin n → View} (execution : program.Execution views) :
    (groupedProgram program placement hs layers).Execution (GroupedExecution.ownedValues placement views) :=
  Classical.choose (exists_grouped_execution program placement hplacement hs layers hsorts execution)

theorem groupedExecution_output (program : Program (Fin n) View State Message Output T)
    (placement : Fin n → Fin N × Fin s) (hplacement : Function.Injective placement) (hs : 0 < s)
    (layers : List (SortingProtocol.Layer (N * s)))
    (hsorts : SortingProtocol.Sorts
      (OnlineProtocol.recordKey (n := N) (Label := Fin n) (Value := Fin n × Message)) layers)
    {views : Fin n → View} (execution : program.Execution views) :
    (groupedExecution program placement hplacement hs layers hsorts execution).output =
      GroupedExecution.ownedValues placement execution.output :=
  Classical.choose_spec (exists_grouped_execution program placement hplacement hs layers hsorts execution)

theorem groupedExecution_owned_output (program : Program (Fin n) View State Message Output T)
    (placement : Fin n → Fin N × Fin s) (hplacement : Function.Injective placement) (hs : 0 < s)
    (layers : List (SortingProtocol.Layer (N * s)))
    (hsorts : SortingProtocol.Sorts
      (OnlineProtocol.recordKey (n := N) (Label := Fin n) (Value := Fin n × Message)) layers)
    {views : Fin n → View} (execution : program.Execution views) (v : Fin n) :
    (groupedExecution program placement hplacement hs layers hsorts execution).output (placement v).1 v =
      some (execution.output v) := by
  rw [groupedExecution_output]
  simp [GroupedExecution.ownedValues]

theorem groupedExecution_unowned_output (program : Program (Fin n) View State Message Output T)
    (placement : Fin n → Fin N × Fin s) (hplacement : Function.Injective placement) (hs : 0 < s)
    (layers : List (SortingProtocol.Layer (N * s)))
    (hsorts : SortingProtocol.Sorts
      (OnlineProtocol.recordKey (n := N) (Label := Fin n) (Value := Fin n × Message)) layers)
    {views : Fin n → View} (execution : program.Execution views) (host : Fin N) (v : Fin n)
    (h : (placement v).1 ≠ host) :
    (groupedExecution program placement hplacement hs layers hsorts execution).output host v = none := by
  rw [groupedExecution_output]
  simp [GroupedExecution.ownedValues, h]

theorem batchTime_le (s length : ℕ) : batchTime s length ≤ 5 * s * (length + 1) := by
  have h := Nat.mul_le_mul_left s (show 1 ≤ length + 1 by omega)
  rw [batchTime_eq]
  nlinarith only [h]

/-- The logarithmic factor comes only from the depth of the supplied pure
sorting network. This bound is on the actual constructed program's count. -/
theorem grouped_rounds_le (T s length : ℕ) :
    T * batchTime s length ≤ 5 * T * s * (length + 1) := by
  have h := Nat.mul_le_mul_left T (batchTime_le s length)
  convert h using 1
  ac_rfl

theorem payload_card [Fintype Message] :
    Fintype.card (Payload n N s Message) =
      N * s * (1 + n * (N * (n * Fintype.card Message))) + n * (n * Fintype.card Message) := by
  simp only [Payload, OnlineRedistribution.payload_card, Fintype.card_prod, Fintype.card_fin]

/-- Every sorting position, destination, virtual sender and virtual receiver
is included in the word budget. Neither private labels nor silence are free. -/
theorem payload_card_le [Fintype Message] {c : ℕ}
    (hn : 1 < n) (hN : N ≤ n) (hs : s ≤ n) (hmessage : Fintype.card Message ≤ n ^ c) :
    Fintype.card (Payload n N s Message) ≤ n ^ (c + 7) := by
  have hnpos : 0 < n := by omega
  have hn2 : 2 ≤ n := by omega
  have hslots : N * s ≤ n ^ 2 := by simpa only [pow_two] using Nat.mul_le_mul hN hs
  have hvalue : n * Fintype.card Message ≤ n ^ (c + 1) := by
    calc
      _ ≤ n * n ^ c := Nat.mul_le_mul_left n hmessage
      _ = _ := by simp only [pow_succ']
  have hrecord : n * (N * (n * Fintype.card Message)) ≤ n ^ (c + 3) := by
    calc
      _ ≤ n * (n * n ^ (c + 1)) := Nat.mul_le_mul_left n (Nat.mul_le_mul hN hvalue)
      _ = _ := by simp only [← pow_succ']
  have hone : 1 ≤ n ^ (c + 3) := by
    simpa only [pow_zero] using Nat.pow_le_pow_right hnpos (show 0 ≤ c + 3 by omega)
  have hoption : 1 + n * (N * (n * Fintype.card Message)) ≤ n ^ (c + 4) := by
    calc
      _ ≤ 2 * n ^ (c + 3) := by omega
      _ ≤ n * n ^ (c + 3) := Nat.mul_le_mul_right _ hn2
      _ = _ := by simp only [← pow_succ']
  have hsort : N * s * (1 + n * (N * (n * Fintype.card Message))) ≤ n ^ (c + 6) := by
    calc
      _ ≤ n ^ 2 * n ^ (c + 4) := Nat.mul_le_mul hslots hoption
      _ = _ := by simp only [← pow_add]; congr 1; omega
  have hdelivery : n * (n * Fintype.card Message) ≤ n ^ (c + 6) := by
    have hsmall : n * (n * Fintype.card Message) ≤ n ^ (c + 2) := by
      calc
        _ ≤ n * n ^ (c + 1) := Nat.mul_le_mul_left n hvalue
        _ = _ := by simp only [← pow_succ']
    exact hsmall.trans (Nat.pow_le_pow_right hnpos (by omega))
  rw [payload_card]
  calc
    _ ≤ 2 * n ^ (c + 6) := by omega
    _ ≤ n * n ^ (c + 6) := Nat.mul_le_mul_right _ hn2
    _ = _ := by simp only [← pow_succ']

/-- In the rectangular-to-square compression, n <= N^3 turns the original
word bound into a polynomial bound in the physical processor count itself. -/
theorem payload_card_le_physical [Fintype Message] {c : ℕ}
    (hn : 1 < n) (hN : N ≤ n) (hs : s ≤ n) (hscale : n ≤ N ^ 3)
    (hmessage : Fintype.card Message ≤ n ^ c) :
    Fintype.card (Payload n N s Message) ≤ N ^ (3 * (c + 7)) := by
  apply (payload_card_le hn hN hs hmessage).trans
  calc
    n ^ (c + 7) ≤ (N ^ 3) ^ (c + 7) := Nat.pow_le_pow_left hscale _
    _ = _ := by rw [← pow_mul]

end RectangularMM.OnlineGroupedExecution
