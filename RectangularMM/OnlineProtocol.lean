module
public import RectangularMM.Network
public import RectangularMM.OnlineRouting

@[expose] public section

/-!
# A local program for delivery after sorting

The same program runs on every post-sort input. It reads only the current
node's array slot, sends that value to its locally stored destination, and
collects incoming or local values in a separate buffer. Global sortedness and
load bounds are used to prove execution legality, never as private data in
the program code. A sorting permutation is not an argument to the program.
-/

namespace RectangularMM.OnlineProtocol

abbrev Record (n : ℕ) (Label Value : Type*) := Label × Fin n × Value
abbrev View (n b : ℕ) (Label Value : Type*) := Fin b → Option (Record n Label Value)
abbrev State (n b : ℕ) (Label Value : Type*) :=
  View n b Label Value × Finset (Label × Value)

def position {n b : ℕ} (_hb : 0 < b) (node : Fin n) (slot : Fin b) : Fin (n * b) :=
  ⟨b * node.val + slot.val, by
    have h := Nat.mul_le_mul_left b (Nat.succ_le_of_lt node.isLt)
    have h' : b * node.val + b ≤ n * b := by
      simpa only [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one, Nat.mul_comm b n] using h
    have := slot.isLt
    omega⟩

@[simp] theorem position_owner {n b : ℕ} (hb : 0 < b)
    (node : Fin n) (slot : Fin b) :
    OnlineRouting.blockOwner hb (position hb node slot) = node := by
  apply Fin.ext
  change (b * node.val + slot.val) / b = node.val
  rw [Nat.mul_add_div hb, Nat.div_eq_of_lt slot.isLt, Nat.add_zero]

@[simp] theorem position_time {n b : ℕ} (hb : 0 < b)
    (node : Fin n) (slot : Fin b) :
    OnlineRouting.deliveryTime hb (position hb node slot) = slot := by
  apply Fin.ext
  simp [OnlineRouting.deliveryTime, position, Nat.add_mod, Nat.mod_eq_of_lt slot.isLt]

def flattened {n b : ℕ} {Label Value : Type*} (hb : 0 < b)
    (views : Fin n → View n b Label Value) (r : Fin (n * b)) :=
  views (OnlineRouting.blockOwner hb r) (OnlineRouting.deliveryTime hb r)

@[simp] theorem flattened_position {n b : ℕ} {Label Value : Type*} (hb : 0 < b)
    (views : Fin n → View n b Label Value) (node : Fin n) (slot : Fin b) :
    flattened hb views (position hb node slot) = views node slot := by
  simp only [flattened, position_owner, position_time]

def destinationKey {n b : ℕ} {Label Value : Type*} (hb : 0 < b)
    (views : Fin n → View n b Label Value) (r : Fin (n * b)) : Fin (n + 1) :=
  match flattened hb views r with
  | none => Fin.last n
  | some record => record.2.1.castSucc

abbrev Occurrence {n b : ℕ} {Label Value : Type*} (hb : 0 < b)
    (views : Fin n → View n b Label Value) :=
  OnlineRouting.RealPosition (destinationKey hb views)

theorem occurrence_isSome {n b : ℕ} {Label Value : Type*} (hb : 0 < b)
    (views : Fin n → View n b Label Value) (p : Occurrence hb views) :
    (flattened hb views p.val).isSome = true := by
  cases h : flattened hb views p.val with
  | none =>
      have hfalse : False := by simpa only [destinationKey, h, Fin.val_last, lt_self_iff_false] using p.property
      exact hfalse.elim
  | some record => simp only [Option.isSome_some]

def recordOf {n b : ℕ} {Label Value : Type*} (hb : 0 < b)
    (views : Fin n → View n b Label Value) (p : Occurrence hb views) : Record n Label Value :=
  (flattened hb views p.val).get (occurrence_isSome hb views p)

theorem recordOf_spec {n b : ℕ} {Label Value : Type*} (hb : 0 < b)
    (views : Fin n → View n b Label Value) (p : Occurrence hb views) :
    flattened hb views p.val = some (recordOf hb views p) :=
  (Option.some_get (occurrence_isSome hb views p)).symm

theorem recordOf_destination {n b : ℕ} {Label Value : Type*} (hb : 0 < b)
    (views : Fin n → View n b Label Value) (p : Occurrence hb views) :
    OnlineRouting.destination (destinationKey hb views) p = (recordOf hb views p).2.1 := by
  apply Fin.ext
  change (destinationKey hb views p.val).val = (recordOf hb views p).2.1.val
  simp only [destinationKey, recordOf_spec, Fin.val_castSucc]

def packetData {n b : ℕ} {Label Value : Type*} (hb : 0 < b)
    (views : Fin n → View n b Label Value) (p : Occurrence hb views) : Label × Value :=
  ((recordOf hb views p).1, (recordOf hb views p).2.2)

/-- A real local slot corresponds to an actual labelled global occurrence. -/
theorem exists_occurrence_of_local_record {n b : ℕ} {Label Value : Type*}
    (hb : 0 < b) (views : Fin n → View n b Label Value)
    (node : Fin n) (slot : Fin b) (record : Record n Label Value)
    (hrecord : views node slot = some record) :
    ∃ p : Occurrence hb views,
      OnlineRouting.blockOwner hb p.val = node ∧
      OnlineRouting.deliveryTime hb p.val = slot ∧ recordOf hb views p = record := by
  have hflat : flattened hb views (position hb node slot) = some record := by
    rw [flattened_position]
    exact hrecord
  have hreal : (destinationKey hb views (position hb node slot)).val < n := by
    simpa only [destinationKey, hflat, Fin.val_castSucc] using record.2.1.isLt
  let p : Occurrence hb views := ⟨position hb node slot, hreal⟩
  refine ⟨p, position_owner hb node slot, position_time hb node slot, ?_⟩
  exact Option.some.inj ((recordOf_spec hb views p).symm.trans hflat)

def mapMessagePayload {Node A B : Type*} (f : A → B) : Option (Node × A) → Option (Node × B) :=
  Option.map (fun message => (message.1, f message.2))

theorem mapMessagePayload_eq_some_iff {Node A B : Type*} (f : A → B)
    (message : Option (Node × A)) (node : Node) (value : B) :
    mapMessagePayload f message = some (node, value) ↔
      ∃ a, message = some (node, a) ∧ f a = value := by
  cases message with
  | none => simp [mapMessagePayload]
  | some message =>
      rcases message with ⟨sender, a⟩
      simp [mapMessagePayload]

/-- Changing the payload representation preserves exact message delivery.
Endpoint names are retained. Injectivity is unnecessary for this fact. -/
def mapRoundPayload {Node A B : Type*}
    (round : CanonicalDND.LegalRound Node A) (f : A → B) :
    CanonicalDND.LegalRound Node B where
  outgoing node := mapMessagePayload f (round.outgoing node)
  incoming node := mapMessagePayload f (round.incoming node)
  delivered sender receiver value := by
    simp only [mapMessagePayload_eq_some_iff]
    constructor
    · rintro ⟨a, ha, hv⟩
      exact ⟨a, (round.delivered sender receiver a).mp ha, hv⟩
    · rintro ⟨a, ha, hv⟩
      exact ⟨a, (round.delivered sender receiver a).mpr ha, hv⟩

def localValues {n : ℕ} {Label Value : Type*}
    (node : Fin n) : Option (Record n Label Value) → Finset (Label × Value)
  | none => ∅
  | some record => if record.2.1 = node then { (record.1, record.2.2) } else ∅

def incomingValues {n : ℕ} {Label Value : Type*} :
    Option (Fin n × (Label × Value)) → Finset (Label × Value)
  | none => ∅
  | some message => { message.2 }


def sendValue {n : ℕ} {Label Value : Type*}
    (node : Fin n) : Option (Record n Label Value) → Option (Fin n × (Label × Value))
  | none => none
  | some record =>
      if record.2.1 = node then none else some (record.2.1, (record.1, record.2.2))

theorem sendValue_eq_some_iff {n : ℕ} {Label Value : Type*}
    (node : Fin n) (input : Option (Record n Label Value))
    (receiver : Fin n) (data : Label × Value) :
    sendValue node input = some (receiver, data) ↔
      ∃ record, input = some record ∧ record.2.1 ≠ node ∧
        record.2.1 = receiver ∧ (record.1, record.2.2) = data := by
  cases input with
  | none => simp [sendValue]
  | some record =>
      by_cases h : record.2.1 = node <;> simp [sendValue, h]

/-- The post-sort delivery code is independent of global views, sorting
permutations, and sortedness proofs. It sees only its own slot and observation. -/
noncomputable def program (n b : ℕ) (Label Value : Type*) :
    Network.Program (Fin n) (View n b Label Value) (State n b Label Value)
      (Label × Value) (Finset (Label × Value)) b := by
  classical
  exact
    { init _node view := (view, ∅)
      send time node state := sendValue node (state.1 time)
      step time node state incoming :=
        (state.1, (state.2 ∪ localValues node (state.1 time)) ∪ incomingValues incoming)
      finish _node state := state.2 }

section Execution

variable {n b : ℕ} {Label Value : Type*}
noncomputable local instance : DecidableEq (Label × Value) := Classical.decEq _
variable (hb : 0 < b) (views : Fin n → View n b Label Value)
variable (hsorted : Monotone (destinationKey hb views))
variable (hload : ∀ v : Fin n,
  (Finset.univ.filter (fun r => destinationKey hb views r = v.castSucc)).card ≤ b)

noncomputable def traffic (t : Fin b) : CanonicalDND.LegalRound (Fin n) (Label × Value) :=
  mapRoundPayload
    (OnlineRouting.sortedDeliveryRound hb (destinationKey hb views) hsorted hload
      (packetData hb views) t) Prod.snd

theorem traffic_incoming_iff (t : Fin b) (sender receiver : Fin n) (data : Label × Value) :
    (traffic hb views hsorted hload t).incoming receiver = some (sender, data) ↔
      ∃ p : Occurrence hb views,
        OnlineRouting.deliveryTime hb p.val = t ∧
        OnlineRouting.destination (destinationKey hb views) p = receiver ∧
        OnlineRouting.blockOwner hb p.val = sender ∧
        OnlineRouting.blockOwner hb p.val ≠ OnlineRouting.destination (destinationKey hb views) p ∧
        packetData hb views p = data := by
  change mapMessagePayload Prod.snd _ = some (sender, data) ↔ _
  rw [mapMessagePayload_eq_some_iff]
  constructor
  · rintro ⟨⟨p, v⟩, hi, hv⟩
    have h := (OnlineRouting.sorted_incoming_iff hb (destinationKey hb views)
      hsorted hload (packetData hb views) t sender receiver p v).mp hi
    exact ⟨p, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.trans hv⟩
  · rintro ⟨p, ht, hd, hs, hr, hv⟩
    exact ⟨(p, packetData hb views p),
      (OnlineRouting.sorted_incoming_iff hb (destinationKey hb views)
        hsorted hload (packetData hb views) t sender receiver p _).mpr
        ⟨ht, hd, hs, hr, rfl⟩, hv⟩

theorem traffic_outgoing_iff (t : Fin b) (sender receiver : Fin n) (data : Label × Value) :
    (traffic hb views hsorted hload t).outgoing sender = some (receiver, data) ↔
      ∃ p : Occurrence hb views,
        OnlineRouting.deliveryTime hb p.val = t ∧
        OnlineRouting.blockOwner hb p.val = sender ∧
        OnlineRouting.destination (destinationKey hb views) p = receiver ∧
        OnlineRouting.blockOwner hb p.val ≠ OnlineRouting.destination (destinationKey hb views) p ∧
        packetData hb views p = data := by
  change mapMessagePayload Prod.snd _ = some (receiver, data) ↔ _
  rw [mapMessagePayload_eq_some_iff]
  constructor
  · rintro ⟨⟨p, v⟩, ho, hv⟩
    have h := (OnlineRouting.sorted_outgoing_iff hb (destinationKey hb views)
      hsorted hload (packetData hb views) t sender receiver p v).mp ho
    exact ⟨p, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.trans hv⟩
  · rintro ⟨p, ht, hs, hd, hr, hv⟩
    exact ⟨(p, packetData hb views p),
      (OnlineRouting.sorted_outgoing_iff hb (destinationKey hb views)
        hsorted hload (packetData hb views) t sender receiver p _).mpr
        ⟨ht, hs, hd, hr, rfl⟩, hv⟩

theorem traffic_outgoing_local (t : Fin b) (node : Fin n) :
    (traffic hb views hsorted hload t).outgoing node = sendValue node (views node t) := by
  apply Option.ext
  rintro ⟨receiver, data⟩
  rw [traffic_outgoing_iff, sendValue_eq_some_iff]
  constructor
  · rintro ⟨p, ht, hs, hd, hr, hv⟩
    have hrecord : views node t = some (recordOf hb views p) := by
      have h := recordOf_spec hb views p
      simpa only [flattened, ht, hs] using h
    have hdest := recordOf_destination hb views p
    refine ⟨recordOf hb views p, hrecord, ?_, hdest.symm.trans hd, hv⟩
    intro heq
    exact hr (hs.trans (heq.symm.trans hdest.symm))
  · rintro ⟨record, hrecord, hremote, hd, hv⟩
    obtain ⟨p, hs, ht, hp⟩ := exists_occurrence_of_local_record hb views node t record hrecord
    have hdest : OnlineRouting.destination (destinationKey hb views) p = record.2.1 := by
      rw [recordOf_destination, hp]
    refine ⟨p, ht, hs, hdest.trans hd, ?_, ?_⟩
    · simpa only [hs, hdest] using hremote.symm
    · simpa only [packetData, hp] using hv

theorem traffic_no_self_send (t : Fin b) :
    ∀ node data, (traffic hb views hsorted hload t).outgoing node ≠ some (node, data) := by
  intro node data h
  obtain ⟨p, _ht, hs, hd, hr, _hv⟩ := (traffic_outgoing_iff hb views hsorted hload t node node data).mp h
  exact hr (hs.trans hd.symm)

noncomputable def receivedPrefix (r : ℕ) (node : Fin n) : Finset (Label × Value) := by
  classical
  exact (Finset.univ.filter (fun p : Occurrence hb views =>
    (OnlineRouting.deliveryTime hb p.val).val < r ∧
      OnlineRouting.destination (destinationKey hb views) p = node)).image (packetData hb views)

noncomputable def currentValues (t : Fin b) (node : Fin n) : Finset (Label × Value) := by
  classical
  exact (Finset.univ.filter (fun p : Occurrence hb views =>
    OnlineRouting.deliveryTime hb p.val = t ∧
      OnlineRouting.destination (destinationKey hb views) p = node)).image (packetData hb views)

theorem receivedPrefix_mem (r : ℕ) (node : Fin n) (data : Label × Value) :
    data ∈ receivedPrefix hb views r node ↔
      ∃ p : Occurrence hb views, (OnlineRouting.deliveryTime hb p.val).val < r ∧
        OnlineRouting.destination (destinationKey hb views) p = node ∧ packetData hb views p = data := by
  classical
  simp [receivedPrefix, and_assoc]

theorem currentValues_mem (t : Fin b) (node : Fin n) (data : Label × Value) :
    data ∈ currentValues hb views t node ↔
      ∃ p : Occurrence hb views, OnlineRouting.deliveryTime hb p.val = t ∧
        OnlineRouting.destination (destinationKey hb views) p = node ∧ packetData hb views p = data := by
  classical
  simp [currentValues, and_assoc]

theorem receivedPrefix_succ (t : Fin b) (node : Fin n) :
    receivedPrefix hb views (t.val + 1) node =
      receivedPrefix hb views t.val node ∪ currentValues hb views t node := by
  classical
  ext data
  rw [receivedPrefix_mem, Finset.mem_union, receivedPrefix_mem, currentValues_mem]
  constructor
  · rintro ⟨p, hlt, hd, hv⟩
    by_cases ht : OnlineRouting.deliveryTime hb p.val = t
    · exact Or.inr ⟨p, ht, hd, hv⟩
    · apply Or.inl
      refine ⟨p, ?_, hd, hv⟩
      have hne : (OnlineRouting.deliveryTime hb p.val).val ≠ t.val := fun h => ht (Fin.ext h)
      omega
  · rintro (⟨p, hlt, hd, hv⟩ | ⟨p, ht, hd, hv⟩)
    · exact ⟨p, by omega, hd, hv⟩
    · exact ⟨p, by rw [ht]; exact Nat.lt_succ_self _, hd, hv⟩

theorem localValues_mem (t : Fin b) (node : Fin n) (data : Label × Value) :
    data ∈ localValues node (views node t) ↔
      ∃ p : Occurrence hb views, OnlineRouting.deliveryTime hb p.val = t ∧
        OnlineRouting.destination (destinationKey hb views) p = node ∧
        OnlineRouting.blockOwner hb p.val = node ∧ packetData hb views p = data := by
  classical
  have hraw : data ∈ localValues node (views node t) ↔
      ∃ record, views node t = some record ∧ record.2.1 = node ∧
        (record.1, record.2.2) = data := by
    cases h : views node t with
    | none => simp [localValues]
    | some record =>
        by_cases hd : record.2.1 = node
        · simp [localValues, hd, eq_comm]
        · have hd' : node ≠ record.2.1 := Ne.symm hd
          simp [localValues, hd, hd', eq_comm]
  rw [hraw]
  constructor
  · rintro ⟨record, hrecord, hd, hv⟩
    obtain ⟨p, hs, ht, hp⟩ := exists_occurrence_of_local_record hb views node t record hrecord
    refine ⟨p, ht, ?_, hs, ?_⟩
    · rw [recordOf_destination, hp]
      exact hd
    · simpa only [packetData, hp] using hv
  · rintro ⟨p, ht, hd, hs, hv⟩
    refine ⟨recordOf hb views p, ?_, (recordOf_destination hb views p).symm.trans hd, hv⟩
    have h := recordOf_spec hb views p
    simpa only [flattened, ht, hs] using h

theorem incomingValues_mem (t : Fin b) (node : Fin n) (data : Label × Value) :
    data ∈ incomingValues ((traffic hb views hsorted hload t).incoming node) ↔
      ∃ p : Occurrence hb views, OnlineRouting.deliveryTime hb p.val = t ∧
        OnlineRouting.destination (destinationKey hb views) p = node ∧
        OnlineRouting.blockOwner hb p.val ≠ OnlineRouting.destination (destinationKey hb views) p ∧
        packetData hb views p = data := by
  classical
  have hraw : data ∈ incomingValues ((traffic hb views hsorted hload t).incoming node) ↔
      ∃ sender, (traffic hb views hsorted hload t).incoming node = some (sender, data) := by
    cases h : (traffic hb views hsorted hload t).incoming node with
    | none => simp [incomingValues]
    | some message =>
        rcases message with ⟨sender, value⟩
        simp [incomingValues, eq_comm]
  rw [hraw]
  constructor
  · rintro ⟨sender, hi⟩
    obtain ⟨p, ht, hd, _hs, hr, hv⟩ := (traffic_incoming_iff hb views hsorted hload t sender node data).mp hi
    exact ⟨p, ht, hd, hr, hv⟩
  · rintro ⟨p, ht, hd, hr, hv⟩
    exact ⟨OnlineRouting.blockOwner hb p.val,
      (traffic_incoming_iff hb views hsorted hload t _ node data).mpr
        ⟨p, ht, hd, rfl, hr, hv⟩⟩

theorem currentValues_eq (t : Fin b) (node : Fin n) :
    currentValues hb views t node =
      localValues node (views node t) ∪ incomingValues ((traffic hb views hsorted hload t).incoming node) := by
  classical
  ext data
  rw [currentValues_mem, Finset.mem_union, localValues_mem hb views,
    incomingValues_mem hb views hsorted hload]
  constructor
  · rintro ⟨p, ht, hd, hv⟩
    by_cases hs : OnlineRouting.blockOwner hb p.val = node
    · exact Or.inl ⟨p, ht, hd, hs, hv⟩
    · exact Or.inr ⟨p, ht, hd, by simpa only [hd] using hs, hv⟩
  · rintro (⟨p, ht, hd, _hs, hv⟩ | ⟨p, ht, hd, _hr, hv⟩)
    · exact ⟨p, ht, hd, hv⟩
    · exact ⟨p, ht, hd, hv⟩

/-- Construct the actual execution of the same local program on every sorted
input with bounded destination loads. Its code has no private global input. -/
noncomputable def execution : (program n b Label Value).Execution views where
  state t node := (views node, receivedPrefix hb views t.val node)
  traffic := traffic hb views hsorted hload
  initial node := by
    simp [program, receivedPrefix]
  outgoing t node := traffic_outgoing_local hb views hsorted hload t node
  noSelfSend := traffic_no_self_send hb views hsorted hload
  transition t node := by
    classical
    apply Prod.ext
    · rfl
    · simp only [program, Fin.val_succ, Fin.val_castSucc]
      rw [receivedPrefix_succ, currentValues_eq hb views hsorted hload]
      ext data
      simp only [Finset.mem_union, or_assoc]

/-- The exact set of labelled original values destined for this node. -/
noncomputable def destinationValues (node : Fin n) : Finset (Label × Value) := by
  classical
  exact (Finset.univ.filter (fun p : Occurrence hb views =>
    OnlineRouting.destination (destinationKey hb views) p = node)).image (packetData hb views)

/-- No values are fabricated or lost: the actual execution ends with precisely
the labelled input occurrences assigned to each destination. -/
theorem output_exact (node : Fin n) :
    (execution hb views hsorted hload).output node = destinationValues hb views node := by
  classical
  ext data
  change data ∈ receivedPrefix hb views b node ↔ data ∈ destinationValues hb views node
  rw [receivedPrefix_mem]
  simp only [destinationValues, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, _ht, hd, hv⟩
    exact ⟨p, hd, hv⟩
  · rintro ⟨p, hd, hv⟩
    exact ⟨p, (OnlineRouting.deliveryTime hb p.val).isLt, hd, hv⟩

theorem packet_available (p : Occurrence hb views) :
    packetData hb views p ∈
      (execution hb views hsorted hload).output (OnlineRouting.destination (destinationKey hb views) p) := by
  classical
  rw [output_exact]
  exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩

/-- Distinct occurrence labels make the final set count exactly every input
occurrence, even when numerical payload values coincide. -/
theorem output_card (node : Fin n)
    (hlabels : Function.Injective (fun p : Occurrence hb views => (recordOf hb views p).1)) :
    ((execution hb views hsorted hload).output node).card =
      (Finset.univ.filter (fun p : Occurrence hb views =>
        OnlineRouting.destination (destinationKey hb views) p = node)).card := by
  classical
  rw [output_exact]
  apply Finset.card_image_of_injective
  intro p q hpq
  exact hlabels (congrArg (fun data : Label × Value => data.1) hpq)


/-- Unique labels preserve the number of original occurrences in each
destination set; this statement does not require the input to be sorted. -/
theorem destinationValues_card (node : Fin n)
    (hlabels : Function.Injective (fun p : Occurrence hb views => (recordOf hb views p).1)) :
    (destinationValues hb views node).card =
      (Finset.univ.filter (fun p : Occurrence hb views =>
        OnlineRouting.destination (destinationKey hb views) p = node)).card := by
  classical
  apply Finset.card_image_of_injective
  intro p q hpq
  exact hlabels (congrArg (fun data : Label × Value => data.1) hpq)

end Execution

/-- Fixed block and local-slot coordinates reconstruct the original wire. -/
theorem position_reconstruct {n b : ℕ} (hb : 0 < b) (r : Fin (n * b)) :
    position hb (OnlineRouting.blockOwner hb r) (OnlineRouting.deliveryTime hb r) = r := by
  apply Fin.ext
  change b * (r.val / b) + r.val % b = r.val
  have h := Nat.mod_add_div r.val b
  omega

def recordKey {n : ℕ} {Label Value : Type*} : Option (Record n Label Value) → Fin (n + 1)
  | none => Fin.last n
  | some record => record.2.1.castSucc

theorem destinationKey_eq_recordKey {n b : ℕ} {Label Value : Type*}
    (hb : 0 < b) (views : Fin n → View n b Label Value) (r : Fin (n * b)) :
    destinationKey hb views r = recordKey (flattened hb views r) := rfl

/-- The expected destination set refers directly to original array records,
without any sorting or execution premise. -/
theorem destinationValues_mem_iff {n b : ℕ} {Label Value : Type*}
    (hb : 0 < b) (views : Fin n → View n b Label Value)
    (node : Fin n) (data : Label × Value) :
    data ∈ destinationValues hb views node ↔
      ∃ r : Fin (n * b), flattened hb views r = some (data.1, node, data.2) := by
  classical
  constructor
  · intro h
    have hm : ∃ p : Occurrence hb views,
        OnlineRouting.destination (destinationKey hb views) p = node ∧ packetData hb views p = data := by
      simpa only [destinationValues, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and] using h
    obtain ⟨p, hd, hv⟩ := hm
    have hl := congrArg (fun x : Label × Value => x.1) hv
    have hval := congrArg (fun x : Label × Value => x.2) hv
    refine ⟨p.val, (recordOf_spec hb views p).trans ?_⟩
    apply congrArg some
    exact Prod.ext hl (Prod.ext ((recordOf_destination hb views p).symm.trans hd) hval)
  · rintro ⟨r, hr⟩
    have hreal : (destinationKey hb views r).val < n := by
      simpa only [destinationKey, hr, Fin.val_castSucc] using node.isLt
    let p : Occurrence hb views := ⟨r, hreal⟩
    have hp : recordOf hb views p = (data.1, node, data.2) :=
      Option.some.inj ((recordOf_spec hb views p).symm.trans hr)
    simp only [destinationValues, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨p, ?_, ?_⟩
    · rw [recordOf_destination, hp]
    · simp only [packetData, hp, Prod.mk.eta]

/-- Sorting preserves the required destination contents because it permutes
complete labelled records, not just their destination keys. -/
theorem destinationValues_eq_of_permutation {n b : ℕ} {Label Value : Type*}
    (hb : 0 < b) (before after : Fin n → View n b Label Value)
    (perm : Equiv.Perm (Fin (n * b)))
    (hperm : ∀ r, flattened hb after r = flattened hb before (perm r))
    (node : Fin n) :
    destinationValues hb after node = destinationValues hb before node := by
  classical
  ext data
  rw [destinationValues_mem_iff, destinationValues_mem_iff]
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨perm r, (hperm r).symm.trans hr⟩
  · rintro ⟨r, hr⟩
    refine ⟨perm.symm r, ?_⟩
    rw [hperm, perm.apply_symm_apply]
    exact hr

theorem load_of_permutation {n b : ℕ} {Label Value : Type*}
    (hb : 0 < b) (before after : Fin n → View n b Label Value)
    (perm : Equiv.Perm (Fin (n * b)))
    (hperm : ∀ r, flattened hb after r = flattened hb before (perm r))
    (hload : ∀ node : Fin n,
      (Finset.univ.filter (fun r => destinationKey hb before r = node.castSucc)).card ≤ b) :
    ∀ node : Fin n,
      (Finset.univ.filter (fun r => destinationKey hb after r = node.castSucc)).card ≤ b := by
  have hkey : destinationKey hb after = fun r => destinationKey hb before (perm r) := by
    funext r
    simp only [destinationKey_eq_recordKey, hperm]
  intro node
  rw [hkey, OnlineRouting.reindexed_fiber_card]
  exact hload node

end RectangularMM.OnlineProtocol
