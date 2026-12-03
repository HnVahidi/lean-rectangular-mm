module
public import RectangularMM.SortingProtocol
public import RectangularMM.PayloadEncoding

@[expose] public section

/-!
# Sorting followed by an actual online redistribution program

The only sorting prerequisite is correctness of a fixed comparator network.
The network is simulated by SortingProtocol, then the same local delivery code
runs on its actual local outputs. The program never receives a private global
permutation. That permutation appears only in the record-preservation proof.
-/

namespace RectangularMM.OnlineRedistribution

abbrev Word (n : ℕ) (Label Value : Type*) :=
  Option (OnlineProtocol.Record n Label Value)
abbrev SortPayload (n b : ℕ) (Label Value : Type*) :=
  Fin (n * b) × Word n Label Value
abbrev Payload (n b : ℕ) (Label Value : Type*) :=
  SortPayload n b Label Value ⊕ (Label × Value)

def decodeSort {n b : ℕ} {Label Value : Type*} :
    Payload n b Label Value → Option (SortPayload n b Label Value)
  | .inl value => some value
  | .inr _ => none

def decodeDelivery {n b : ℕ} {Label Value : Type*} :
    Payload n b Label Value → Option (Label × Value)
  | .inl _ => none
  | .inr value => some value

@[simp] theorem decodeSort_inl {n b : ℕ} {Label Value : Type*}
    (value : SortPayload n b Label Value) : decodeSort (Sum.inl value) = some value := rfl

@[simp] theorem decodeDelivery_inr {n b : ℕ} {Label Value : Type*}
    (value : Label × Value) : decodeDelivery (n := n) (b := b) (Sum.inr value) = some value := rfl

def sortInput {n b : ℕ} {Label Value : Type*} (hb : 0 < b)
    (node : Fin n) (view : OnlineProtocol.View n b Label Value) :
    SortingProtocol.Store n b (Word n Label Value) :=
  fun r => if OnlineRouting.blockOwner hb r = node
    then some (view (OnlineRouting.deliveryTime hb r)) else none

def sortOutput {n b : ℕ} {Label Value : Type*} (hb : 0 < b)
    (node : Fin n) (lookup : SortingProtocol.Store n b (Word n Label Value)) :
    OnlineProtocol.View n b Label Value :=
  fun slot => (lookup (OnlineProtocol.position hb node slot)).getD none

theorem sortInput_eq {n b : ℕ} {Label Value : Type*} (hb : 0 < b)
    (views : Fin n → OnlineProtocol.View n b Label Value) (node : Fin n) :
    sortInput hb node (views node) =
      ScheduledProtocol.sourceView (OnlineRouting.blockOwner hb)
        (OnlineProtocol.flattened hb views) node := by
  funext r
  by_cases h : OnlineRouting.blockOwner hb r = node
  · simp [sortInput, ScheduledProtocol.sourceView, OnlineProtocol.flattened, h]
  · simp [sortInput, ScheduledProtocol.sourceView, h]

section Main

variable {n b : ℕ} {Label Value : Type*}
variable (hb : 0 < b) (layers : List (SortingProtocol.Layer (n * b)))

noncomputable def sortPhase :
    Network.Program (Fin n) (OnlineProtocol.View n b Label Value)
      (SortingProtocol.compiled hb (OnlineProtocol.recordKey (n := n) (Label := Label) (Value := Value)) layers).State
      (SortPayload n b Label Value) (OnlineProtocol.View n b Label Value)
      (SortingProtocol.compiled hb (OnlineProtocol.recordKey (n := n) (Label := Label) (Value := Value)) layers).rounds :=
  ((SortingProtocol.compiled hb OnlineProtocol.recordKey layers).program.mapView (sortInput hb)).mapOutput
    (sortOutput hb)

noncomputable def sortExecution (views : Fin n → OnlineProtocol.View n b Label Value) :
    (sortPhase hb layers).Execution views where
  state := (SortingProtocol.execution hb OnlineProtocol.recordKey layers
    (OnlineProtocol.flattened hb views)).state
  traffic := (SortingProtocol.execution hb OnlineProtocol.recordKey layers
    (OnlineProtocol.flattened hb views)).traffic
  initial node := by
    change (SortingProtocol.execution hb OnlineProtocol.recordKey layers
      (OnlineProtocol.flattened hb views)).state 0 node =
      (SortingProtocol.compiled hb OnlineProtocol.recordKey layers).program.init node (sortInput hb node (views node))
    rw [Network.Program.Execution.initial, sortInput_eq]
  outgoing := (SortingProtocol.execution hb OnlineProtocol.recordKey layers
    (OnlineProtocol.flattened hb views)).outgoing
  noSelfSend := (SortingProtocol.execution hb OnlineProtocol.recordKey layers
    (OnlineProtocol.flattened hb views)).noSelfSend
  transition := (SortingProtocol.execution hb OnlineProtocol.recordKey layers
    (OnlineProtocol.flattened hb views)).transition

theorem sortExecution_output (views : Fin n → OnlineProtocol.View n b Label Value)
    (node : Fin n) (slot : Fin b) :
    (sortExecution hb layers views).output node slot =
      SortingProtocol.evaluate OnlineProtocol.recordKey layers
        (OnlineProtocol.flattened hb views) (OnlineProtocol.position hb node slot) := by
  change sortOutput hb node ((SortingProtocol.execution hb OnlineProtocol.recordKey layers
    (OnlineProtocol.flattened hb views)).output node) slot = _
  rw [SortingProtocol.execution_output]
  simp [sortOutput, ScheduledProtocol.sourceView]

theorem flattened_sort_output (views : Fin n → OnlineProtocol.View n b Label Value) (r : Fin (n * b)) :
    OnlineProtocol.flattened hb (sortExecution hb layers views).output r =
      SortingProtocol.evaluate OnlineProtocol.recordKey layers (OnlineProtocol.flattened hb views) r := by
  unfold OnlineProtocol.flattened
  rw [sortExecution_output, OnlineProtocol.position_reconstruct]
  rfl

theorem sort_output_permutation (views : Fin n → OnlineProtocol.View n b Label Value) :
    ∃ perm : Equiv.Perm (Fin (n * b)), ∀ r,
      OnlineProtocol.flattened hb (sortExecution hb layers views).output r =
        OnlineProtocol.flattened hb views (perm r) := by
  obtain ⟨perm, hp⟩ := SortingProtocol.evaluate_permutation OnlineProtocol.recordKey layers
    (OnlineProtocol.flattened hb views)
  refine ⟨perm, ?_⟩
  intro r
  rw [flattened_sort_output, hp]
  rfl

theorem sort_output_sorted
    (hsorts : SortingProtocol.Sorts (OnlineProtocol.recordKey (n := n) (Label := Label) (Value := Value)) layers)
    (views : Fin n → OnlineProtocol.View n b Label Value) :
    Monotone (OnlineProtocol.destinationKey hb (sortExecution hb layers views).output) := by
  intro i j hij
  simp only [OnlineProtocol.destinationKey_eq_recordKey, flattened_sort_output]
  exact hsorts (OnlineProtocol.flattened hb views) hij

theorem sort_output_load
    (views : Fin n → OnlineProtocol.View n b Label Value)
    (hload : ∀ node : Fin n,
      (Finset.univ.filter (fun r => OnlineProtocol.destinationKey hb views r = node.castSucc)).card ≤ b) :
    ∀ node : Fin n,
      (Finset.univ.filter (fun r =>
        OnlineProtocol.destinationKey hb (sortExecution hb layers views).output r = node.castSucc)).card ≤ b := by
  obtain ⟨perm, hp⟩ := sort_output_permutation hb layers views
  exact OnlineProtocol.load_of_permutation hb views _ perm hp hload

theorem sort_output_destinations
    (views : Fin n → OnlineProtocol.View n b Label Value) (node : Fin n) :
    OnlineProtocol.destinationValues hb (sortExecution hb layers views).output node =
      OnlineProtocol.destinationValues hb views node := by
  obtain ⟨perm, hp⟩ := sort_output_permutation hb layers views
  exact OnlineProtocol.destinationValues_eq_of_permutation hb views _ perm hp node

noncomputable abbrev rounds :=
  (SortingProtocol.compiled hb (OnlineProtocol.recordKey (n := n) (Label := Label) (Value := Value)) layers).rounds + b

/-- One fixed local program, independent of private inputs and sorting choices,
runs the implemented sorting network and then the implemented online delivery. -/
noncomputable def program :
    Network.Program (Fin n) (OnlineProtocol.View n b Label Value)
      ((SortingProtocol.compiled hb (OnlineProtocol.recordKey (n := n) (Label := Label) (Value := Value)) layers).State ×
        OnlineProtocol.State n b Label Value)
      (Payload n b Label Value) (Finset (Label × Value))
      (rounds (Label := Label) (Value := Value) hb layers) :=
  ((sortPhase hb layers).mapPayload
    (Sum.inl : SortPayload n b Label Value → Payload n b Label Value) decodeSort).seq
    ((OnlineProtocol.program n b Label Value).mapPayload
      (Sum.inr : Label × Value → Payload n b Label Value) decodeDelivery)


noncomputable def taggedSortExecution (views : Fin n → OnlineProtocol.View n b Label Value) :
    ((sortPhase hb layers).mapPayload
      (Sum.inl : SortPayload n b Label Value → Payload n b Label Value) decodeSort).Execution views :=
  (sortExecution hb layers views).mapPayload
    (Sum.inl : SortPayload n b Label Value → Payload n b Label Value) decodeSort decodeSort_inl

theorem taggedSortExecution_output (views : Fin n → OnlineProtocol.View n b Label Value) :
    (taggedSortExecution hb layers views).output = (sortExecution hb layers views).output := by
  funext node
  rfl

theorem tagged_sort_order
    (hsorts : SortingProtocol.Sorts (OnlineProtocol.recordKey (n := n) (Label := Label) (Value := Value)) layers)
    (views : Fin n → OnlineProtocol.View n b Label Value) :
    Monotone (OnlineProtocol.destinationKey hb (taggedSortExecution hb layers views).output) := by
  rw [taggedSortExecution_output]
  exact sort_output_sorted hb layers hsorts views

theorem tagged_sort_load
    (views : Fin n → OnlineProtocol.View n b Label Value)
    (hload : ∀ node : Fin n,
      (Finset.univ.filter (fun r => OnlineProtocol.destinationKey hb views r = node.castSucc)).card ≤ b) :
    ∀ node : Fin n,
      (Finset.univ.filter (fun r =>
        OnlineProtocol.destinationKey hb (taggedSortExecution hb layers views).output r = node.castSucc)).card ≤ b := by
  rw [taggedSortExecution_output]
  exact sort_output_load hb layers views hload

/-- The sorting premise is only pure comparator-network correctness.
Destination loads are assumed on the original unsorted input. -/
noncomputable def execution
    (hsorts : SortingProtocol.Sorts (OnlineProtocol.recordKey (n := n) (Label := Label) (Value := Value)) layers)
    (views : Fin n → OnlineProtocol.View n b Label Value)
    (hload : ∀ node : Fin n,
      (Finset.univ.filter (fun r => OnlineProtocol.destinationKey hb views r = node.castSucc)).card ≤ b) :
    (program hb layers).Execution views :=
  (taggedSortExecution hb layers views).seq
    ((OnlineProtocol.execution hb (taggedSortExecution hb layers views).output
      (tagged_sort_order hb layers hsorts views) (tagged_sort_load hb layers views hload)).mapPayload
      (Sum.inr : Label × Value → Payload n b Label Value) decodeDelivery decodeDelivery_inr)

/-- End-to-end online redistribution correctness, for the actual composed
global program and the original input values. -/
theorem output_exact
    (hsorts : SortingProtocol.Sorts (OnlineProtocol.recordKey (n := n) (Label := Label) (Value := Value)) layers)
    (views : Fin n → OnlineProtocol.View n b Label Value)
    (hload : ∀ node : Fin n,
      (Finset.univ.filter (fun r => OnlineProtocol.destinationKey hb views r = node.castSucc)).card ≤ b)
    (node : Fin n) :
    (execution hb layers hsorts views hload).output node = OnlineProtocol.destinationValues hb views node := by
  let second := OnlineProtocol.execution hb (taggedSortExecution hb layers views).output
    (tagged_sort_order hb layers hsorts views) (tagged_sort_load hb layers views hload)
  have hseq := Network.Program.Execution.seq_output (taggedSortExecution hb layers views)
    (second.mapPayload (Sum.inr : Label × Value → Payload n b Label Value)
      decodeDelivery decodeDelivery_inr) node
  have htag := Network.Program.Execution.mapPayload_output second
    (Sum.inr : Label × Value → Payload n b Label Value) decodeDelivery decodeDelivery_inr node
  have hout := OnlineProtocol.output_exact hb (taggedSortExecution hb layers views).output
    (tagged_sort_order hb layers hsorts views) (tagged_sort_load hb layers views hload) node
  have hdest : OnlineProtocol.destinationValues hb (taggedSortExecution hb layers views).output node =
      OnlineProtocol.destinationValues hb views node := by
    rw [taggedSortExecution_output]
    exact sort_output_destinations hb layers views node
  exact hseq.trans (htag.trans (hout.trans hdest))


/-- Distinct original labels ensure exact multiplicity preservation in the
end-to-end protocol, including coincident numerical values and local copies. -/
theorem output_card
    (hsorts : SortingProtocol.Sorts (OnlineProtocol.recordKey (n := n) (Label := Label) (Value := Value)) layers)
    (views : Fin n → OnlineProtocol.View n b Label Value)
    (hload : ∀ node : Fin n,
      (Finset.univ.filter (fun r => OnlineProtocol.destinationKey hb views r = node.castSucc)).card ≤ b)
    (node : Fin n)
    (hlabels : Function.Injective (fun p : OnlineProtocol.Occurrence hb views =>
      (OnlineProtocol.recordOf hb views p).1)) :
    ((execution hb layers hsorts views hload).output node).card =
      (Finset.univ.filter (fun p : OnlineProtocol.Occurrence hb views =>
        OnlineRouting.destination (OnlineProtocol.destinationKey hb views) p = node)).card := by
  rw [output_exact]
  exact OnlineProtocol.destinationValues_card hb views node hlabels

theorem rounds_eq :
    rounds (Label := Label) (Value := Value) hb layers = (layers.length + 1) * (4 * b) + b := by
  unfold rounds
  rw [SortingProtocol.compiled_rounds]

theorem rounds_le (depth : ℕ) (hdepth : layers.length ≤ depth) :
    rounds (Label := Label) (Value := Value) hb layers ≤ (depth + 1) * (4 * b) + b := by
  rw [rounds_eq]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right (4 * b) (Nat.add_le_add_right hdepth 1)) b

end Main

/-- Exact size of the tagged message alphabet used by the composed protocol.
Polynomial label/value alphabets and polynomial b therefore retain word size. -/
theorem payload_card {n b : ℕ} {Label Value : Type*} [Fintype Label] [Fintype Value] :
    Fintype.card (Payload n b Label Value) =
      n * b * (1 + Fintype.card Label * (n * Fintype.card Value)) +
        Fintype.card Label * Fintype.card Value := by
  simp only [Payload, SortPayload, Word, OnlineProtocol.Record, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
  ac_rfl

end RectangularMM.OnlineRedistribution
