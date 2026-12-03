module

public import RectangularMM.OnlineRedistribution

@[expose] public section

/-! # Online routing for unlabelled private input records
Each input is only a destination and a value. The local program generates an
original-slot label, so equal-valued occurrences remain distinct without an
input-label premise. Only a pure key-sorting certificate is external.
-/

universe u

namespace RectangularMM.PaperRouting

abbrev View (n b : ℕ) (Value : Type u) := Fin b → Option (Fin n × Value)
abbrev Payload (n b : ℕ) (Value : Type u) :=
  OnlineRedistribution.Payload n b (Fin (n * b)) Value

def labelView {n b : ℕ} {Value : Type u} (hb : 0 < b) (node : Fin n)
    (view : View n b Value) : OnlineProtocol.View n b (Fin (n * b)) Value :=
  fun slot => (view slot).map (fun record => (OnlineProtocol.position hb node slot, record))

def labelled {n b : ℕ} {Value : Type u} (hb : 0 < b)
    (views : Fin n → View n b Value) := fun node => labelView hb node (views node)

def flattened {n b : ℕ} {Value : Type u} (hb : 0 < b)
    (views : Fin n → View n b Value) (r : Fin (n * b)) : Option (Fin n × Value) :=
  views (OnlineRouting.blockOwner hb r) (OnlineRouting.deliveryTime hb r)

def destinationKey {n b : ℕ} {Value : Type u} (hb : 0 < b)
    (views : Fin n → View n b Value) (r : Fin (n * b)) : Fin (n + 1) :=
  match flattened hb views r with
  | none => Fin.last n
  | some record => record.1.castSucc

theorem labelled_flattened {n b : ℕ} {Value : Type u} (hb : 0 < b)
    (views : Fin n → View n b Value) (r : Fin (n * b)) :
    OnlineProtocol.flattened hb (labelled hb views) r =
      (flattened hb views r).map (fun record => (r, record)) := by
  simp only [OnlineProtocol.flattened, labelled, labelView, OnlineProtocol.position_reconstruct,
    flattened]

theorem labelled_destinationKey {n b : ℕ} {Value : Type u} (hb : 0 < b)
    (views : Fin n → View n b Value) (r : Fin (n * b)) :
    OnlineProtocol.destinationKey hb (labelled hb views) r = destinationKey hb views r := by
  rw [OnlineProtocol.destinationKey_eq_recordKey, labelled_flattened]
  cases h : flattened hb views r <;> simp only [OnlineProtocol.recordKey, destinationKey, h,
    Option.map_none, Option.map_some]

theorem destinationKey_iff {n b : ℕ} {Value : Type u} (hb : 0 < b)
    (views : Fin n → View n b Value) (r : Fin (n * b)) (node : Fin n) :
    destinationKey hb views r = node.castSucc ↔
      ∃ value, flattened hb views r = some (node, value) := by
  cases h : flattened hb views r with
  | none =>
    constructor
    · intro he
      have hv := congrArg Fin.val he
      simp only [destinationKey, h, Fin.val_last, Fin.val_castSucc] at hv
      have := node.isLt
      omega
    · rintro ⟨value, hv⟩
      cases hv
  | some record =>
    rcases record with ⟨dest, value⟩
    constructor
    · intro he
      have hd : dest = node := by
        apply Fin.ext
        simpa only [destinationKey, h, Fin.val_castSucc] using
          congrArg (fun i : Fin (n + 1) => i.val) he
      exact ⟨value, by rw [hd]⟩
    · rintro ⟨other, he⟩
      have hd := congrArg (fun p : Fin n × Value => p.1) (Option.some.inj he)
      change dest = node at hd
      simp only [destinationKey, h, hd]

theorem generated_label {n b : ℕ} {Value : Type u} (hb : 0 < b)
    (views : Fin n → View n b Value) (p : OnlineProtocol.Occurrence hb (labelled hb views)) :
    (OnlineProtocol.recordOf hb (labelled hb views) p).1 = p.val := by
  have h := OnlineProtocol.recordOf_spec hb (labelled hb views) p
  rw [labelled_flattened] at h
  obtain ⟨record, _, he⟩ := Option.map_eq_some_iff.mp h
  exact (congrArg Prod.fst he).symm

/-- Label uniqueness is a conclusion of the local slot construction. -/
theorem generated_labels_injective {n b : ℕ} {Value : Type u} (hb : 0 < b)
    (views : Fin n → View n b Value) :
    Function.Injective (fun p : OnlineProtocol.Occurrence hb (labelled hb views) =>
      (OnlineProtocol.recordOf hb (labelled hb views) p).1) := by
  intro p q h
  apply Subtype.ext
  simpa only [generated_label] using h

section Program

variable {n b : ℕ} {Value : Type u}

noncomputable abbrev rounds (hb : 0 < b) (layers : List (SortingProtocol.Layer (n * b))) :=
  OnlineRedistribution.rounds (Label := Fin (n * b)) (Value := Value) hb layers

/-- One program for all private records. Slot labels are generated using only
the processor name, its local slot and its own input record. -/
noncomputable def program (hb : 0 < b) (layers : List (SortingProtocol.Layer (n * b))) :=
  (OnlineRedistribution.program (Label := Fin (n * b)) (Value := Value) hb layers).mapView
    (labelView hb)

theorem labelled_load (hb : 0 < b) (views : Fin n → View n b Value)
    (hload : ∀ node : Fin n,
      (Finset.univ.filter (fun r => destinationKey hb views r = node.castSucc)).card ≤ b) :
    ∀ node : Fin n, (Finset.univ.filter
      (fun r => OnlineProtocol.destinationKey hb (labelled hb views) r = node.castSucc)).card ≤ b := by
  simpa only [labelled_destinationKey] using hload

/-- The external certificate quantifies only over finite destination keys.
It does not contain private records or a distributed routing conclusion. -/
noncomputable def execution (hb : 0 < b) (layers : List (SortingProtocol.Layer (n * b)))
    (hkeys : SortingProtocol.Sorts (id : Fin (n + 1) → Fin (n + 1)) layers)
    (views : Fin n → View n b Value)
    (hload : ∀ node : Fin n,
      (Finset.univ.filter (fun r => destinationKey hb views r = node.castSucc)).card ≤ b) :
    (program (Value := Value) hb layers).Execution views :=
  (OnlineRedistribution.execution hb layers
    (SortingProtocol.sorts_of_sorts_keys OnlineProtocol.recordKey layers hkeys)
    (labelled hb views) (labelled_load hb views hload)).mapView (labelView hb) views

/-- Exact original-occurrence specification. Equal values in different input
slots have different output labels and cannot be collapsed by the finite set. -/
theorem output_mem_iff (hb : 0 < b) (layers : List (SortingProtocol.Layer (n * b)))
    (hkeys : SortingProtocol.Sorts (id : Fin (n + 1) → Fin (n + 1)) layers)
    (views : Fin n → View n b Value)
    (hload : ∀ node : Fin n,
      (Finset.univ.filter (fun r => destinationKey hb views r = node.castSucc)).card ≤ b)
    (node : Fin n) (label : Fin (n * b)) (value : Value) :
    (label, value) ∈ (execution hb layers hkeys views hload).output node ↔
      flattened hb views label = some (node, value) := by
  classical
  change (label, value) ∈ (OnlineRedistribution.execution hb layers
    (SortingProtocol.sorts_of_sorts_keys OnlineProtocol.recordKey layers hkeys)
    (labelled hb views) (labelled_load hb views hload)).output node ↔ _
  rw [OnlineRedistribution.output_exact, OnlineProtocol.destinationValues_mem_iff]
  simp only [labelled_flattened, Option.map_eq_some_iff]
  constructor
  · rintro ⟨r, record, hr, he⟩
    have hl : r = label := congrArg Prod.fst he
    have hv : record = (node, value) := congrArg Prod.snd he
    simpa only [hl, hv] using hr
  · intro h
    exact ⟨label, (node, value), h, rfl⟩

/-- Exact occurrence count, with no uniqueness assumption on input values or
input-supplied identifiers. The identifiers are generated by the program. -/
theorem output_card (hb : 0 < b) (layers : List (SortingProtocol.Layer (n * b)))
    (hkeys : SortingProtocol.Sorts (id : Fin (n + 1) → Fin (n + 1)) layers)
    (views : Fin n → View n b Value)
    (hload : ∀ node : Fin n,
      (Finset.univ.filter (fun r => destinationKey hb views r = node.castSucc)).card ≤ b)
    (node : Fin n) :
    ((execution hb layers hkeys views hload).output node).card =
      (Finset.univ.filter (fun r => destinationKey hb views r = node.castSucc)).card := by
  classical
  apply Finset.card_bij (fun data _ => data.1)
  · intro data hd
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, (destinationKey_iff hb views data.1 node).mpr
      ⟨data.2, (output_mem_iff hb layers hkeys views hload node data.1 data.2).mp hd⟩⟩
  · intro x hx y hy he
    apply Prod.ext he
    have hx' := (output_mem_iff hb layers hkeys views hload node x.1 x.2).mp hx
    have hy' := (output_mem_iff hb layers hkeys views hload node y.1 y.2).mp hy
    rw [he] at hx'
    exact congrArg (fun p : Fin n × Value => p.2) (Option.some.inj (hx'.symm.trans hy'))
  · intro r hr
    obtain ⟨value, hv⟩ := (destinationKey_iff hb views r node).mp (Finset.mem_filter.mp hr).2
    exact ⟨(r, value), (output_mem_iff hb layers hkeys views hload node r value).mpr hv, rfl⟩

theorem output_card_le (hb : 0 < b) (layers : List (SortingProtocol.Layer (n * b)))
    (hkeys : SortingProtocol.Sorts (id : Fin (n + 1) → Fin (n + 1)) layers)
    (views : Fin n → View n b Value)
    (hload : ∀ node : Fin n,
      (Finset.univ.filter (fun r => destinationKey hb views r = node.castSucc)).card ≤ b)
    (node : Fin n) : ((execution hb layers hkeys views hload).output node).card ≤ b := by
  rw [output_card]
  exact hload node

theorem rounds_eq (hb : 0 < b) (layers : List (SortingProtocol.Layer (n * b))) :
    rounds (Value := Value) hb layers = (layers.length + 1) * (4 * b) + b :=
  OnlineRedistribution.rounds_eq hb layers

end Program

/-- Original-slot labels and all routing tags fit one polynomial word when b
and the value alphabet are polynomial in the physical processor count n. -/
theorem payload_card_le {n b k c : ℕ} {Value : Type u} [Fintype Value]
    (hn : 2 ≤ n) (hb : b ≤ n ^ k) (hv : Fintype.card Value ≤ n ^ c) :
    Fintype.card (Payload n b Value) ≤ n ^ (2 * k + c + 7) := by
  have hnpos : 0 < n := by omega
  have hlabels : n * b ≤ n ^ (k + 1) := by
    simpa only [pow_succ', Nat.mul_comm] using Nat.mul_le_mul_left n hb
  have hdest : n * Fintype.card Value ≤ n ^ (c + 1) := by
    simpa only [pow_succ', Nat.mul_comm] using Nat.mul_le_mul_left n hv
  have hrecord : (n * b) * (n * Fintype.card Value) ≤ n ^ (k + c + 2) := by
    calc
      _ ≤ n ^ (k + 1) * n ^ (c + 1) := Nat.mul_le_mul hlabels hdest
      _ = _ := by rw [← pow_add]; congr 1; omega
  have hone : 1 ≤ n ^ (k + c + 2) := by
    have h : 0 < n ^ (k + c + 2) := Nat.pow_pos hnpos
    omega
  have hword : 1 + (n * b) * (n * Fintype.card Value) ≤ n ^ (k + c + 3) := by
    calc
      _ ≤ 2 * n ^ (k + c + 2) := by omega
      _ ≤ n * n ^ (k + c + 2) := Nat.mul_le_mul_right _ hn
      _ = _ := by simp only [← pow_succ']
  have hsort : n * b * (1 + (n * b) * (n * Fintype.card Value)) ≤ n ^ (2 * k + c + 4) := by
    calc
      _ ≤ n ^ (k + 1) * n ^ (k + c + 3) := Nat.mul_le_mul hlabels hword
      _ = _ := by rw [← pow_add]; congr 1; omega
  have hdelivery : (n * b) * Fintype.card Value ≤ n ^ (k + c + 1) := by
    calc
      _ ≤ n ^ (k + 1) * n ^ c := Nat.mul_le_mul hlabels hv
      _ = _ := by rw [← pow_add]; congr 1; omega
  have h1 := hsort.trans (Nat.pow_le_pow_right hnpos
    (show 2 * k + c + 4 ≤ 2 * k + c + 6 by omega))
  have h2 := hdelivery.trans (Nat.pow_le_pow_right hnpos
    (show k + c + 1 ≤ 2 * k + c + 6 by omega))
  change Fintype.card (OnlineRedistribution.Payload n b (Fin (n * b)) Value) ≤ _
  rw [OnlineRedistribution.payload_card, Fintype.card_fin]
  calc
    _ ≤ 2 * n ^ (2 * k + c + 6) := by omega
    _ ≤ n * n ^ (2 * k + c + 6) := Nat.mul_le_mul_right _ hn
    _ = _ := by simp only [← pow_succ']

/-- Paper Lemma 15 with its complete raw-input contract. Public code is chosen
before private destinations and values, and label uniqueness is not assumed.
The sole external sorting premise is a fixed key-only comparator network. -/
theorem exists_routing_program {n b k c : ℕ} {Value : Type u} [Fintype Value]
    (hn : 2 ≤ n) (hb : 0 < b) (hbpoly : b ≤ n ^ k)
    (hvalues : Fintype.card Value ≤ n ^ c)
    (layers : List (SortingProtocol.Layer (n * b)))
    (hkeys : SortingProtocol.Sorts (id : Fin (n + 1) → Fin (n + 1)) layers) :
    ∃ State : Type u, ∃ code : Network.Program (Fin n) (View n b Value) State
        (Payload n b Value) (Finset (Fin (n * b) × Value)) (rounds (Value := Value) hb layers),
      rounds (Value := Value) hb layers = (layers.length + 1) * (4 * b) + b ∧
      Fintype.card (Payload n b Value) ≤ n ^ (2 * k + c + 7) ∧
      ∀ views : Fin n → View n b Value,
        (∀ node : Fin n, (Finset.univ.filter
          (fun r => destinationKey hb views r = node.castSucc)).card ≤ b) →
        ∃ run : code.Execution views,
          (∀ node label value, (label, value) ∈ run.output node ↔
            flattened hb views label = some (node, value)) ∧
          (∀ node, (run.output node).card =
            (Finset.univ.filter (fun r => destinationKey hb views r = node.castSucc)).card) ∧
          (∀ node, (run.output node).card ≤ b) := by
  refine ⟨_, program hb layers, rounds_eq hb layers,
    payload_card_le hn hbpoly hvalues, ?_⟩
  intro views hload
  exact ⟨execution hb layers hkeys views hload,
    output_mem_iff hb layers hkeys views hload,
    output_card hb layers hkeys views hload, output_card_le hb layers hkeys views hload⟩

end RectangularMM.PaperRouting
