module

public import RectangularMM.DNDUpperPrimitives
public import RectangularMM.GroupedExecution

@[expose] public section

/-! # Local phase boundaries for the DND upper bound
Every adapter below reads only its physical processor's current lookup or
grouped output. Correctness identifies those local values after actual routing;
padding zeros are generated locally, without transmitting dummy entries.
-/

open scoped BigOperators

namespace RectangularMM.DNDUpperBound

open DNDUpperLayout

def inputValues {n d : ℕ} {S : Type*}
    (A : Matrix (Fin d) (Fin n) S) (B : Matrix (Fin n) (Fin d) S) : InputPacket n d → S :=
  Sum.elim (fun p => A p.1 p.2) (fun p => B p.1 p.2)

def initialView {n d : ℕ} {S : Type*} (ownerA : Fin d → Fin n → Fin n)
    (ownerB : Fin n → Fin d → Fin n)
    (A : Matrix (Fin d) (Fin n) S) (B : Matrix (Fin n) (Fin d) S) :
    Fin n → ScheduledProtocol.Lookup (InputPacket n d) S :=
  ScheduledProtocol.sourceView (inputSource ownerA ownerB) (inputValues A B)

theorem initialView_locality {n d : ℕ} {S : Type*} (ownerA : Fin d → Fin n → Fin n)
    (ownerB : Fin n → Fin d → Fin n) (A A' : Matrix (Fin d) (Fin n) S)
    (B B' : Matrix (Fin n) (Fin d) S) (node : Fin n)
    (hA : ∀ i k, ownerA i k = node → A i k = A' i k)
    (hB : ∀ k j, ownerB k j = node → B k j = B' k j) :
    initialView ownerA ownerB A B node = initialView ownerA ownerB A' B' node := by
  apply ScheduledProtocol.sourceView_locality
  intro packet howner
  rcases packet with ⟨i, k⟩ | ⟨k, j⟩
  · exact hA i k howner
  · exact hB k j howner

def squareLookup {n d : ℕ} {S : Type*} [Zero S]
    (received : ScheduledProtocol.Lookup (InputPacket n d) S) (g : Fin (count n d)) : SquareView d S
  | .inl (i, k) => if h : (linear (g, k)).val < n
      then received (.inl (i, ⟨_, h⟩)) else some 0
  | .inr (k, j) => if h : (linear (g, k)).val < n
      then received (.inr (⟨_, h⟩, j)) else some 0

def prepareSquareViews {n d : ℕ} {S : Type*} [Zero S]
    (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n)
    (ownerA ownerB : Fin d → Fin d → Fin d) (physical : Fin n)
    (received : ScheduledProtocol.Lookup (InputPacket n d) S) :
    GroupedExecution.Owned (Role n d) (SquareView d S) :=
  fun role => if host hn hd hdn role = physical then
    some (fun packet => if squareOwner ownerA ownerB packet = role.2
      then squareLookup received role.1 packet else none)
  else none

theorem squareLookup_correct {n d : ℕ} {S : Type*} [Zero S]
    (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n)
    (ownerA ownerB : Fin d → Fin d → Fin d)
    (A : Matrix (Fin d) (Fin n) S) (B : Matrix (Fin n) (Fin d) S)
    (received : Fin n → ScheduledProtocol.Lookup (InputPacket n d) S)
    (hreceived : ∀ node packet, received node packet =
      if inputDestination hn hd hdn ownerA ownerB packet = node then some (inputValues A B packet) else none)
    (g : Fin (count n d)) (node : Fin d) (physical : Fin n)
    (hh : host hn hd hdn (g, node) = physical) (packet : SquarePacket d)
    (howner : squareOwner ownerA ownerB packet = node) :
    squareLookup (received physical) g packet =
      some (squareValues (leftSquare A g) (rightSquare B g) packet) := by
  rcases packet with ⟨i, k⟩ | ⟨k, j⟩
  · change ownerA i k = node at howner
    by_cases hv : (linear (g, k)).val < n
    · have hdestination := input_destination_left hn hd hdn ownerA ownerB g i k hv
      rw [howner, hh] at hdestination
      simp [squareLookup, squareValues, leftSquare, hv, hreceived, hdestination, inputValues]
    · simp [squareLookup, squareValues, leftSquare, hv]
  · change ownerB k j = node at howner
    by_cases hv : (linear (g, k)).val < n
    · have hdestination := input_destination_right hn hd hdn ownerA ownerB g k j hv
      rw [howner, hh] at hdestination
      simp [squareLookup, squareValues, rightSquare, hv, hreceived, hdestination, inputValues]
    · simp [squareLookup, squareValues, rightSquare, hv]

theorem prepareSquareViews_correct {n d : ℕ} {S : Type*} [Zero S]
    (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n)
    (ownerA ownerB : Fin d → Fin d → Fin d)
    (A : Matrix (Fin d) (Fin n) S) (B : Matrix (Fin n) (Fin d) S)
    (received : Fin n → ScheduledProtocol.Lookup (InputPacket n d) S)
    (hreceived : ∀ node packet, received node packet =
      if inputDestination hn hd hdn ownerA ownerB packet = node then some (inputValues A B packet) else none) :
    (fun physical => prepareSquareViews hn hd hdn ownerA ownerB physical (received physical)) =
      GroupedExecution.ownedValues (placement hn hd hdn)
        (fun role : Role n d => squareInitialView ownerA ownerB
          (leftSquare A role.1) (rightSquare B role.1) role.2) := by
  classical
  funext physical role
  rcases role with ⟨g, node⟩
  by_cases hh : host hn hd hdn (g, node) = physical
  · have hh' : (placement hn hd hdn (g, node)).1 = physical := hh
    simp only [prepareSquareViews, GroupedExecution.ownedValues, ite_eq_left hh, ite_eq_left hh']
    apply congrArg some
    funext packet
    change (if squareOwner ownerA ownerB packet = node
      then squareLookup (received physical) g packet else none) =
      (if squareOwner ownerA ownerB packet = node
        then some (squareValues (leftSquare A g) (rightSquare B g) packet) else none)
    by_cases ho : squareOwner ownerA ownerB packet = node
    · simp only [ite_eq_left ho]
      exact squareLookup_correct hn hd hdn ownerA ownerB A B received hreceived g node physical hh packet ho
    · simp only [ite_eq_right ho]
  · have hh' : (placement hn hd hdn (g, node)).1 ≠ physical := hh
    simp only [prepareSquareViews, GroupedExecution.ownedValues, ite_eq_right hh, ite_eq_right hh']

def rowValues {n d : ℕ} {S : Type*} [Semiring S]
    (A : Matrix (Fin d) (Fin n) S) (B : Matrix (Fin n) (Fin d) S) : RowPacket n d → S :=
  fun p => partialProduct A B p.1 p.2.1 p.2.2

def prepareRowPackets {n d : ℕ} {S : Type*}
    (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n) (owner : Fin d → Fin d → Fin d)
    (physical : Fin n) (values : GroupedExecution.Owned (Role n d) (Matrix (Fin d) (Fin d) S)) :
    ScheduledProtocol.Lookup (RowPacket n d) S :=
  fun p => if rowSource hn hd hdn owner p = physical then
    (values (p.1, owner p.2.1 p.2.2)).map (fun matrix => matrix p.2.1 p.2.2) else none

theorem prepareRowPackets_correct {n d : ℕ} {S : Type*} [Semiring S]
    (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n) (owner : Fin d → Fin d → Fin d)
    (A : Matrix (Fin d) (Fin n) S) (B : Matrix (Fin n) (Fin d) S)
    (values : Role n d → Matrix (Fin d) (Fin d) S)
    (hvalues : ∀ g i j, values (g, owner i j) i j = partialProduct A B g i j) :
    (fun physical => prepareRowPackets hn hd hdn owner physical
      (GroupedExecution.ownedValues (placement hn hd hdn) values physical)) =
      ScheduledProtocol.sourceView (rowSource hn hd hdn owner) (rowValues A B) := by
  classical
  funext physical p
  by_cases hh : rowSource hn hd hdn owner p = physical
  · have hh' : (placement hn hd hdn (p.1, owner p.2.1 p.2.2)).1 = physical := hh
    simp [prepareRowPackets, GroupedExecution.ownedValues, ScheduledProtocol.sourceView,
      hh, hh', hvalues, rowValues]
  · simp [prepareRowPackets, ScheduledProtocol.sourceView, hh]

def aggregationViews {n d : ℕ} {S : Type*} [Semiring S]
    (A : Matrix (Fin d) (Fin n) S) (B : Matrix (Fin n) (Fin d) S) :
    AggregationRole n d → Fin d → S := fun role j => partialProduct A B role.2 role.1 j

def prepareAggregationViews {n d : ℕ} {S : Type*} [Zero S]
    (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n) (physical : Fin n)
    (received : ScheduledProtocol.Lookup (RowPacket n d) S) :
    GroupedExecution.Owned (AggregationRole n d) (Fin d → S) :=
  fun role => if host hn hd hdn (role.2, role.1) = physical then
    some (fun j => (received (role.2, role.1, j)).getD 0) else none

theorem prepareAggregationViews_correct {n d : ℕ} {S : Type*} [Semiring S]
    (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n)
    (A : Matrix (Fin d) (Fin n) S) (B : Matrix (Fin n) (Fin d) S)
    (received : Fin n → ScheduledProtocol.Lookup (RowPacket n d) S)
    (hreceived : ∀ node packet, received node packet =
      if rowDestination hn hd hdn packet = node then some (rowValues A B packet) else none) :
    (fun physical => prepareAggregationViews hn hd hdn physical (received physical)) =
      GroupedExecution.ownedValues (aggregationPlacement hn hd hdn) (aggregationViews A B) := by
  classical
  funext physical role
  by_cases hh : host hn hd hdn (role.2, role.1) = physical
  · have hh' : (aggregationPlacement hn hd hdn role).1 = physical := hh
    simp only [prepareAggregationViews, GroupedExecution.ownedValues, ite_eq_left hh, ite_eq_left hh']
    apply congrArg some
    funext j
    have hdestination : rowDestination hn hd hdn (role.2, role.1, j) = physical := hh
    simp [hreceived, hdestination, rowValues, aggregationViews]
  · have hh' : (aggregationPlacement hn hd hdn role).1 ≠ physical := hh
    simp only [prepareAggregationViews, GroupedExecution.ownedValues, ite_eq_right hh, ite_eq_right hh']

def outputOwner {n d : ℕ} (hdn : d ≤ n) (i _j : Fin d) : Fin n := Fin.castLE hdn i

def finish {n d : ℕ} {S : Type*} [Zero S] (hdn : d ≤ n) (physical : Fin n)
    (values : GroupedExecution.Owned (AggregationRole n d) (Fin d → S)) : Matrix (Fin d) (Fin d) S :=
  fun i j => if outputOwner hdn i j = physical then
    ((values (i, rootGroup n d)).map (fun vector => vector j)).getD 0 else 0

theorem finish_correct {n d : ℕ} {S : Type*} [Semiring S]
    (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n)
    (A : Matrix (Fin d) (Fin n) S) (B : Matrix (Fin n) (Fin d) S)
    (values : AggregationRole n d → Fin d → S)
    (hvalues : ∀ i j, values (i, rootGroup n d) j = ∑ g, partialProduct A B g i j)
    (physical : Fin n) (i j : Fin d) (howner : outputOwner hdn i j = physical) :
    finish hdn physical (GroupedExecution.ownedValues (aggregationPlacement hn hd hdn) values physical) i j =
      (A * B) i j := by
  have hhost : (aggregationPlacement hn hd hdn (i, rootGroup n d)).1 = physical :=
    (root_host hn hd hdn i).trans howner
  simp only [finish, ite_eq_left howner, GroupedExecution.ownedValues, ite_eq_left hhost,
    Option.map_some, Option.getD_some]
  exact (hvalues i j).trans (sum_partial_products hn hd A B i j)

end RectangularMM.DNDUpperBound
