module

public import RectangularMM.NDNCompressionPacked
public import RectangularMM.OnlineGroupedExecution

@[expose] public section

/-! # Paid compression of an actual virtual square algorithm

Independent input entries are routed once to their virtual owners' hosts.
Local completion and initial-view locality supply exactly the hosted virtual
views. The online grouped program simulates adaptive communication, and a final
static routing phase transfers only genuinely owned answers. The only external
algorithmic premise is correctness of the supplied pure sorting network.
-/

open scoped BigOperators

universe u

namespace RectangularMM.NDNCompression

open Network

abbrev Word (n K s : ℕ) (S Message : Type u) :=
  (Entry K × S) ⊕ (OnlineGroupedExecution.Payload n K s Message ⊕ ((Fin K × Fin K) × S))

def encodeStartup {n K s : ℕ} {S Message : Type u} (p : Entry K × S) : Word n K s S Message := .inl p
def decodeStartup {n K s : ℕ} {S Message : Type u} : Word n K s S Message → Option (Entry K × S)
  | .inl p => some p
  | _ => none
def encodeGrouped {n K s : ℕ} {S Message : Type u} (p : OnlineGroupedExecution.Payload n K s Message) :
    Word n K s S Message := .inr (.inl p)
def decodeGrouped {n K s : ℕ} {S Message : Type u} : Word n K s S Message →
    Option (OnlineGroupedExecution.Payload n K s Message)
  | .inr (.inl p) => some p
  | _ => none
def encodeFinal {n K s : ℕ} {S Message : Type u} (p : (Fin K × Fin K) × S) : Word n K s S Message := .inr (.inr p)
def decodeFinal {n K s : ℕ} {S Message : Type u} : Word n K s S Message → Option ((Fin K × Fin K) × S)
  | .inr (.inr p) => some p
  | _ => none

theorem decode_encodeStartup {n K s : ℕ} {S Message : Type u} (p : Entry K × S) :
    decodeStartup (encodeStartup (n := n) (s := s) (Message := Message) p) = some p := rfl
theorem decode_encodeGrouped {n K s : ℕ} {S Message : Type u} (p : OnlineGroupedExecution.Payload n K s Message) :
    decodeGrouped (encodeGrouped (S := S) p) = some p := rfl
theorem decode_encodeFinal {n K s : ℕ} {S Message : Type u} (p : (Fin K × Fin K) × S) :
    decodeFinal (encodeFinal (n := n) (s := s) (Message := Message) p) = some p := rfl

variable {n K s : ℕ} {S : Type u} [Semiring S]
    {virtualA virtualB : Fin K → Fin K → Fin n}

noncomputable def startupCode (algorithm : MatrixAlgorithm.{u,u,u,u} n K K K S virtualA virtualB)
    (placement : Fin n → Fin K × Fin s) (physicalA physicalB : Fin K → Fin K → Fin K)
    {routingTime : ℕ} (slot : Entry K → Fin routingTime) :
    Program (Fin K) (ScheduledProtocol.Lookup (Entry K) S) (ScheduledProtocol.State (Entry K) S)
      (Word n K s S algorithm.Payload) (GroupedExecution.Owned (Fin n) algorithm.View) routingTime :=
  ((ScheduledProtocol.program (entryOwner physicalA physicalB)
    (startupDestination placement virtualA virtualB) slot).mapOutput
      (hostedViews algorithm placement)).mapPayload encodeStartup decodeStartup

noncomputable def startupExecution (algorithm : MatrixAlgorithm.{u,u,u,u} n K K K S virtualA virtualB)
    (placement : Fin n → Fin K × Fin s) (physicalA physicalB : Fin K → Fin K → Fin K)
    {routingTime : ℕ} (slot : Entry K → Fin routingTime)
    (hlegal : StaticRouting.LegalOn Finset.univ (entryOwner physicalA physicalB)
      (startupDestination placement virtualA virtualB) slot)
    (A B : Matrix (Fin K) (Fin K) S) :
    (startupCode algorithm placement physicalA physicalB slot).Execution
      (ScheduledProtocol.sourceView (entryOwner physicalA physicalB) (entryValue A B)) :=
  ((ScheduledProtocol.execution (entryOwner physicalA physicalB)
    (startupDestination placement virtualA virtualB) slot hlegal (entryValue A B)).mapOutput
      (hostedViews algorithm placement)).mapPayload encodeStartup decodeStartup decode_encodeStartup

theorem startupExecution_correct (algorithm : MatrixAlgorithm.{u,u,u,u} n K K K S virtualA virtualB)
    (placement : Fin n → Fin K × Fin s) (physicalA physicalB : Fin K → Fin K → Fin K)
    {routingTime : ℕ} (slot : Entry K → Fin routingTime)
    (hlegal : StaticRouting.LegalOn Finset.univ (entryOwner physicalA physicalB)
      (startupDestination placement virtualA virtualB) slot)
    (A B : Matrix (Fin K) (Fin K) S) :
    (startupExecution algorithm placement physicalA physicalB slot hlegal A B).output =
      GroupedExecution.ownedValues placement (algorithm.initialView A B) :=
  hostedViews_correct algorithm placement physicalA physicalB slot hlegal A B

def finish (received : ScheduledProtocol.Lookup (Fin K × Fin K) S) : Matrix (Fin K) (Fin K) S :=
  fun i j => (received (i, j)).getD 0

noncomputable def finalCode (algorithm : MatrixAlgorithm.{u,u,u,u} n K K K S virtualA virtualB)
    (placement : Fin n → Fin K × Fin s) (physicalOut : Fin K → Fin K → Fin K)
    {routingTime : ℕ} (slot : (Fin K × Fin K) → Fin routingTime) :
    Program (Fin K) (GroupedExecution.Owned (Fin n) (Matrix (Fin K) (Fin K) S))
      (ScheduledProtocol.State (Fin K × Fin K) S) (Word n K s S algorithm.Payload)
      (Matrix (Fin K) (Fin K) S) routingTime :=
  (((ScheduledProtocol.program (finalSource placement algorithm.ownerOut)
    (fun ij => physicalOut ij.1 ij.2) slot).mapView (finalView placement algorithm.ownerOut)).mapOutput
      (fun _ values => finish values)).mapPayload encodeFinal decodeFinal

noncomputable def finalExecution (algorithm : MatrixAlgorithm.{u,u,u,u} n K K K S virtualA virtualB)
    (placement : Fin n → Fin K × Fin s) (physicalOut : Fin K → Fin K → Fin K)
    {routingTime : ℕ} (slot : (Fin K × Fin K) → Fin routingTime)
    (hlegal : StaticRouting.LegalOn Finset.univ (finalSource placement algorithm.ownerOut)
      (fun ij => physicalOut ij.1 ij.2) slot)
    (A B : Matrix (Fin K) (Fin K) S)
    (results : Fin K → GroupedExecution.Owned (Fin n) (Matrix (Fin K) (Fin K) S))
    (hresults : results = GroupedExecution.ownedValues placement (algorithm.execute A B).output) :
    (finalCode algorithm placement physicalOut slot).Execution results := by
  have hviews : (fun node => finalView placement algorithm.ownerOut node (results node)) =
      ScheduledProtocol.sourceView (finalSource placement algorithm.ownerOut) (fun ij => (A * B) ij.1 ij.2) := by
    rw [hresults]
    exact finalView_correct algorithm placement A B
  exact ((((ScheduledProtocol.execution (finalSource placement algorithm.ownerOut)
    (fun ij => physicalOut ij.1 ij.2) slot hlegal (fun ij => (A * B) ij.1 ij.2)).rebaseViews hviews).mapView
      (finalView placement algorithm.ownerOut) results).mapOutput (fun _ values => finish values)).mapPayload
        encodeFinal decodeFinal decode_encodeFinal

theorem finalExecution_correct (algorithm : MatrixAlgorithm.{u,u,u,u} n K K K S virtualA virtualB)
    (placement : Fin n → Fin K × Fin s) (physicalOut : Fin K → Fin K → Fin K)
    {routingTime : ℕ} (slot : (Fin K × Fin K) → Fin routingTime)
    (hlegal : StaticRouting.LegalOn Finset.univ (finalSource placement algorithm.ownerOut)
      (fun ij => physicalOut ij.1 ij.2) slot)
    (A B : Matrix (Fin K) (Fin K) S)
    (results : Fin K → GroupedExecution.Owned (Fin n) (Matrix (Fin K) (Fin K) S))
    (hresults : results = GroupedExecution.ownedValues placement (algorithm.execute A B).output)
    (node i j : Fin K) (howner : physicalOut i j = node) :
    (finalExecution algorithm placement physicalOut slot hlegal A B results hresults).output node i j =
      (A * B) i j := by
  dsimp only [finalExecution, finalCode]
  simp only [Program.Execution.mapPayload_output, Program.Execution.mapOutput_output,
    Program.Execution.mapView_output, Program.Execution.rebaseViews_output]
  change (((ScheduledProtocol.execution _ _ slot hlegal _).output node) (i, j)).getD 0 = _
  rw [ScheduledProtocol.output_exact]
  simp only [howner, ite_true, Option.getD_some]

omit [Semiring S] in
theorem word_card_bound {Message : Type u} [Fintype S] [Fintype Message] {e w : ℕ}
    (hn : 1 < n) (hK : K ≤ n) (hs : s ≤ n)
    (hscalar : Fintype.card S ≤ n ^ e) (hmessage : Fintype.card Message ≤ n ^ w) :
    Fintype.card (Word n K s S Message) ≤ n ^ (e + w + 11) := by
  let R := n ^ (e + w + 9)
  have hnpos : 0 < n := by omega
  have hg := OnlineGroupedExecution.payload_card_le (n := n) (N := K) (s := s) hn hK hs hmessage
  have hfactor : 1 ≤ n ^ (w + 7) := by have h : 0 < n ^ (w + 7) := Nat.pow_pos hnpos; omega
  have he : 1 ≤ n ^ (e + 2) := by have h : 0 < n ^ (e + 2) := Nat.pow_pos hnpos; omega
  have hsR : n ^ 2 * Fintype.card S ≤ R := by
    apply (Nat.mul_le_mul_left (n ^ 2) hscalar).trans
    have h := Nat.mul_le_mul_left (n ^ 2 * n ^ e) hfactor
    simpa only [Nat.mul_one, ← pow_add, R, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  have hgR : Fintype.card (OnlineGroupedExecution.Payload n K s Message) ≤ R := by
    apply hg.trans
    have h := Nat.mul_le_mul_left (n ^ (w + 7)) he
    simpa only [Nat.mul_one, ← pow_add, R, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  have hk := Nat.mul_le_mul_right (Fintype.card S) (Nat.mul_self_le_mul_self hK)
  have hcard : Fintype.card (Word n K s S Message) =
      (K * K + K * K) * Fintype.card S +
        (Fintype.card (OnlineGroupedExecution.Payload n K s Message) + K * K * Fintype.card S) := by
    simp only [Word, Entry, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have hw : Fintype.card (Word n K s S Message) ≤ 4 * R := by
    rw [hcard]
    nlinarith only [hk, hsR, hgR]
  have hn2 : 4 ≤ n ^ 2 := by nlinarith
  calc
    _ ≤ 4 * R := hw
    _ ≤ n ^ 2 * R := Nat.mul_le_mul_right R hn2
    _ = n ^ (e + w + 11) := by
      dsimp [R]
      rw [← pow_add]
      congr 1
      omega

/-- Compress a genuine virtual matrix algorithm with all initialization and
finalization communication charged. The sorting premise concerns only a pure
network; no simulation runtime or matrix correctness is assumed from it. -/
theorem algorithm_exists [Fintype S] {d κphysical κvirtual κoutput e w : ℕ}
    (algorithm : MatrixAlgorithm.{u,u,u,u} n K K K S virtualA virtualB)
    (hn : 1 < n) (hK : K ≤ n) (hs : 0 < s) (hsn : s ≤ n) (hscale : n ≤ K ^ 6)
    (placement : Fin n → Fin K × Fin s) (hplacement : Function.Injective placement)
    (layers : List (SortingProtocol.Layer (K * s)))
    (hsorts : SortingProtocol.Sorts
      (OnlineProtocol.recordKey (n := K) (Label := Fin n) (Value := Fin n × algorithm.Payload)) layers)
    (hscalar : Fintype.card S ≤ n ^ e) (hword : algorithm.WordBound w)
    (hVirtualA : ∀ node, (Finset.univ.filter
      (fun ik : Fin K × Fin K => virtualA ik.1 ik.2 = node)).card ≤ κvirtual * d)
    (hVirtualB : ∀ node, (Finset.univ.filter
      (fun kj : Fin K × Fin K => virtualB kj.1 kj.2 = node)).card ≤ κvirtual * d)
    (hVirtualOut : algorithm.OutputBound d)
    (physicalA physicalB physicalOut : Fin K → Fin K → Fin K)
    (hPhysicalA : ∀ node, (Finset.univ.filter
      (fun ik : Fin K × Fin K => physicalA ik.1 ik.2 = node)).card ≤ κphysical * K)
    (hPhysicalB : ∀ node, (Finset.univ.filter
      (fun kj : Fin K × Fin K => physicalB kj.1 kj.2 = node)).card ≤ κphysical * K)
    (hPhysicalOut : ∀ node, (Finset.univ.filter
      (fun ij : Fin K × Fin K => physicalOut ij.1 ij.2 = node)).card ≤ κoutput * K) :
    ∃ physical : MatrixAlgorithm.{u,u,u,u} K K K K S physicalA physicalB,
      physical.ownerOut = physicalOut ∧ physical.OutputBound (κoutput * K) ∧
      physical.WordBound (6 * (e + w + 11)) ∧
      physical.rounds ≤ 2 * (2 * κphysical * K + 2 * s * κvirtual * d) +
        (algorithm.rounds * OnlineGroupedExecution.batchTime s layers.length +
          2 * (s * d + κoutput * K)) := by
  classical
  let : Fintype algorithm.Payload := algorithm.payloadFinite
  let Din := 2 * κphysical * K + 2 * s * κvirtual * d
  let Dout := s * d + κoutput * K
  obtain ⟨inputSlot, hinputSlot⟩ := StaticRouting.exists_schedule (entryOwner physicalA physicalB)
    (startupDestination placement virtualA virtualB) Din
    (fun node => by
      have h := (entry_owner_load physicalA physicalB hPhysicalA hPhysicalB node).trans
        (Nat.le_add_right (2 * (κphysical * K)) (2 * s * κvirtual * d))
      simpa only [Din, Nat.mul_assoc] using h)
    (fun node => (startup_destination_load placement hplacement virtualA virtualB hVirtualA hVirtualB node).trans
      (Nat.le_add_left _ _))
  obtain ⟨outputSlot, houtputSlot⟩ := StaticRouting.exists_schedule (finalSource placement algorithm.ownerOut)
    (fun ij => physicalOut ij.1 ij.2) Dout
    (fun node => (final_source_load placement hplacement algorithm.ownerOut hVirtualOut node).trans (Nat.le_add_right _ _))
    (fun node => (hPhysicalOut node).trans (Nat.le_add_left _ _))
  let grouped := (OnlineGroupedExecution.groupedProgram algorithm.program placement hs layers).mapPayload
    (encodeGrouped (S := S)) decodeGrouped
  let total := (startupCode algorithm placement physicalA physicalB inputSlot).seq
    (grouped.seq (finalCode algorithm placement physicalOut outputSlot))
  have hexec (A B : Matrix (Fin K) (Fin K) S) :
      ∃ run : total.Execution (ScheduledProtocol.sourceView (entryOwner physicalA physicalB) (entryValue A B)),
        ∀ node i j, physicalOut i j = node → run.output node i j = (A * B) i j := by
    let start := startupExecution algorithm placement physicalA physicalB inputSlot hinputSlot A B
    have hstart := startupExecution_correct algorithm placement physicalA physicalB inputSlot hinputSlot A B
    let middle := ((OnlineGroupedExecution.groupedExecution algorithm.program placement hplacement hs layers hsorts
      (algorithm.execute A B)).mapPayload (encodeGrouped (S := S)) decodeGrouped decode_encodeGrouped).rebaseViews hstart
    have hm : middle.output = GroupedExecution.ownedValues placement (algorithm.execute A B).output := by
      funext node
      rw [Program.Execution.rebaseViews_output, Program.Execution.mapPayload_output]
      exact congrFun (OnlineGroupedExecution.groupedExecution_output algorithm.program placement hplacement hs
        layers hsorts (algorithm.execute A B)) node
    let final := finalExecution algorithm placement physicalOut outputSlot houtputSlot A B middle.output hm
    refine ⟨Program.Execution.seq start (Program.Execution.seq middle final), ?_⟩
    intro node i j hij
    rw [Program.Execution.seq_output, Program.Execution.seq_output]
    exact finalExecution_correct algorithm placement physicalOut outputSlot houtputSlot A B middle.output hm node i j hij
  let physical : MatrixAlgorithm.{u,u,u,u} K K K K S physicalA physicalB := {
    View := ScheduledProtocol.Lookup (Entry K) S
    State := ScheduledProtocol.State (Entry K) S ×
      (OnlineGroupedExecution.PrefixState n K s algorithm.State algorithm.Payload hs layers algorithm.rounds ×
        ScheduledProtocol.State (Fin K × Fin K) S)
    Payload := Word n K s S algorithm.Payload
    payloadFinite := inferInstance
    rounds := 2 * Din + (algorithm.rounds * OnlineGroupedExecution.batchTime s layers.length + 2 * Dout)
    ownerOut := physicalOut
    initialView := fun A B => ScheduledProtocol.sourceView (entryOwner physicalA physicalB) (entryValue A B)
    locality := startup_locality physicalA physicalB
    program := total
    execute := fun A B => Classical.choose (hexec A B)
    correct := fun A B => Classical.choose_spec (hexec A B)
  }
  refine ⟨physical, rfl, hPhysicalOut, ?_, le_rfl⟩
  apply (word_card_bound hn hK hsn hscalar hword).trans
  calc
    n ^ (e + w + 11) ≤ (K ^ 6) ^ (e + w + 11) := Nat.pow_le_pow_left hscale _
    _ = K ^ (6 * (e + w + 11)) := by rw [← pow_mul]

theorem rounded_slots_pos (n d : ℕ) : 0 < CubeRounding.slots n d := by
  simp [CubeRounding.slots, BlockPadding.blockCount]

theorem rounded_slots_le {n d : ℕ} (hn : 0 < n) : CubeRounding.slots n d ≤ n := by
  have h := Nat.div_le_self (n - 1) (CubeRounding.side n d)
  dsimp [CubeRounding.slots, BlockPadding.blockCount]
  omega

theorem rounded_side_le_slots_mul {n d : ℕ} (hd : 0 < d) (hdn : d ≤ n) :
    CubeRounding.side n d ≤ CubeRounding.slots n d * d := by
  have hK := CubeRounding.side_pos hd hdn
  have hmass := CubeRounding.side_square_le hd hdn
  have hcover := (BlockPadding.cover_and_size n (CubeRounding.side n d) (by omega) hK).1
  have hmul := Nat.mul_le_mul_right d hcover
  have hscaled : CubeRounding.side n d * CubeRounding.side n d ≤
      CubeRounding.side n d * (CubeRounding.slots n d * d) := by
    dsimp [CubeRounding.slots]
    nlinarith only [hmass, hmul]
  exact Nat.le_of_mul_le_mul_left hscaled hK

theorem rounded_output_ceiling_le {n d : ℕ} (hd : 0 < d) (hdn : d ≤ n) :
    BlockPadding.blockCount (CubeRounding.side n d * CubeRounding.side n d) n ≤ d := by
  have hn : 0 < n := by omega
  have hK := CubeRounding.side_pos hd hdn
  have hmass : CubeRounding.side n d * CubeRounding.side n d ≤ d * n := by
    simpa only [Nat.mul_comm] using CubeRounding.side_square_le hd hdn
  have hp := Nat.mul_pos hK hK
  have hsub : CubeRounding.side n d * CubeRounding.side n d - 1 < d * n := by omega
  have hdiv := (Nat.div_lt_iff_lt_mul hn).mpr hsub
  dsimp [BlockPadding.blockCount]
  omega

/-- Numeric accounting for the three physically executed phases. The main
oracle theorem below derives each premise from the constructed algorithms. -/
theorem simulation_cost_bound (K s d T R A B κphysical κoutput L : ℕ)
    (hK : K ≤ s * d) (hd : d ≤ B * T) (hR : R ≤ A * T) :
    2 * (2 * κphysical * K + 2 * s * d) +
      (R * OnlineGroupedExecution.batchTime s L + 2 * (s * d + κoutput * K)) ≤
      ((4 * κphysical + 2 * κoutput + 6) * B + 5 * A) * s * T * (L + 1) := by
  have hr := Nat.mul_le_mul_right (OnlineGroupedExecution.batchTime s L) hR
  have hb := Nat.mul_le_mul_left (A * T) (OnlineGroupedExecution.batchTime_le s L)
  have hk := Nat.mul_le_mul_left (4 * κphysical + 2 * κoutput) hK
  have hd' := Nat.mul_le_mul_left ((4 * κphysical + 2 * κoutput + 6) * s) hd
  have hl := Nat.mul_le_mul_left ((4 * κphysical + 2 * κoutput + 6) * B * s * T)
    (show 1 ≤ L + 1 by omega)
  nlinarith only [hr, hb, hk, hd', hl]

def compressionConstant (κphysical κoracle κoutput a b C : ℕ) : ℕ :=
  (4 * κphysical + 2 * κoutput + 6) * (32 * b * C) +
    5 * NDNReduction.costConstant 1 κoracle a b C

/-- Complete finite oracle-to-square reduction at the rounded square side.
The oracle always retains its original n,d parameters. Input routing, local
initialization, adaptive simulation, output routing, word conversion and the
runtime estimate are all proved. Only a pure key-sorting certificate is given. -/
theorem rounded_algorithm_exists {d time κ : ℕ} {State Message : Type u}
    [Fintype S] [Fintype Message]
    (oracle : NDNReduction.Oracle n d time κ S State Message)
    (hn : 1 < n) (hd : 0 < d) (hdn : d ≤ n)
    (hlarge : (8 * κ) * (8 * κ) ≤ n) (hside : 2 ≤ CubeRounding.side n d)
    (κphysical κoutput a b C e : ℕ) (ha : 0 < a) (hb : 0 < b)
    (halphabet : n ^ a ≤ Fintype.card S ^ b) (hscalar : Fintype.card S ≤ n ^ e)
    (hobservation : 1 + n * Fintype.card Message ≤ n ^ C)
    (layers : List (SortingProtocol.Layer (CubeRounding.side n d * CubeRounding.slots n d)))
    (hkeys : SortingProtocol.Sorts
      (id : Fin (CubeRounding.side n d + 1) → Fin (CubeRounding.side n d + 1)) layers)
    (physicalA physicalB physicalOut : Fin (CubeRounding.side n d) →
      Fin (CubeRounding.side n d) → Fin (CubeRounding.side n d))
    (hPhysicalA : ∀ node, (Finset.univ.filter
      (fun ik : Fin (CubeRounding.side n d) × Fin (CubeRounding.side n d) =>
        physicalA ik.1 ik.2 = node)).card ≤ κphysical * CubeRounding.side n d)
    (hPhysicalB : ∀ node, (Finset.univ.filter
      (fun kj : Fin (CubeRounding.side n d) × Fin (CubeRounding.side n d) =>
        physicalB kj.1 kj.2 = node)).card ≤ κphysical * CubeRounding.side n d)
    (hPhysicalOut : ∀ node, (Finset.univ.filter
      (fun ij : Fin (CubeRounding.side n d) × Fin (CubeRounding.side n d) =>
        physicalOut ij.1 ij.2 = node)).card ≤ κoutput * CubeRounding.side n d) :
    ∃ physical : MatrixAlgorithm.{u,u,u,u} (CubeRounding.side n d)
        (CubeRounding.side n d) (CubeRounding.side n d) (CubeRounding.side n d) S physicalA physicalB,
      physical.ownerOut = physicalOut ∧ physical.OutputBound (κoutput * CubeRounding.side n d) ∧
      physical.WordBound (6 * (2 * e + C + 15)) ∧
      physical.rounds ≤ compressionConstant κphysical κ κoutput a b C *
        CubeRounding.slots n d * time * (layers.length + 1) := by
  classical
  let t := CubeRounding.blocks n d
  let K := CubeRounding.side n d
  let s := CubeRounding.slots n d
  have hnpos : 0 < n := by omega
  have ht : 0 < t := CubeRounding.blocks_pos hd hdn
  have hpack : t ^ 3 * d ≤ n := CubeRounding.pack hd hdn
  let coord : NDNReduction.Packing.Row t d ≃ Fin K := finProdFinEquiv
  let virtualOwner : Fin K → Fin K → Fin n := fun i j =>
    NDNReduction.Packing.balancedOwner hnpos (coord.symm i) (coord.symm j)
  have hv (node : Fin n) :
      (Finset.univ.filter (fun ij : Fin K × Fin K => virtualOwner ij.1 ij.2 = node)).card ≤ d :=
    (pull_owner_load_le coord.symm (NDNReduction.Packing.balancedOwner hnpos) node).trans
      (NDNReduction.Packing.balancedOwner_load_le_d hnpos ht hd hpack node)
  obtain ⟨virtual, hvword, hvout, hvtime⟩ := packed_algorithm_exists (t := t) oracle hn hd hdn ht hpack hlarge
    1 a b C e ha hb halphabet hscalar hobservation virtualOwner virtualOwner
    (fun node => by rw [Nat.one_mul]; exact hv node)
    (fun node => by rw [Nat.one_mul]; exact hv node)
  have hvout' : virtual.OutputBound d := fun node => (hvout node).trans (rounded_output_ceiling_le hd hdn)
  have hsorts := SortingProtocol.sorts_of_sorts_keys
    (OnlineProtocol.recordKey (n := K) (Label := Fin n) (Value := Fin n × virtual.Payload)) layers hkeys
  obtain ⟨physical, howner, hout, hword, htime⟩ := algorithm_exists
    (d := d) (κphysical := κphysical) (κvirtual := 1) (κoutput := κoutput)
    (e := e) (w := e + C + 4) virtual hn (CubeRounding.side_le_n hd hdn)
    (rounded_slots_pos n d) (rounded_slots_le hnpos) (CubeRounding.word_scale hd hdn hside)
    (CubeRounding.placement hd hdn) (CubeRounding.placement_injective hd hdn)
    layers hsorts hscalar hvword
    (fun node => by rw [Nat.one_mul]; exact hv node)
    (fun node => by rw [Nat.one_mul]; exact hv node) hvout'
    physicalA physicalB physicalOut hPhysicalA hPhysicalB hPhysicalOut
  refine ⟨physical, howner, hout, ?_, ?_⟩
  · have heq : 6 * (e + (e + C + 4) + 11) = 6 * (2 * e + C + 15) := by omega
    rw [heq] at hword
    exact hword
  · have hpacked := oracle.packed_preprocessing_absorbed hn hd hlarge a b C t ha hb ht hpack
      halphabet hobservation
    have hdt : d ≤ t * d := by simpa using Nat.mul_le_mul_right d (show 1 ≤ t by omega)
    have hdtime : d ≤ 32 * b * C * time := hdt.trans hpacked
    have hbound := simulation_cost_bound K s d time virtual.rounds
      (NDNReduction.costConstant 1 κ a b C) (32 * b * C) κphysical κoutput layers.length
      (rounded_side_le_slots_mul hd hdn) hdtime hvtime
    simp only [Nat.mul_one] at htime
    exact htime.trans hbound

end RectangularMM.NDNCompression
