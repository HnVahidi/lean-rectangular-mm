module

public import RectangularMM.NDNCompressionData
public import RectangularMM.MainLowerBounds
public import RectangularMM.SquarePadding

@[expose] public section

/-! # Constant-multiplicity square algorithm resizing
Only independent original entries are routed. Padded zeros are computed
locally. Actual grouped execution simulates every virtual round in s squared
rounds, and all startup and finalization traffic is explicitly charged.
-/

open scoped BigOperators

universe u

namespace RectangularMM.SquareResizing

open Network NDNCompression

abbrev Word (n K : ℕ) (S Message : Type u) :=
  (Entry K × S) ⊕ (GroupedExecution.Tag (Fin n) Message ⊕ ((Fin K × Fin K) × S))

def encodeStartup {n K : ℕ} {S Message : Type u} (p : Entry K × S) : Word n K S Message := .inl p
def decodeStartup {n K : ℕ} {S Message : Type u} : Word n K S Message → Option (Entry K × S)
  | .inl p => some p
  | _ => none
def encodeGrouped {n K : ℕ} {S Message : Type u} (p : GroupedExecution.Tag (Fin n) Message) :
    Word n K S Message := .inr (.inl p)
def decodeGrouped {n K : ℕ} {S Message : Type u} : Word n K S Message →
    Option (GroupedExecution.Tag (Fin n) Message)
  | .inr (.inl p) => some p
  | _ => none
def encodeFinal {n K : ℕ} {S Message : Type u} (p : (Fin K × Fin K) × S) : Word n K S Message := .inr (.inr p)
def decodeFinal {n K : ℕ} {S Message : Type u} : Word n K S Message → Option ((Fin K × Fin K) × S)
  | .inr (.inr p) => some p
  | _ => none

theorem decode_encodeStartup {n K : ℕ} {S Message : Type u} (p : Entry K × S) :
    decodeStartup (encodeStartup (n := n) (Message := Message) p) = some p := rfl
theorem decode_encodeGrouped {n K : ℕ} {S Message : Type u} (p : GroupedExecution.Tag (Fin n) Message) :
    decodeGrouped (K := K) (encodeGrouped (K := K) (S := S) p) = some p := rfl
theorem decode_encodeFinal {n K : ℕ} {S Message : Type u} (p : (Fin K × Fin K) × S) :
    decodeFinal (encodeFinal (n := n) (Message := Message) p) = some p := rfl

variable {n K s : ℕ} {S : Type u} [Semiring S]
    {virtualA virtualB : Fin K → Fin K → Fin n}

noncomputable def startupCode (algorithm : MatrixAlgorithm.{u,u,u,u} n K K K S virtualA virtualB)
    (placement : Fin n → Fin K × Fin s) (physicalA physicalB : Fin K → Fin K → Fin K)
    {routingTime : ℕ} (slot : Entry K → Fin routingTime) :
    Program (Fin K) (ScheduledProtocol.Lookup (Entry K) S) (ScheduledProtocol.State (Entry K) S)
      (Word n K S algorithm.Payload) (GroupedExecution.Owned (Fin n) algorithm.View) routingTime :=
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
      (ScheduledProtocol.State (Fin K × Fin K) S) (Word n K S algorithm.Payload)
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
    (hn : 1 < n) (hK : K ≤ n)
    (hscalar : Fintype.card S ≤ n ^ e) (hmessage : Fintype.card Message ≤ n ^ w) :
    Fintype.card (Word n K S Message) ≤ n ^ (e + w + 4) := by
  let R := n ^ (e + w + 2)
  have hnpos : 0 < n := by omega
  have he : 1 ≤ n ^ e := by have h : 0 < n ^ e := Nat.pow_pos hnpos; omega
  have hw : 1 ≤ n ^ w := by have h : 0 < n ^ w := Nat.pow_pos hnpos; omega
  have hsR : n ^ 2 * Fintype.card S ≤ R := by
    apply (Nat.mul_le_mul_left (n ^ 2) hscalar).trans
    have h := Nat.mul_le_mul_left (n ^ 2 * n ^ e) hw
    simpa only [Nat.mul_one, ← pow_add, R, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  have hpR : n ^ 2 * Fintype.card Message ≤ R := by
    apply (Nat.mul_le_mul_left (n ^ 2) hmessage).trans
    have h := Nat.mul_le_mul_left (n ^ 2 * n ^ w) he
    simpa only [Nat.mul_one, ← pow_add, R, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  have hk := Nat.mul_le_mul_right (Fintype.card S) (Nat.mul_self_le_mul_self hK)
  have hcard : Fintype.card (Word n K S Message) =
      (K*K+K*K) * Fintype.card S +
        (n*n*Fintype.card Message + K*K*Fintype.card S) := by
    simp only [Word, Entry, GroupedExecution.Tag, Fintype.card_sum,
      Fintype.card_prod, Fintype.card_fin]
    ring
  have htotal : Fintype.card (Word n K S Message) ≤ 4 * R := by
    rw [hcard]
    nlinarith only [hk, hsR, hpR]
  have hn2 : 4 ≤ n ^ 2 := by nlinarith
  calc
    _ ≤ 4 * R := htotal
    _ ≤ n ^ 2 * R := Nat.mul_le_mul_right R hn2
    _ = _ := by dsimp [R]; rw [← pow_add]; congr 1; omega

/-- Compress a genuine virtual algorithm with an actual pair-slot simulation.
All input and output traffic is paid for; no sorting prerequisite is needed. -/
theorem grouped_algorithm_exists [Fintype S] {κphysical κvirtual κvirtualOut κoutput e w : ℕ}
    (algorithm : MatrixAlgorithm.{u,u,u,u} n K K K S virtualA virtualB)
    (hn : 1 < n) (hK : K ≤ n) (hscale : n ≤ K ^ 2)
    (placement : Fin n → Fin K × Fin s) (hplacement : Function.Injective placement)
    (hscalar : Fintype.card S ≤ n ^ e) (hword : algorithm.WordBound w)
    (hVirtualA : ∀ node, (Finset.univ.filter
      (fun ik : Fin K × Fin K => virtualA ik.1 ik.2 = node)).card ≤ κvirtual * n)
    (hVirtualB : ∀ node, (Finset.univ.filter
      (fun kj : Fin K × Fin K => virtualB kj.1 kj.2 = node)).card ≤ κvirtual * n)
    (hVirtualOut : algorithm.OutputBound (κvirtualOut * n))
    (physicalA physicalB physicalOut : Fin K → Fin K → Fin K)
    (hPhysicalA : ∀ node, (Finset.univ.filter
      (fun ik : Fin K × Fin K => physicalA ik.1 ik.2 = node)).card ≤ κphysical * K)
    (hPhysicalB : ∀ node, (Finset.univ.filter
      (fun kj : Fin K × Fin K => physicalB kj.1 kj.2 = node)).card ≤ κphysical * K)
    (hPhysicalOut : ∀ node, (Finset.univ.filter
      (fun ij : Fin K × Fin K => physicalOut ij.1 ij.2 = node)).card ≤ κoutput * K) :
    ∃ physical : MatrixAlgorithm.{u,u,u,u} K K K K S physicalA physicalB,
      physical.ownerOut = physicalOut ∧ physical.OutputBound (κoutput * K) ∧
      physical.WordBound (2 * (e + w + 4)) ∧
      physical.rounds ≤ 2 * (2 * κphysical * K + 2 * s * κvirtual * n) +
        (algorithm.rounds * (s * s) +
          2 * (s * (κvirtualOut * n) + κoutput * K)) := by
  classical
  let : Fintype algorithm.Payload := algorithm.payloadFinite
  let Din := 2 * κphysical * K + 2 * s * κvirtual * n
  let Dout := s * (κvirtualOut * n) + κoutput * K
  obtain ⟨inputSlot, hinputSlot⟩ := StaticRouting.exists_schedule (entryOwner physicalA physicalB)
    (startupDestination placement virtualA virtualB) Din
    (fun node => by
      have h := (entry_owner_load physicalA physicalB hPhysicalA hPhysicalB node).trans
        (Nat.le_add_right (2 * (κphysical * K)) (2 * s * κvirtual * n))
      simpa only [Din, Nat.mul_assoc] using h)
    (fun node => (startup_destination_load placement hplacement virtualA virtualB hVirtualA hVirtualB node).trans
      (Nat.le_add_left _ _))
  obtain ⟨outputSlot, houtputSlot⟩ := StaticRouting.exists_schedule (finalSource placement algorithm.ownerOut)
    (fun ij => physicalOut ij.1 ij.2) Dout
    (fun node => (final_source_load placement hplacement algorithm.ownerOut hVirtualOut node).trans (Nat.le_add_right _ _))
    (fun node => (hPhysicalOut node).trans (Nat.le_add_left _ _))
  let grouped := (GroupedExecution.groupedProgram algorithm.program placement).mapPayload
    (encodeGrouped (K := K) (S := S)) decodeGrouped
  let total := (startupCode algorithm placement physicalA physicalB inputSlot).seq
    (grouped.seq (finalCode algorithm placement physicalOut outputSlot))
  have hexec (A B : Matrix (Fin K) (Fin K) S) :
      ∃ run : total.Execution (ScheduledProtocol.sourceView (entryOwner physicalA physicalB) (entryValue A B)),
        ∀ node i j, physicalOut i j = node → run.output node i j = (A * B) i j := by
    let start := startupExecution algorithm placement physicalA physicalB inputSlot hinputSlot A B
    have hstart := startupExecution_correct algorithm placement physicalA physicalB inputSlot hinputSlot A B
    let middle := ((GroupedExecution.groupedExecution algorithm.program placement hplacement
      (algorithm.execute A B)).mapPayload (encodeGrouped (K := K) (S := S)) decodeGrouped decode_encodeGrouped).rebaseViews hstart
    have hm : middle.output = GroupedExecution.ownedValues placement (algorithm.execute A B).output := by
      funext node
      rw [Program.Execution.rebaseViews_output, Program.Execution.mapPayload_output]
      exact congrFun (GroupedExecution.groupedExecution_output algorithm.program placement hplacement (algorithm.execute A B)) node
    let final := finalExecution algorithm placement physicalOut outputSlot houtputSlot A B middle.output hm
    refine ⟨Program.Execution.seq start (Program.Execution.seq middle final), ?_⟩
    intro node i j hij
    rw [Program.Execution.seq_output, Program.Execution.seq_output]
    exact finalExecution_correct algorithm placement physicalOut outputSlot houtputSlot A B middle.output hm node i j hij
  let physical : MatrixAlgorithm.{u,u,u,u} K K K K S physicalA physicalB := {
    View := ScheduledProtocol.Lookup (Entry K) S
    State := ScheduledProtocol.State (Entry K) S ×
      (GroupedExecution.PrefixState (Fin n) algorithm.State algorithm.Payload algorithm.rounds ×
        ScheduledProtocol.State (Fin K × Fin K) S)
    Payload := Word n K S algorithm.Payload
    payloadFinite := inferInstance
    rounds := 2 * Din + (algorithm.rounds * (s * s) + 2 * Dout)
    ownerOut := physicalOut
    initialView := fun A B => ScheduledProtocol.sourceView (entryOwner physicalA physicalB) (entryValue A B)
    locality := startup_locality physicalA physicalB
    program := total
    execute := fun A B => Classical.choose (hexec A B)
    correct := fun A B => Classical.choose_spec (hexec A B)
  }
  refine ⟨physical, rfl, hPhysicalOut, ?_, le_rfl⟩
  apply (word_card_bound hn hK hscalar hword).trans
  calc
    n ^ (e + w + 4) ≤ (K ^ 2) ^ (e + w + 4) := Nat.pow_le_pow_left hscale _
    _ = K ^ (2 * (e + w + 4)) := by rw [← pow_mul]


section Padding

def pad {m N : ℕ} {S : Type*} [Zero S] (A : Matrix (Fin m) (Fin m) S) :
    Matrix (Fin N) (Fin N) S := fun i j =>
  if hi : i.val < m then if hj : j.val < m then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else 0

def crop {m N : ℕ} {S : Type*} (hmN : m ≤ N) (A : Matrix (Fin N) (Fin N) S) :
    Matrix (Fin m) (Fin m) S := fun i j => A (Fin.castLE hmN i) (Fin.castLE hmN j)

theorem crop_pad_mul {m N : ℕ} {S : Type*} [Semiring S] (hmN : m ≤ N)
    (A B : Matrix (Fin m) (Fin m) S) : crop hmN (pad A * pad B) = A * B := by
  classical
  ext i j
  let f : ℕ → S := fun k => if h : k < m then A i ⟨k, h⟩ * B ⟨k, h⟩ j else 0
  have hterm (k : Fin N) :
      pad A (Fin.castLE hmN i) k * pad B k (Fin.castLE hmN j) = f k.val := by
    by_cases hk : k.val < m <;> simp [pad, f, Fin.val_castLE, i.isLt, j.isLt, hk]
  calc
    _ = ∑ k : Fin N, f k.val := by
      change (∑ k : Fin N, pad A (Fin.castLE hmN i) k * pad B k (Fin.castLE hmN j)) = _
      exact Finset.sum_congr rfl (fun k _ => hterm k)
    _ = ∑ k ∈ Finset.range N, f k := Fin.sum_univ_eq_sum_range f N
    _ = ∑ k ∈ Finset.range m, f k := by
      symm
      apply Finset.sum_subset (Finset.range_mono hmN)
      intro k _ hk
      simp only [Finset.mem_range] at hk
      simp [f, hk]
    _ = ∑ k : Fin m, f k.val := (Fin.sum_univ_eq_sum_range f m).symm
    _ = (A * B) i j := by simp [f, Matrix.mul_apply]

def restrictedOwner {m N nodes : ℕ} (hmN : m ≤ N)
    (owner : Fin N → Fin N → Fin nodes) : Fin m → Fin m → Fin nodes :=
  fun i j => owner (Fin.castLE hmN i) (Fin.castLE hmN j)

theorem restrictedOwner_load {m N nodes L : ℕ} (hmN : m ≤ N)
    (owner : Fin N → Fin N → Fin nodes)
    (howner : ∀ node, (Finset.univ.filter
      (fun ij : Fin N × Fin N => owner ij.1 ij.2 = node)).card ≤ L)
    (node : Fin nodes) : (Finset.univ.filter
      (fun ij : Fin m × Fin m => restrictedOwner hmN owner ij.1 ij.2 = node)).card ≤ L := by
  classical
  apply (Finset.card_le_card_of_injOn
    (fun ij : Fin m × Fin m => (Fin.castLE hmN ij.1, Fin.castLE hmN ij.2)) ?_ ?_).trans (howner node)
  · intro ij hij
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hij).2⟩
  · intro ij _ kl _ he
    apply Prod.ext
    · apply Fin.ext
      exact congrArg (fun p : Fin N × Fin N => p.1.val) he
    · apply Fin.ext
      exact congrArg (fun p : Fin N × Fin N => p.2.val) he

theorem pad_owned_agree {m N nodes : ℕ} {S : Type*} [Zero S]
    (hmN : m ≤ N) (owner : Fin N → Fin N → Fin nodes)
    (A A' : Matrix (Fin m) (Fin m) S) (node : Fin nodes)
    (hA : ∀ i j, restrictedOwner hmN owner i j = node → A i j = A' i j) :
    ∀ i j, owner i j = node → pad A i j = pad A' i j := by
  intro i j hij
  by_cases hi : i.val < m
  · by_cases hj : j.val < m
    · have ho : restrictedOwner hmN owner ⟨i.val, hi⟩ ⟨j.val, hj⟩ = node := hij
      simpa only [pad, dite_eq_left hi, dite_eq_left hj] using hA _ _ ho
    · simp only [pad, dite_eq_left hi, dite_eq_right hj]
  · simp only [pad, dite_eq_right hi]

/-- The original virtual square program receives locally padded inputs and
returns cropped outputs. Padded zeros need no communication or private data. -/
noncomputable def cropAlgorithm {m N : ℕ} {S : Type u} [Semiring S]
    {ownerA ownerB : Fin N → Fin N → Fin N} (hmN : m ≤ N)
    (algorithm : MatrixAlgorithm.{u,u,u,u} N N N N S ownerA ownerB) :
    MatrixAlgorithm.{u,u,u,u} N m m m S (restrictedOwner hmN ownerA) (restrictedOwner hmN ownerB) where
  View := algorithm.View
  State := algorithm.State
  Payload := algorithm.Payload
  payloadFinite := algorithm.payloadFinite
  rounds := algorithm.rounds
  ownerOut := restrictedOwner hmN algorithm.ownerOut
  initialView A B := algorithm.initialView (pad A) (pad B)
  locality A A' B B' node hA hB := algorithm.locality _ _ _ _ node
    (pad_owned_agree hmN ownerA A A' node hA) (pad_owned_agree hmN ownerB B B' node hB)
  program := algorithm.program.mapOutput (fun _ result => crop hmN result)
  execute A B := (algorithm.execute (pad A) (pad B)).mapOutput (fun _ result => crop hmN result)
  correct A B node i j hij :=
    (algorithm.correct (pad A) (pad B) node (Fin.castLE hmN i) (Fin.castLE hmN j) hij).trans
      (congrArg (fun result => result i j) (crop_pad_mul hmN A B))

def slots (N m : ℕ) : ℕ := BlockPadding.blockCount N m

def placement {N m : ℕ} (hm : 0 < m) : Fin N → Fin m × Fin (slots N m) := fun v =>
  (⟨v.val % m, Nat.mod_lt _ hm⟩,
   ⟨v.val / m, (Nat.div_lt_iff_lt_mul hm).mpr
     (v.isLt.trans_le (BlockPadding.cover_and_size N m (Nat.zero_lt_of_lt v.isLt) hm).1)⟩)

theorem placement_injective {N m : ℕ} (hm : 0 < m) : Function.Injective (placement (N := N) hm) := by
  intro v w he
  have hmod := congrArg (fun p : Fin m × Fin (slots N m) => p.1.val) he
  have hdiv := congrArg (fun p : Fin m × Fin (slots N m) => p.2.val) he
  apply Fin.ext
  change v.val % m = w.val % m at hmod
  change v.val / m = w.val / m at hdiv
  have hv := Nat.mod_add_div v.val m
  have hw := Nat.mod_add_div w.val m
  rw [hmod, hdiv] at hv
  omega

theorem slots_le {N m c : ℕ} (hN : 0 < N) (hm : 0 < m) (hNm : N ≤ c * m) :
    slots N m ≤ c := by
  have hlt : N - 1 < c * m := by omega
  have hdiv := (Nat.div_lt_iff_lt_mul hm).mpr hlt
  dsimp [slots, BlockPadding.blockCount]
  omega

def resizeConstant (c κphysical κvirtual κvirtualOut κoutput : ℕ) : ℕ :=
  4 * κphysical + (4 * κvirtual + 2 * κvirtualOut) * (c * c) + 2 * κoutput

/-- Every target dimension m is supported when an N-sized algorithm exists
with m≤N≤c*m. Only independent m-by-m inputs are routed, the same algebra is
retained, and output owners can be any prescribed balanced public assignment. -/
theorem exists_resized_algorithm {m N c κphysical κvirtual κvirtualOut κoutput e w : ℕ}
    {S : Type u} [Semiring S] [Fintype S] {ownerA ownerB : Fin N → Fin N → Fin N}
    (algorithm : MatrixAlgorithm.{u,u,u,u} N N N N S ownerA ownerB)
    (hm : 2 ≤ m) (hmN : m ≤ N) (hNm : N ≤ c * m) (hscale : N ≤ m ^ 2)
    (hscalar : Fintype.card S ≤ N ^ e) (hword : algorithm.WordBound w)
    (hA : ∀ node, (Finset.univ.filter (fun ij : Fin N × Fin N => ownerA ij.1 ij.2 = node)).card ≤ κvirtual * N)
    (hB : ∀ node, (Finset.univ.filter (fun ij : Fin N × Fin N => ownerB ij.1 ij.2 = node)).card ≤ κvirtual * N)
    (hOut : algorithm.OutputBound (κvirtualOut * N))
    (physicalA physicalB physicalOut : Fin m → Fin m → Fin m)
    (hPhysicalA : ∀ node, (Finset.univ.filter
      (fun ij : Fin m × Fin m => physicalA ij.1 ij.2 = node)).card ≤ κphysical * m)
    (hPhysicalB : ∀ node, (Finset.univ.filter
      (fun ij : Fin m × Fin m => physicalB ij.1 ij.2 = node)).card ≤ κphysical * m)
    (hPhysicalOut : ∀ node, (Finset.univ.filter
      (fun ij : Fin m × Fin m => physicalOut ij.1 ij.2 = node)).card ≤ κoutput * m) :
    ∃ physical : MatrixAlgorithm.{u,u,u,u} m m m m S physicalA physicalB,
      physical.ownerOut = physicalOut ∧ physical.OutputBound (κoutput * m) ∧
      physical.WordBound (2 * (e + w + 4)) ∧
      physical.rounds ≤ resizeConstant c κphysical κvirtual κvirtualOut κoutput * m +
        (c * c) * algorithm.rounds := by
  let cropped := cropAlgorithm hmN algorithm
  have hmpos : 0 < m := by omega
  obtain ⟨physical, ho, hb, hw, ht⟩ := grouped_algorithm_exists cropped (by omega) hmN hscale
    (placement hmpos) (placement_injective hmpos) hscalar hword
    (restrictedOwner_load hmN ownerA hA) (restrictedOwner_load hmN ownerB hB)
    (restrictedOwner_load hmN algorithm.ownerOut hOut)
    physicalA physicalB physicalOut hPhysicalA hPhysicalB hPhysicalOut
  have hs := slots_le (by omega : 0 < N) hmpos hNm
  have hsN : slots N m * N ≤ c * c * m := by
    have h := Nat.mul_le_mul hs hNm
    nlinarith only [h]
  have hweighted := Nat.mul_le_mul_left (4 * κvirtual + 2 * κvirtualOut) hsN
  have hr := Nat.mul_le_mul_left algorithm.rounds (Nat.mul_self_le_mul_self hs)
  refine ⟨physical, ho, hb, hw, ht.trans ?_⟩
  change 2 * (2 * κphysical * m + 2 * slots N m * κvirtual * N) +
    (algorithm.rounds * (slots N m * slots N m) +
      2 * (slots N m * (κvirtualOut * N) + κoutput * m)) ≤ _
  dsimp [resizeConstant]
  nlinarith only [hweighted, hr]

/-- A real square algorithm cannot have sublinear time under the polynomial
alphabet assumptions. This derived inequality absorbs the resizing startup
and finalization term; it is not supplied as an extra algorithm premise. -/
theorem square_dimension_le_rounds {N κ a b C : ℕ} {S : Type u} [Semiring S] [Fintype S]
    {ownerA ownerB : Fin N → Fin N → Fin N}
    (algorithm : MatrixAlgorithm.{u,u,u,u} N N N N S ownerA ownerB)
    (hN : 1 < N) (hlarge : 8 * κ * κ ≤ N)
    (hA : ∀ node, (Finset.univ.filter (fun ij : Fin N × Fin N => ownerA ij.1 ij.2 = node)).card ≤ κ * N)
    (hB : ∀ node, (Finset.univ.filter (fun ij : Fin N × Fin N => ownerB ij.1 ij.2 = node)).card ≤ κ * N)
    (ha : 0 < a) (hb : 0 < b) (halphabet : N ^ a ≤ Fintype.card S ^ b)
    (hword : algorithm.WordBound C) : N ≤ 4 * b * (C + 2) * algorithm.rounds := by
  have h := dnd_algorithm_round_bound algorithm hN (by omega) le_rfl hlarge hA hB ha hb halphabet hword
  have haN := Nat.mul_le_mul_right (N * N) (show 1 ≤ a by omega)
  have hmul : N * N ≤ (4 * b * (C + 2) * algorithm.rounds) * N := by
    nlinarith only [h, haN]
  exact Nat.le_of_mul_le_mul_right hmul (by omega)

/-- The same algebra and value set retain polynomial lower and upper growth
after resizing. This does not identify different members of an algebra family. -/
theorem alphabet_transfer {m N q a b e : ℕ} (hmN : m ≤ N) (hscale : N ≤ m ^ 2)
    (hlower : N ^ a ≤ q ^ b) (hupper : q ≤ N ^ e) :
    m ^ a ≤ q ^ b ∧ q ≤ m ^ (2 * e) := by
  refine ⟨(Nat.pow_le_pow_left hmN a).trans hlower, ?_⟩
  calc
    q ≤ N ^ e := hupper
    _ ≤ (m ^ 2) ^ e := Nat.pow_le_pow_left hscale e
    _ = m ^ (2 * e) := (pow_mul _ _ _).symm

end Padding

end RectangularMM.SquareResizing
