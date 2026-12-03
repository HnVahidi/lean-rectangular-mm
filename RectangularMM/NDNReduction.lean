module

public import RectangularMM.NDNReductionPacking
public import RectangularMM.Sequential
public import RectangularMM.ProgramAdapters
public import RectangularMM.PayloadEncoding

@[expose] public section

/-! # Operational packed NDN-to-square reduction on the same n processors

For t³d≤n, the original triple packing is embedded into exactly n oracle rows
and columns, with public zeros elsewhere. Input replicas and partial products
are routed by actual static programs. All added communication is paid for and
bounded by the oracle's independently established information lower bound.
-/

open scoped BigOperators

universe u

namespace RectangularMM.NDNReduction

open Packing Network

abbrev Word (t d : ℕ) (S Payload : Type u) :=
  (Input t d × S) ⊕ (Payload ⊕ (Partial t d × S))

def encodeInput {t d : ℕ} {S Payload : Type u} (p : Input t d × S) : Word t d S Payload := .inl p
def decodeInput {t d : ℕ} {S Payload : Type u} : Word t d S Payload → Option (Input t d × S)
  | .inl p => some p
  | .inr _ => none
def encodeOracle {t d : ℕ} {S Payload : Type u} (p : Payload) : Word t d S Payload := .inr (.inl p)
def decodeOracle {t d : ℕ} {S Payload : Type u} : Word t d S Payload → Option Payload
  | .inr (.inl p) => some p
  | _ => none
def encodeOutput {t d : ℕ} {S Payload : Type u} (p : Partial t d × S) : Word t d S Payload := .inr (.inr p)
def decodeOutput {t d : ℕ} {S Payload : Type u} : Word t d S Payload → Option (Partial t d × S)
  | .inr (.inr p) => some p
  | _ => none

theorem decode_encodeInput {t d : ℕ} {S Payload : Type u} (p : Input t d × S) :
    decodeInput (encodeInput (Payload := Payload) p) = some p := rfl
theorem decode_encodeOracle {t d : ℕ} {S Payload : Type u} (p : Payload) :
    decodeOracle (encodeOracle (t := t) (d := d) (S := S) p) = some p := rfl
theorem decode_encodeOutput {t d : ℕ} {S Payload : Type u} (p : Partial t d × S) :
    decodeOutput (encodeOutput (Payload := Payload) p) = some p := rfl

/-- Interpret the received real slots as the oracle's raw input. Unused rows
and columns are public zeros, generated only at their declared input owners. -/
noncomputable def oracleInputView {n t d : ℕ} {S : Type u} [Zero S]
    (hpack : t ^ 3 * d ≤ n) (ownerA : Fin n → Fin d → Fin n)
    (ownerB : Fin d → Fin n → Fin n) (node : Fin n)
    (received : ScheduledProtocol.Lookup (Input t d) S) : RawView n d S := by
  classical
  exact
    (fun ik => if ownerA ik.1 ik.2 = node then
      if h : ∃ x, embed hpack x = ik.1 then received (.inl (Classical.choose h, ik.2)) else some 0
      else none,
     fun kj => if ownerB kj.1 kj.2 = node then
      if h : ∃ x, embed hpack x = kj.2 then received (.inr (kj.1, Classical.choose h)) else some 0
      else none)

theorem oracleInputView_correct {n t d routingTime : ℕ} {S : Type u} [Semiring S]
    (hpack : t ^ 3 * d ≤ n) (squareA squareB : Row t d → Row t d → Fin n)
    (ownerA : Fin n → Fin d → Fin n) (ownerB : Fin d → Fin n → Fin n)
    (slot : Input t d → Fin routingTime)
    (hlegal : StaticRouting.LegalOn Finset.univ (inputSource squareA squareB)
      (inputDestination hpack ownerA ownerB) slot)
    (A B : Matrix (Row t d) (Row t d) S) (node : Fin n) :
    oracleInputView hpack ownerA ownerB node
      ((ScheduledProtocol.execution (inputSource squareA squareB)
        (inputDestination hpack ownerA ownerB) slot hlegal (inputValue A B)).output node) =
      rawView ownerA ownerB (left hpack A) (right hpack B) node := by
  classical
  apply Prod.ext
  · funext ik
    by_cases ho : ownerA ik.1 ik.2 = node
    · by_cases hx : ∃ x, embed hpack x = ik.1
      · have he := Classical.choose_spec hx
        have hdest : inputDestination hpack ownerA ownerB (.inl (Classical.choose hx, ik.2)) = node := by
          change ownerA (embed hpack (Classical.choose hx)) ik.2 = node
          rwa [he]
        have hv : left hpack A ik.1 ik.2 = packedLeft (R := Fin t) A (Classical.choose hx) ik.2 := by
          exact (congrArg (fun i => left hpack A i ik.2) he).symm.trans (left_at hpack A _ _)
        simp only [oracleInputView, rawView, ite_eq_left ho, dite_eq_left hx]
        rw [ScheduledProtocol.output_exact, ite_eq_left hdest, hv]
        rfl
      · simp only [oracleInputView, rawView, ite_eq_left ho, dite_eq_right hx,
          left_outside hpack A ik.1 ik.2 hx]
    · simp only [oracleInputView, rawView, ite_eq_right ho]
  · funext kj
    by_cases ho : ownerB kj.1 kj.2 = node
    · by_cases hx : ∃ x, embed hpack x = kj.2
      · have he := Classical.choose_spec hx
        have hdest : inputDestination hpack ownerA ownerB (.inr (kj.1, Classical.choose hx)) = node := by
          change ownerB kj.1 (embed hpack (Classical.choose hx)) = node
          rwa [he]
        have hv : right hpack B kj.1 kj.2 = packedRight (P := Fin t) B kj.1 (Classical.choose hx) := by
          exact (congrArg (fun j => right hpack B kj.1 j) he).symm.trans (right_at hpack B _ _)
        simp only [oracleInputView, rawView, ite_eq_left ho, dite_eq_left hx]
        rw [ScheduledProtocol.output_exact, ite_eq_left hdest, hv]
        rfl
      · simp only [oracleInputView, rawView, ite_eq_left ho, dite_eq_right hx,
          right_outside hpack B kj.2 kj.1 hx]
    · simp only [oracleInputView, rawView, ite_eq_right ho]

def initialView {n t d : ℕ} {S : Type u} [Semiring S]
    (squareA squareB : Row t d → Row t d → Fin n)
    (A B : Matrix (Row t d) (Row t d) S) : Fin n → ScheduledProtocol.Lookup (Input t d) S :=
  ScheduledProtocol.sourceView (inputSource squareA squareB) (inputValue A B)

theorem initialView_locality {n t d : ℕ} {S : Type u} [Semiring S]
    (squareA squareB : Row t d → Row t d → Fin n)
    (A A' B B' : Matrix (Row t d) (Row t d) S) (node : Fin n)
    (hA : ∀ i k, squareA i k = node → A i k = A' i k)
    (hB : ∀ k j, squareB k j = node → B k j = B' k j) :
    initialView squareA squareB A B node = initialView squareA squareB A' B' node := by
  apply ScheduledProtocol.sourceView_locality
  intro p hp
  rcases p with ⟨x, k⟩ | ⟨k, x⟩
  · exact hA _ _ hp
  · exact hB _ _ hp

variable {n t d time κ : ℕ} {S State Payload : Type u} [Semiring S]

noncomputable def inputCode (oracle : Oracle n d time κ S State Payload)
    (hpack : t ^ 3 * d ≤ n) (squareA squareB : Row t d → Row t d → Fin n)
    {routingTime : ℕ} (slot : Input t d → Fin routingTime) :
    Program (Fin n) (ScheduledProtocol.Lookup (Input t d) S)
      (ScheduledProtocol.State (Input t d) S) (Word t d S Payload) (RawView n d S) routingTime :=
  ((ScheduledProtocol.program (inputSource squareA squareB)
    (inputDestination hpack oracle.ownerA oracle.ownerB) slot).mapOutput
      (oracleInputView hpack oracle.ownerA oracle.ownerB)).mapPayload encodeInput decodeInput

noncomputable def inputExecution (oracle : Oracle n d time κ S State Payload)
    (hpack : t ^ 3 * d ≤ n) (squareA squareB : Row t d → Row t d → Fin n)
    {routingTime : ℕ} (slot : Input t d → Fin routingTime)
    (hlegal : StaticRouting.LegalOn Finset.univ (inputSource squareA squareB)
      (inputDestination hpack oracle.ownerA oracle.ownerB) slot)
    (A B : Matrix (Row t d) (Row t d) S) :
    (inputCode oracle hpack squareA squareB slot).Execution (initialView squareA squareB A B) :=
  ((ScheduledProtocol.execution (inputSource squareA squareB)
    (inputDestination hpack oracle.ownerA oracle.ownerB) slot hlegal (inputValue A B)).mapOutput
      (oracleInputView hpack oracle.ownerA oracle.ownerB)).mapPayload encodeInput decodeInput decode_encodeInput

theorem inputExecution_correct (oracle : Oracle n d time κ S State Payload)
    (hpack : t ^ 3 * d ≤ n) (squareA squareB : Row t d → Row t d → Fin n)
    {routingTime : ℕ} (slot : Input t d → Fin routingTime)
    (hlegal : StaticRouting.LegalOn Finset.univ (inputSource squareA squareB)
      (inputDestination hpack oracle.ownerA oracle.ownerB) slot)
    (A B : Matrix (Row t d) (Row t d) S) :
    (inputExecution oracle hpack squareA squareB slot hlegal A B).output =
      rawView oracle.ownerA oracle.ownerB (left hpack A) (right hpack B) := by
  funext node
  exact oracleInputView_correct hpack squareA squareB oracle.ownerA oracle.ownerB slot hlegal A B node

noncomputable def partialValue (hpack : t ^ 3 * d ≤ n)
    (A B : Matrix (Row t d) (Row t d) S) (p : Partial t d) : S :=
  (left hpack A * right hpack B) (partialRow hpack p) (partialColumn hpack p)

noncomputable def partialView (hpack : t ^ 3 * d ≤ n) (owner : Fin n → Fin n → Fin n)
    (node : Fin n) (result : Matrix (Fin n) (Fin n) S) : ScheduledProtocol.Lookup (Partial t d) S :=
  fun p => if partialSource hpack owner p = node then some (result (partialRow hpack p) (partialColumn hpack p))
    else none

def finish (ownerSquare : Row t d → Row t d → Fin n) (node : Fin n)
    (received : ScheduledProtocol.Lookup (Partial t d) S) : Matrix (Row t d) (Row t d) S :=
  fun i j => if ownerSquare i j = node then
    ∑ q : Fin t, (received ((i.1, q, j.1), (i.2, j.2))).getD 0
  else 0

noncomputable def outputCode (oracle : Oracle n d time κ S State Payload)
    (hpack : t ^ 3 * d ≤ n) (ownerSquare : Row t d → Row t d → Fin n)
    {routingTime : ℕ} (slot : Partial t d → Fin routingTime) :
    Program (Fin n) (Matrix (Fin n) (Fin n) S) (ScheduledProtocol.State (Partial t d) S)
      (Word t d S Payload) (Matrix (Row t d) (Row t d) S) routingTime :=
  (((ScheduledProtocol.program (partialSource hpack oracle.ownerC) (partialDestination ownerSquare) slot).mapView
    (partialView hpack oracle.ownerC)).mapOutput (finish ownerSquare)).mapPayload encodeOutput decodeOutput

theorem partialView_correct (oracle : Oracle n d time κ S State Payload)
    (hpack : t ^ 3 * d ≤ n) (A B : Matrix (Row t d) (Row t d) S)
    (results : Fin n → Matrix (Fin n) (Fin n) S)
    (hcorrect : ∀ node i j, oracle.ownerC i j = node →
      results node i j = (left hpack A * right hpack B) i j) :
    (fun node => partialView hpack oracle.ownerC node (results node)) =
      ScheduledProtocol.sourceView (partialSource hpack oracle.ownerC) (partialValue hpack A B) := by
  funext node p
  by_cases h : partialSource hpack oracle.ownerC p = node
  · simp only [partialView, ScheduledProtocol.sourceView, ite_eq_left h, Option.some.injEq]
    exact hcorrect node _ _ h
  · simp only [partialView, ScheduledProtocol.sourceView, ite_eq_right h]

noncomputable def outputExecution (oracle : Oracle n d time κ S State Payload)
    (hpack : t ^ 3 * d ≤ n) (ownerSquare : Row t d → Row t d → Fin n)
    {routingTime : ℕ} (slot : Partial t d → Fin routingTime)
    (hlegal : StaticRouting.LegalOn Finset.univ (partialSource hpack oracle.ownerC)
      (partialDestination ownerSquare) slot)
    (A B : Matrix (Row t d) (Row t d) S) (results : Fin n → Matrix (Fin n) (Fin n) S)
    (hcorrect : ∀ node i j, oracle.ownerC i j = node →
      results node i j = (left hpack A * right hpack B) i j) :
    (outputCode oracle hpack ownerSquare slot).Execution results :=
  (((((ScheduledProtocol.execution (partialSource hpack oracle.ownerC) (partialDestination ownerSquare)
    slot hlegal (partialValue hpack A B)).rebaseViews (partialView_correct oracle hpack A B results hcorrect)).mapView
      (partialView hpack oracle.ownerC) results).mapOutput (finish ownerSquare)).mapPayload
        encodeOutput decodeOutput decode_encodeOutput)

theorem outputExecution_correct (oracle : Oracle n d time κ S State Payload)
    (hpack : t ^ 3 * d ≤ n) (ownerSquare : Row t d → Row t d → Fin n)
    {routingTime : ℕ} (slot : Partial t d → Fin routingTime)
    (hlegal : StaticRouting.LegalOn Finset.univ (partialSource hpack oracle.ownerC)
      (partialDestination ownerSquare) slot)
    (A B : Matrix (Row t d) (Row t d) S) (results : Fin n → Matrix (Fin n) (Fin n) S)
    (hcorrect : ∀ node i j, oracle.ownerC i j = node →
      results node i j = (left hpack A * right hpack B) i j)
    (node : Fin n) (i j : Row t d) (howner : ownerSquare i j = node) :
    (outputExecution oracle hpack ownerSquare slot hlegal A B results hcorrect).output node i j = (A * B) i j := by
  dsimp only [outputExecution, outputCode]
  simp only [Program.Execution.mapPayload_output, Program.Execution.mapOutput_output,
    Program.Execution.mapView_output, Program.Execution.rebaseViews_output]
  simp only [finish, ite_eq_left howner]
  rw [reconstruction hpack A B i j]
  apply Finset.sum_congr rfl
  intro q _
  have hdest : partialDestination ownerSquare ((i.1, q, j.1), (i.2, j.2)) = node := howner
  rw [ScheduledProtocol.output_exact, ite_eq_left hdest]
  rfl

def costConstant (κsquare κoracle a b C : ℕ) : ℕ :=
  (4 * κsquare + 4 * κoracle + 4 * a * κoracle + 2) * (32 * b * C) + 1 + 4 * b * C

theorem cost_bound [Fintype S] [Fintype Payload]
    (oracle : Oracle n d time κ S State Payload)
    (hn : 1 < n) (hd : 0 < d) (hlarge : (8 * κ) * (8 * κ) ≤ n)
    (κsquare a b C : ℕ) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (hpack : t ^ 3 * d ≤ n) (halphabet : n ^ a ≤ Fintype.card S ^ b)
    (hobservation : 1 + n * Fintype.card Payload ≤ n ^ C) :
    2 * (2 * κsquare * t * d + 2 * κ * d) +
      (time + 2 * (2 * b * C * time + 2 * a * κ * d + t * d)) ≤
      costConstant κsquare κ a b C * time := by
  have hs := oracle.packed_preprocessing_absorbed hn hd hlarge a b C t ha hb ht
    hpack halphabet hobservation
  have hdtd : d ≤ t * d := by
    simpa using Nat.mul_le_mul_right d (show 1 ≤ t by omega)
  have hsmall := Nat.mul_le_mul_left (4 * κ + 4 * a * κ) hdtd
  have hlarge' := Nat.mul_le_mul_left (4 * κsquare + 4 * κ + 4 * a * κ + 2) hs
  dsimp [costConstant]
  nlinarith only [hsmall, hlarge']

omit [Semiring S] in
theorem word_card_bound [Fintype S] [Fintype Payload]
    {e C : ℕ} (hn : 1 < n) (hdn : d ≤ n) (hpack : t ^ 3 * d ≤ n)
    (hS : Fintype.card S ≤ n ^ e) (hP : Fintype.card Payload ≤ n ^ C) :
    Fintype.card (Word t d S Payload) ≤ n ^ (e + C + 4) := by
  let R := n ^ (e + C + 2)
  have hnpos : 0 < n := by omega
  have hpC : 1 ≤ n ^ C := by have h : 0 < n ^ C := Nat.pow_pos hnpos; omega
  have hpe : 1 ≤ n ^ (e + 2) := by have h : 0 < n ^ (e + 2) := Nat.pow_pos hnpos; omega
  have hpow : n ^ 2 * n ^ e ≤ R := by
    have h := Nat.mul_le_mul_left (n ^ 2 * n ^ e) hpC
    simpa only [Nat.mul_one, ← pow_add, R, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  have hpR : Fintype.card Payload ≤ R := by
    apply hP.trans
    have h := Nat.mul_le_mul_left (n ^ C) hpe
    simpa only [Nat.mul_one, ← pow_add, R, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  have hsR : n ^ 2 * Fintype.card S ≤ R := (Nat.mul_le_mul_left (n ^ 2) hS).trans hpow
  have hi := Nat.mul_le_mul_right (Fintype.card S) (input_card_le hpack)
  have ho := Nat.mul_le_mul_right (Fintype.card S) (partial_card_le hpack)
  have hd := Nat.mul_le_mul_right (Fintype.card S) (Nat.mul_le_mul_left n hdn)
  have hcard : Fintype.card (Word t d S Payload) =
      Fintype.card (Input t d) * Fintype.card S +
        (Fintype.card Payload + Fintype.card (Partial t d) * Fintype.card S) := by
    simp only [Word, Fintype.card_sum, Fintype.card_prod]
  have hword : Fintype.card (Word t d S Payload) ≤ 4 * R := by
    rw [hcard]
    nlinarith only [hi, ho, hd, hsR, hpR]
  have hn2 : 4 ≤ n ^ 2 := by nlinarith
  calc
    _ ≤ 4 * R := hword
    _ ≤ n ^ 2 * R := Nat.mul_le_mul_right R hn2
    _ = n ^ (e + C + 4) := by
      dsimp [R]
      rw [← pow_add]
      congr 1
      omega

/-- A faithful finite packed reduction. It uses one n-processor oracle call,
arbitrary fixed original input owners, and any square output owner with at
most d positions per processor. No input/output layout flexibility of the
oracle is assumed. Runtime and polynomial payload cardinality are conclusions. -/
theorem exists_packed_square_program [Fintype S] [Fintype Payload]
    (oracle : Oracle n d time κ S State Payload)
    (hn : 1 < n) (hd : 0 < d) (hdn : d ≤ n) (ht : 0 < t)
    (hpack : t ^ 3 * d ≤ n) (hlarge : (8 * κ) * (8 * κ) ≤ n)
    (κsquare a b C e : ℕ) (ha : 0 < a) (hb : 0 < b)
    (halphabet : n ^ a ≤ Fintype.card S ^ b) (hscalar : Fintype.card S ≤ n ^ e)
    (hobservation : 1 + n * Fintype.card Payload ≤ n ^ C)
    (squareA squareB ownerSquare : Row t d → Row t d → Fin n)
    (hSquareA : ∀ node, (Finset.univ.filter
      (fun ik : Row t d × Row t d => squareA ik.1 ik.2 = node)).card ≤ κsquare * d)
    (hSquareB : ∀ node, (Finset.univ.filter
      (fun kj : Row t d × Row t d => squareB kj.1 kj.2 = node)).card ≤ κsquare * d)
    (hSquareC : ∀ node, (Finset.univ.filter
      (fun ij : Row t d × Row t d => ownerSquare ij.1 ij.2 = node)).card ≤ d) :
    ∃ totalTime : ℕ, ∃ TotalState : Type u,
      ∃ program : Program (Fin n) (ScheduledProtocol.Lookup (Input t d) S) TotalState (Word t d S Payload)
          (Matrix (Row t d) (Row t d) S) totalTime,
        totalTime ≤ costConstant κsquare κ a b C * time ∧
        Fintype.card (Word t d S Payload) ≤ n ^ (e + C + 4) ∧
        ∀ A B : Matrix (Row t d) (Row t d) S,
          ∃ run : program.Execution (initialView squareA squareB A B),
            ∀ node i j, ownerSquare i j = node → run.output node i j = (A * B) i j := by
  classical
  let Din := 2 * κsquare * t * d + 2 * κ * d
  let Dout := 2 * b * C * time + 2 * a * κ * d + t * d
  obtain ⟨inputSlot, hinputSlot⟩ := StaticRouting.exists_schedule
    (inputSource squareA squareB) (inputDestination hpack oracle.ownerA oracle.ownerB) Din
    (fun node => (input_source_load squareA squareB hSquareA hSquareB node).trans (Nat.le_add_right _ _))
    (fun node => (input_destination_load hpack oracle.ownerA oracle.ownerB
      oracle.inputA_bound oracle.inputB_bound node).trans (Nat.le_add_left _ _))
  obtain ⟨outputSlot, houtputSlot⟩ := StaticRouting.exists_schedule
    (partialSource hpack oracle.ownerC) (partialDestination ownerSquare) Dout
    (fun node => (partial_source_load oracle hpack hn hd a b C ha hb halphabet hobservation node).trans
      (Nat.le_add_right _ _))
    (fun node => (partial_destination_load ownerSquare hSquareC node).trans (Nat.le_add_left _ _))
  let middle := oracle.program.mapPayload (encodeOracle (t := t) (d := d) (S := S)) decodeOracle
  let total := (inputCode oracle hpack squareA squareB inputSlot).seq
    (middle.seq (outputCode oracle hpack ownerSquare outputSlot))
  refine ⟨2 * Din + (time + 2 * Dout), _, total, ?_, ?_, ?_⟩
  · exact cost_bound oracle hn hd hlarge κsquare a b C ha hb ht hpack halphabet hobservation
  · apply word_card_bound hn hdn hpack hscalar
    have h := Nat.mul_le_mul_right (Fintype.card Payload) (show 1 ≤ n by omega)
    omega
  · intro A B
    let start := inputExecution oracle hpack squareA squareB inputSlot hinputSlot A B
    have hstart := inputExecution_correct oracle hpack squareA squareB inputSlot hinputSlot A B
    let middleRun := ((oracle.execute (left hpack A) (right hpack B)).mapPayload
      (encodeOracle (t := t) (d := d) (S := S)) decodeOracle decode_encodeOracle).rebaseViews hstart
    have hmiddle : ∀ node i j, oracle.ownerC i j = node →
        middleRun.output node i j = (left hpack A * right hpack B) i j := by
      intro node i j hij
      rw [Program.Execution.rebaseViews_output, Program.Execution.mapPayload_output]
      exact oracle.correct _ _ node i j hij
    let finishRun := outputExecution oracle hpack ownerSquare outputSlot houtputSlot A B middleRun.output hmiddle
    let combined := Program.Execution.seq start (Program.Execution.seq middleRun finishRun)
    refine ⟨combined, ?_⟩
    intro node i j hij
    rw [Program.Execution.seq_output, Program.Execution.seq_output]
    exact outputExecution_correct oracle hpack ownerSquare outputSlot houtputSlot A B
      middleRun.output hmiddle node i j hij

/-- The preceding construction always has a square output assignment with
ceiling-average load. Thus output balance is supplied, not assumed achievable. -/
theorem exists_balanced_packed_square_program [Fintype S] [Fintype Payload]
    (oracle : Oracle n d time κ S State Payload)
    (hn : 1 < n) (hd : 0 < d) (hdn : d ≤ n) (ht : 0 < t)
    (hpack : t ^ 3 * d ≤ n) (hlarge : (8 * κ) * (8 * κ) ≤ n)
    (κsquare a b C e : ℕ) (ha : 0 < a) (hb : 0 < b)
    (halphabet : n ^ a ≤ Fintype.card S ^ b) (hscalar : Fintype.card S ≤ n ^ e)
    (hobservation : 1 + n * Fintype.card Payload ≤ n ^ C)
    (squareA squareB : Row t d → Row t d → Fin n)
    (hSquareA : ∀ node, (Finset.univ.filter
      (fun ik : Row t d × Row t d => squareA ik.1 ik.2 = node)).card ≤ κsquare * d)
    (hSquareB : ∀ node, (Finset.univ.filter
      (fun kj : Row t d × Row t d => squareB kj.1 kj.2 = node)).card ≤ κsquare * d) :
    ∃ ownerSquare : Row t d → Row t d → Fin n,
      (∀ node, (Finset.univ.filter
        (fun ij : Row t d × Row t d => ownerSquare ij.1 ij.2 = node)).card ≤
          BlockPadding.blockCount ((t * d) * (t * d)) n) ∧
      ∃ totalTime : ℕ, ∃ TotalState : Type u,
        ∃ program : Program (Fin n) (ScheduledProtocol.Lookup (Input t d) S) TotalState (Word t d S Payload)
            (Matrix (Row t d) (Row t d) S) totalTime,
          totalTime ≤ costConstant κsquare κ a b C * time ∧
          Fintype.card (Word t d S Payload) ≤ n ^ (e + C + 4) ∧
          ∀ A B : Matrix (Row t d) (Row t d) S,
            ∃ run : program.Execution (initialView squareA squareB A B),
              ∀ node i j, ownerSquare i j = node → run.output node i j = (A * B) i j := by
  have hnpos : 0 < n := by omega
  refine ⟨balancedOwner hnpos, balancedOwner_load hnpos ht hd, ?_⟩
  exact exists_packed_square_program oracle hn hd hdn ht hpack hlarge κsquare a b C e
    ha hb halphabet hscalar hobservation squareA squareB (balancedOwner hnpos)
    hSquareA hSquareB (balancedOwner_load_le_d hnpos ht hd hpack)

end RectangularMM.NDNReduction
