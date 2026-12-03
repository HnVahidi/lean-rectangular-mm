module

public import RectangularMM.DNDReductionOutput
public import RectangularMM.Procedure
public import RectangularMM.PayloadEncoding

@[expose] public section

/-! # Same-processor DND-to-square reduction

All phases are actual local programs. The cache is delivered once, each oracle
call receives only its prescribed block input, and previous outputs remain in
local memory. A final routing phase delivers the square product to its fixed
balanced output owners. The oracle contract contains all-input multiplication
correctness, never the desired reduction cost.
-/

open scoped BigOperators

universe u

namespace RectangularMM.DNDReduction

open BlockPadding Network

abbrev Call (n d : ℕ) := Fin (blockCount n d) × Fin (blockCount n d)

structure Store (n d : ℕ) (S : Type u) where
  cache : ScheduledProtocol.Lookup (Cache.Packet n d) S
  results : Output.Results n d S
  answer : Matrix (Fin n) (Fin n) S

abbrev Word (n d : ℕ) (S Payload : Type u) :=
  (Cache.Packet n d × S) ⊕ (Payload ⊕ ((Fin n × Fin n) × S))

def encodeCache {n d : ℕ} {S Payload : Type u} (p : Cache.Packet n d × S) : Word n d S Payload :=
  .inl p
def decodeCache {n d : ℕ} {S Payload : Type u} : Word n d S Payload → Option (Cache.Packet n d × S)
  | .inl p => some p
  | .inr _ => none
def encodeOracle {n d : ℕ} {S Payload : Type u} (p : Payload) : Word n d S Payload :=
  .inr (.inl p)
def decodeOracle {n d : ℕ} {S Payload : Type u} : Word n d S Payload → Option Payload
  | .inr (.inl p) => some p
  | _ => none
def encodeOutput {n d : ℕ} {S Payload : Type u} (p : (Fin n × Fin n) × S) : Word n d S Payload :=
  .inr (.inr p)
def decodeOutput {n d : ℕ} {S Payload : Type u} : Word n d S Payload → Option ((Fin n × Fin n) × S)
  | .inr (.inr p) => some p
  | _ => none

/-- Relabel an equal local-view array; this changes no state or traffic. -/
def rebaseExecution {Node : Type*} {View : Type*} {State : Type*}
    {Payload : Type*} {Result : Type*} {time : ℕ}
    {program : Program Node View State Payload Result time} {views views' : Node → View}
    (run : program.Execution views) (h : ∀ node, views node = views' node) :
    program.Execution views' where
  state := run.state
  traffic := run.traffic
  initial node := (run.initial node).trans (congrArg (program.init node) (h node))
  outgoing := run.outgoing
  noSelfSend := run.noSelfSend
  transition := run.transition

def afterCache {n d : ℕ} {S : Type u} [Zero S]
    (cache : ScheduledProtocol.Lookup (Cache.Packet n d) S) : Store n d S :=
  ⟨cache, fun _ => 0, 0⟩

def updateResult {n d : ℕ} {S : Type u}
    (call : Call n d) (store : Store n d S) (result : Matrix (Fin d) (Fin d) S) : Store n d S :=
  { store with results := Function.update store.results call result }

def afterOutput {n d : ℕ} {S : Type u} [Zero S]
    (lookup : ScheduledProtocol.Lookup (Fin n × Fin n) S) : Store n d S :=
  ⟨fun _ => none, fun _ => 0, fun i j => (lookup (i, j)).getD 0⟩

variable {n d time κ : ℕ} {S State Payload : Type u} [Semiring S]

def initialStores (oracle : Oracle n d time κ S State Payload)
    (squareA squareB : Fin n → Fin n → Fin n)
    (A B : Matrix (Fin n) (Fin n) S) : Fin n → Store n d S :=
  fun node => afterCache (Cache.initialView squareA squareB oracle.ownerA oracle.ownerB A B node)

def CacheCorrect (oracle : Oracle n d time κ S State Payload)
    (A B : Matrix (Fin n) (Fin n) S) (stores : Fin n → Store n d S) : Prop :=
  ∀ node row column, Cache.callView (stores node).cache row column =
    rawView oracle.ownerA oracle.ownerB (leftBlock A row) (rightBlock B column) node

def CorrectOn (oracle : Oracle n d time κ S State Payload)
    (A B : Matrix (Fin n) (Fin n) S) (done : Finset (Call n d))
    (stores : Fin n → Store n d S) : Prop :=
  ∀ node call, call ∈ done → ∀ i j, oracle.ownerC i j = node →
    (stores node).results call i j = (leftBlock A call.1 * rightBlock B call.2) i j

noncomputable def cacheProcedure (oracle : Oracle n d time κ S State Payload)
    (squareA squareB : Fin n → Fin n → Fin n) {cacheTime : ℕ}
    (slot : Cache.Packet n d → Fin cacheTime) :
    Procedure (Fin n) (Store n d S) (Word n d S Payload) :=
  Procedure.ofProgram
    ((((ScheduledProtocol.program (Value := S)
      (Cache.source squareA squareB oracle.ownerA oracle.ownerB)
      (Cache.destination oracle.ownerA oracle.ownerB) slot).mapView
        (fun _ (store : Store n d S) => store.cache)).mapOutput
          (fun _ received => afterCache received)).mapPayload encodeCache decodeCache)

noncomputable def cacheExecution (oracle : Oracle n d time κ S State Payload)
    (squareA squareB : Fin n → Fin n → Fin n) {cacheTime : ℕ}
    (slot : Cache.Packet n d → Fin cacheTime)
    (hlegal : StaticRouting.LegalOn Finset.univ
      (Cache.source squareA squareB oracle.ownerA oracle.ownerB)
      (Cache.destination oracle.ownerA oracle.ownerB) slot)
    (A B : Matrix (Fin n) (Fin n) S) :
    (cacheProcedure oracle squareA squareB slot).Execution (initialStores oracle squareA squareB A B) :=
  Procedure.Execution.ofProgram
    ((((ScheduledProtocol.execution (Cache.source squareA squareB oracle.ownerA oracle.ownerB)
      (Cache.destination oracle.ownerA oracle.ownerB) slot hlegal (Cache.packetValue A B)).mapView
        (fun _ (store : Store n d S) => store.cache) (initialStores oracle squareA squareB A B)).mapOutput
          (fun _ received => afterCache received)).mapPayload encodeCache decodeCache (fun _ => rfl))

theorem cacheExecution_correct (oracle : Oracle n d time κ S State Payload)
    (squareA squareB : Fin n → Fin n → Fin n) {cacheTime : ℕ}
    (slot : Cache.Packet n d → Fin cacheTime)
    (hlegal : StaticRouting.LegalOn Finset.univ
      (Cache.source squareA squareB oracle.ownerA oracle.ownerB)
      (Cache.destination oracle.ownerA oracle.ownerB) slot)
    (A B : Matrix (Fin n) (Fin n) S) :
    CacheCorrect oracle A B (cacheExecution oracle squareA squareB slot hlegal A B).output := by
  intro node row column
  exact Cache.callView_correct squareA squareB oracle.ownerA oracle.ownerB
    slot hlegal A B node row column

noncomputable def callProcedure (oracle : Oracle n d time κ S State Payload) (call : Call n d) :
    Procedure (Fin n) (Store n d S) (Word n d S Payload) :=
  Procedure.ofProgram
    ((((oracle.program.withMemory (Extra := Store n d S)).mapView
      (fun _ store => (store, Cache.callView store.cache call.1 call.2))).mapOutput
        (fun _ pair => updateResult call pair.1 pair.2)).mapPayload encodeOracle decodeOracle)

noncomputable def callExecution (oracle : Oracle n d time κ S State Payload)
    (A B : Matrix (Fin n) (Fin n) S) (call : Call n d) (stores : Fin n → Store n d S)
    (hcache : CacheCorrect oracle A B stores) : (callProcedure oracle call).Execution stores := by
  let run := (oracle.execute (leftBlock A call.1) (rightBlock B call.2)).withMemory stores
  let adapted : (oracle.program.withMemory (Extra := Store n d S)).Execution
      (fun node => (stores node, Cache.callView (stores node).cache call.1 call.2)) :=
    rebaseExecution run (fun node => Prod.ext rfl (hcache node call.1 call.2).symm)
  exact Procedure.Execution.ofProgram
    (((adapted.mapView (fun _ store => (store, Cache.callView store.cache call.1 call.2)) stores).mapOutput
      (fun _ pair => updateResult call pair.1 pair.2)).mapPayload encodeOracle decodeOracle (fun _ => rfl))

@[simp] theorem callExecution_output (oracle : Oracle n d time κ S State Payload)
    (A B : Matrix (Fin n) (Fin n) S) (call : Call n d) (stores : Fin n → Store n d S)
    (hcache : CacheCorrect oracle A B stores) (node : Fin n) :
    (callExecution oracle A B call stores hcache).output node =
      updateResult call (stores node) ((oracle.execute (leftBlock A call.1) (rightBlock B call.2)).output node) := rfl

theorem calls_chain (oracle : Oracle n d time κ S State Payload)
    (A B : Matrix (Fin n) (Fin n) S) (calls : List (Call n d))
    (done : Finset (Call n d)) (stores : Fin n → Store n d S)
    (hcache : CacheCorrect oracle A B stores) (hdone : CorrectOn oracle A B done stores) :
    ∃ output, ∃ _chain : Procedure.Chain (calls.map (callProcedure oracle)) stores output,
      CacheCorrect oracle A B output ∧ CorrectOn oracle A B (done ∪ calls.toFinset) output := by
  classical
  induction calls generalizing done stores with
  | nil =>
      refine ⟨stores, Procedure.Chain.nil stores, hcache, ?_⟩
      simpa using hdone
  | cons call rest ih =>
      let run := callExecution oracle A B call stores hcache
      have hc : CacheCorrect oracle A B run.output := by
        intro node row column
        change Cache.callView (stores node).cache row column = _
        exact hcache node row column
      have hg : CorrectOn oracle A B (insert call done) run.output := by
        intro node pair hp i j hij
        by_cases he : pair = call
        · subst pair
          change (Function.update (stores node).results call
            ((oracle.execute (leftBlock A call.1) (rightBlock B call.2)).output node)) call i j = _
          rw [Function.update_self]
          exact oracle.correct _ _ node i j hij
        · have hp' : pair ∈ done := (Finset.mem_insert.mp hp).resolve_left he
          change (Function.update (stores node).results call
            ((oracle.execute (leftBlock A call.1) (rightBlock B call.2)).output node)) pair i j = _
          rw [Function.update_of_ne he]
          exact hdone node pair hp' i j hij
      obtain ⟨output, tail, hco, hgo⟩ := ih (insert call done) run.output hc hg
      refine ⟨output, Procedure.Chain.cons run tail, hco, ?_⟩
      have hset : insert call done ∪ rest.toFinset = done ∪ (call :: rest).toFinset := by
        ext p
        simp
      simpa only [hset] using hgo

noncomputable def allCalls (n d : ℕ) : List (Call n d) := Finset.univ.toList

theorem calls_rounds (oracle : Oracle n d time κ S State Payload) :
    (Procedure.iterate ((allCalls n d).map (callProcedure oracle))).rounds =
      (blockCount n d * blockCount n d) * time := by
  have h := Procedure.iterate_rounds_const
    ((allCalls n d).map (callProcedure oracle)) time (by
      intro p hp
      obtain ⟨call, _, rfl⟩ := List.mem_map.mp hp
      rfl)
  simpa [allCalls, Fintype.card_prod] using h

noncomputable def outputProcedure (oracle : Oracle n d time κ S State Payload)
    (hd : 0 < d) (ownerSquare : Fin n → Fin n → Fin n) {outputTime : ℕ}
    (slot : (Fin n × Fin n) → Fin outputTime) :
    Procedure (Fin n) (Store n d S) (Word n d S Payload) :=
  Procedure.ofProgram
    ((((ScheduledProtocol.program (Value := S) (Output.source hd oracle.ownerC)
      (fun ij => ownerSquare ij.1 ij.2) slot).mapView
        (fun node (store : Store n d S) => Output.sourceView hd oracle.ownerC node store.results)).mapOutput
          (fun _ received => afterOutput received)).mapPayload encodeOutput decodeOutput)

noncomputable def outputExecution (oracle : Oracle n d time κ S State Payload)
    (hd : 0 < d) (ownerSquare : Fin n → Fin n → Fin n) {outputTime : ℕ}
    (slot : (Fin n × Fin n) → Fin outputTime)
    (hlegal : StaticRouting.LegalOn Finset.univ (Output.source hd oracle.ownerC)
      (fun ij => ownerSquare ij.1 ij.2) slot)
    (A B : Matrix (Fin n) (Fin n) S) (stores : Fin n → Store n d S)
    (hcorrect : CorrectOn oracle A B Finset.univ stores) :
    (outputProcedure oracle hd ownerSquare slot).Execution stores := by
  have hviews := Output.sourceView_correct hd oracle.ownerC A B (fun node => (stores node).results)
    (fun node row column i j hij => hcorrect node (row, column) (Finset.mem_univ _) i j hij)
  let run := ScheduledProtocol.execution (Output.source hd oracle.ownerC)
    (fun ij => ownerSquare ij.1 ij.2) slot hlegal (fun ij => (A * B) ij.1 ij.2)
  let adapted : (ScheduledProtocol.program (Output.source hd oracle.ownerC)
      (fun ij => ownerSquare ij.1 ij.2) slot).Execution
        (fun node => Output.sourceView hd oracle.ownerC node (stores node).results) :=
    rebaseExecution run (fun node => (congrFun hviews node).symm)
  exact Procedure.Execution.ofProgram
    (((adapted.mapView
      (fun node (store : Store n d S) => Output.sourceView hd oracle.ownerC node store.results)
      stores).mapOutput (fun _ received => afterOutput received)).mapPayload
        encodeOutput decodeOutput (fun _ => rfl))

theorem outputExecution_correct (oracle : Oracle n d time κ S State Payload)
    (hd : 0 < d) (ownerSquare : Fin n → Fin n → Fin n) {outputTime : ℕ}
    (slot : (Fin n × Fin n) → Fin outputTime)
    (hlegal : StaticRouting.LegalOn Finset.univ (Output.source hd oracle.ownerC)
      (fun ij => ownerSquare ij.1 ij.2) slot)
    (A B : Matrix (Fin n) (Fin n) S) (stores : Fin n → Store n d S)
    (hcorrect : CorrectOn oracle A B Finset.univ stores)
    (node i j : Fin n) (howner : ownerSquare i j = node) :
    ((outputExecution oracle hd ownerSquare slot hlegal A B stores hcorrect).output node).answer i j =
      (A * B) i j := by
  change (((ScheduledProtocol.execution (Output.source hd oracle.ownerC)
    (fun ij => ownerSquare ij.1 ij.2) slot hlegal (fun ij => (A * B) ij.1 ij.2)).output node)
      (i, j)).getD 0 = _
  rw [ScheduledProtocol.output_exact]
  simp only [howner, ite_true, Option.getD_some]

theorem initialStores_locality (oracle : Oracle n d time κ S State Payload)
    (squareA squareB : Fin n → Fin n → Fin n)
    (A A' B B' : Matrix (Fin n) (Fin n) S) (node : Fin n)
    (hA : ∀ i k, squareA i k = node → A i k = A' i k)
    (hB : ∀ k j, squareB k j = node → B k j = B' k j) :
    initialStores oracle squareA squareB A B node =
      initialStores oracle squareA squareB A' B' node := by
  exact congrArg afterCache
    (Cache.initialView_locality squareA squareB oracle.ownerA oracle.ownerB A A' B B' node hA hB)

def costConstant (κsquare κoracle κoutput b C : ℕ) : ℕ :=
  (2 * (2 * κsquare + 4 * κoracle) + 2 * κoutput) * (4 * b * C) + 1 + 2 * (4 * b * C)

theorem cost_bound [Fintype S] [Fintype Payload]
    (oracle : Oracle n d time κ S State Payload)
    (hn : 1 < n) (hd : 0 < d) (hdn : d ≤ n) (hlarge : 8 * κ * κ ≤ n)
    (κsquare κoutput a b C : ℕ) (ha : 0 < a) (hb : 0 < b)
    (halphabet : n ^ a ≤ Fintype.card S ^ b)
    (hobservation : 1 + n * Fintype.card Payload ≤ n ^ C) :
    2 * ((2 * κsquare + 4 * κ) * n) +
      ((blockCount n d * blockCount n d) * time +
        2 * ((4 * b * C) * (blockCount n d * blockCount n d) * time + κoutput * n)) ≤
      costConstant κsquare κ κoutput b C * (blockCount n d * blockCount n d) * time := by
  have hnle := oracle.preprocessing_absorbed hn hd hdn hlarge a b C ha hb halphabet hobservation
  have h := Nat.mul_le_mul_left (2 * (2 * κsquare + 4 * κ) + 2 * κoutput) hnle
  dsimp [costConstant]
  nlinarith only [h]

omit [Semiring S] in
theorem word_card_bound [Fintype S] [Fintype Payload]
    {e C : ℕ} (hn : 1 < n) (hd : 0 < d) (hdn : d ≤ n)
    (hS : Fintype.card S ≤ n ^ e) (hP : Fintype.card Payload ≤ n ^ C) :
    Fintype.card (Word n d S Payload) ≤ n ^ (e + C + 5) := by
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
  have hsR : n ^ 2 * Fintype.card S ≤ R :=
    (Nat.mul_le_mul_left (n ^ 2) hS).trans hpow
  have hc := Nat.mul_le_mul_right (Fintype.card S) (Cache.packet_card_le hnpos hd hdn)
  simp only [Cache.Packet, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hc
  have hword : Fintype.card (Word n d S Payload) ≤ 6 * R := by
    simp only [Word, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    nlinarith only [hc, hsR, hpR]
  have hn3 : 6 ≤ n ^ 3 := by
    have h := Nat.pow_le_pow_left (show 2 ≤ n by omega) 3
    norm_num at h
    omega
  calc
    _ ≤ 6 * R := hword
    _ ≤ n ^ 3 * R := Nat.mul_le_mul_right R hn3
    _ = n ^ (e + C + 5) := by
      dsimp [R]
      rw [← pow_add]
      congr 1
      omega

/-- A DND oracle yields an actual square multiplication program on the same
n processors and the same algebra. All I/O maps are arbitrary fixed maps with
the stated balance bounds. The complete code is chosen before matrix values.
Its runtime and polynomial message alphabet are conclusions. -/
theorem exists_square_program [Fintype S] [Fintype Payload]
    (oracle : Oracle n d time κ S State Payload)
    (hn : 1 < n) (hd : 0 < d) (hdn : d ≤ n) (hlarge : 8 * κ * κ ≤ n)
    (κsquare κoutput a b C e : ℕ) (ha : 0 < a) (hb : 0 < b)
    (halphabet : n ^ a ≤ Fintype.card S ^ b)
    (hscalar : Fintype.card S ≤ n ^ e)
    (hobservation : 1 + n * Fintype.card Payload ≤ n ^ C)
    (squareA squareB ownerSquare : Fin n → Fin n → Fin n)
    (hSquareA : ∀ node, (Finset.univ.filter
      (fun ik : Fin n × Fin n => squareA ik.1 ik.2 = node)).card ≤ κsquare * n)
    (hSquareB : ∀ node, (Finset.univ.filter
      (fun kj : Fin n × Fin n => squareB kj.1 kj.2 = node)).card ≤ κsquare * n)
    (hSquareC : ∀ node, (Finset.univ.filter
      (fun ij : Fin n × Fin n => ownerSquare ij.1 ij.2 = node)).card ≤ κoutput * n) :
    ∃ totalTime : ℕ, ∃ TotalState : Type u,
      ∃ program : Program (Fin n) (Store n d S) TotalState (Word n d S Payload)
          (Matrix (Fin n) (Fin n) S) totalTime,
        totalTime ≤ costConstant κsquare κ κoutput b C *
          (blockCount n d * blockCount n d) * time ∧
        Fintype.card (Word n d S Payload) ≤ n ^ (e + C + 5) ∧
        ∀ A B : Matrix (Fin n) (Fin n) S,
          ∃ run : program.Execution (initialStores oracle squareA squareB A B),
            ∀ node i j, ownerSquare i j = node → run.output node i j = (A * B) i j := by
  classical
  have hnpos : 0 < n := by omega
  obtain ⟨cacheSlot, hcacheSlot⟩ := Cache.exists_cache_schedule hnpos hd hdn
    squareA squareB oracle.ownerA oracle.ownerB hSquareA hSquareB
    oracle.inputA_bound oracle.inputB_bound
  obtain ⟨outputSlot, houtputSlot⟩ := Output.exists_final_schedule oracle hn hd hdn hlarge
    a b C ha hb halphabet hobservation ownerSquare hSquareC
  let calls := allCalls n d
  let loop := Procedure.iterate (calls.map (callProcedure oracle))
  let total := (cacheProcedure oracle squareA squareB cacheSlot).seq
    (loop.seq (outputProcedure oracle hd ownerSquare outputSlot))
  have hrounds : total.rounds = 2 * ((2 * κsquare + 4 * κ) * n) +
      ((blockCount n d * blockCount n d) * time +
        2 * ((4 * b * C) * (blockCount n d * blockCount n d) * time + κoutput * n)) := by
    change 2 * ((2 * κsquare + 4 * κ) * n) + (loop.rounds + _) = _
    rw [calls_rounds oracle]
    rfl
  refine ⟨total.rounds, total.State, total.program.mapOutput (fun _ store => store.answer), ?_, ?_, ?_⟩
  · rw [hrounds]
    exact cost_bound oracle hn hd hdn hlarge κsquare κoutput a b C ha hb halphabet hobservation
  · apply word_card_bound hn hd hdn hscalar
    have h := Nat.mul_le_mul_right (Fintype.card Payload) (show 1 ≤ n by omega)
    omega
  · intro A B
    let start := cacheExecution oracle squareA squareB cacheSlot hcacheSlot A B
    have hc := cacheExecution_correct oracle squareA squareB cacheSlot hcacheSlot A B
    have hdone : CorrectOn oracle A B ∅ start.output := by
      intro node call hcall
      simp at hcall
    obtain ⟨output, chain, _hco, hgo⟩ := calls_chain oracle A B calls ∅ start.output hc hdone
    have hfull : CorrectOn oracle A B Finset.univ output := by
      simpa [calls, allCalls] using hgo
    let loopRun := chain.execution
    let finish := outputExecution oracle hd ownerSquare outputSlot houtputSlot A B output hfull
    let finalRun := rebaseExecution finish
      (fun node => (congrFun chain.execution_output node).symm)
    let combined := Program.Execution.seq start (Program.Execution.seq loopRun finalRun)
    refine ⟨combined.mapOutput (fun _ store => store.answer), ?_⟩
    intro node i j hij
    change ((Program.Execution.seq start (Program.Execution.seq loopRun finalRun)).output node).answer i j = _
    rw [Program.Execution.seq_output, Program.Execution.seq_output]
    exact outputExecution_correct oracle hd ownerSquare outputSlot houtputSlot A B output hfull node i j hij

end RectangularMM.DNDReduction
