module

public import RectangularMM.MatrixAlgorithm
public import RectangularMM.Sequential
public import RectangularMM.PayloadEncoding
public import RectangularMM.ProgramAdapters

@[expose] public section

/-! # Changing a matrix algorithm's public input placement
Each original matrix entry is sent once to its required input owner. A node
reconstructs the old local view by filling unowned entries with zeros; locality
proves those invented zeros cannot affect that view. No private global input is
used by program code. The entire preprocessing is an actual routed execution.
-/

open scoped BigOperators

universe uS uView uState uPayload

namespace RectangularMM.InputRelocation

abbrev Packet (rows inner cols : ℕ) :=
  (Fin rows × Fin inner) ⊕ (Fin inner × Fin cols)

def owner {n rows inner cols : ℕ}
    (ownerA : Fin rows → Fin inner → Fin n) (ownerB : Fin inner → Fin cols → Fin n) :
    Packet rows inner cols → Fin n :=
  Sum.elim (fun ik => ownerA ik.1 ik.2) (fun kj => ownerB kj.1 kj.2)

def values {rows inner cols : ℕ} {S : Type*}
    (A : Matrix (Fin rows) (Fin inner) S) (B : Matrix (Fin inner) (Fin cols) S) :
    Packet rows inner cols → S := Sum.elim (fun ik => A ik.1 ik.2) (fun kj => B kj.1 kj.2)

def initialView {n rows inner cols : ℕ} {S : Type*}
    (ownerA : Fin rows → Fin inner → Fin n) (ownerB : Fin inner → Fin cols → Fin n)
    (A : Matrix (Fin rows) (Fin inner) S) (B : Matrix (Fin inner) (Fin cols) S) :=
  ScheduledProtocol.sourceView (owner ownerA ownerB) (values A B)

def fillLeft {rows inner cols : ℕ} {S : Type*} [Zero S]
    (view : ScheduledProtocol.Lookup (Packet rows inner cols) S) :
    Matrix (Fin rows) (Fin inner) S := fun i k => (view (.inl (i,k))).getD 0

def fillRight {rows inner cols : ℕ} {S : Type*} [Zero S]
    (view : ScheduledProtocol.Lookup (Packet rows inner cols) S) :
    Matrix (Fin inner) (Fin cols) S := fun k j => (view (.inr (k,j))).getD 0

theorem owner_load {n rows inner cols L : ℕ}
    (ownerA : Fin rows → Fin inner → Fin n) (ownerB : Fin inner → Fin cols → Fin n)
    (hA : ∀ node, (Finset.univ.filter (fun ik : Fin rows × Fin inner => ownerA ik.1 ik.2 = node)).card ≤ L)
    (hB : ∀ node, (Finset.univ.filter (fun kj : Fin inner × Fin cols => ownerB kj.1 kj.2 = node)).card ≤ L)
    (node : Fin n) :
    (Finset.univ.filter (fun p : Packet rows inner cols => owner ownerA ownerB p = node)).card ≤ 2 * L := by
  classical
  have hcount :
      (Finset.univ.filter (fun p : Packet rows inner cols => owner ownerA ownerB p = node)).card =
      (Finset.univ.filter (fun ik : Fin rows × Fin inner => ownerA ik.1 ik.2 = node)).card +
      (Finset.univ.filter (fun kj : Fin inner × Fin cols => ownerB kj.1 kj.2 = node)).card := by
    calc
      _ = ∑ p : Packet rows inner cols, if owner ownerA ownerB p = node then (1 : ℕ) else 0 := by simp
      _ = (∑ ik : Fin rows × Fin inner, if ownerA ik.1 ik.2 = node then (1 : ℕ) else 0) +
          ∑ kj : Fin inner × Fin cols, if ownerB kj.1 kj.2 = node then (1 : ℕ) else 0 := by
        rw [Fintype.sum_sum_type]
        rfl
      _ = _ := by simp
  rw [hcount]
  have ha := hA node
  have hb := hB node
  omega

theorem initialView_locality {n rows inner cols : ℕ} {S : Type*}
    (ownerA : Fin rows → Fin inner → Fin n) (ownerB : Fin inner → Fin cols → Fin n)
    (A A' : Matrix (Fin rows) (Fin inner) S) (B B' : Matrix (Fin inner) (Fin cols) S)
    (node : Fin n)
    (hA : ∀ i k, ownerA i k = node → A i k = A' i k)
    (hB : ∀ k j, ownerB k j = node → B k j = B' k j) :
    initialView ownerA ownerB A B node = initialView ownerA ownerB A' B' node := by
  apply ScheduledProtocol.sourceView_locality
  intro packet h
  cases packet with
  | inl ik => exact hA ik.1 ik.2 h
  | inr kj => exact hB kj.1 kj.2 h

variable {n rows inner cols : ℕ} {S : Type uS} [Semiring S]
    {oldA : Fin rows → Fin inner → Fin n} {oldB : Fin inner → Fin cols → Fin n}

/-- Local completion contains every owned entry; other entries are irrelevant
by the algorithm's proved initial-view locality. -/
theorem completion_correct
    (algorithm : MatrixAlgorithm.{uS,uView,uState,uPayload} n rows inner cols S oldA oldB)
    (A : Matrix (Fin rows) (Fin inner) S) (B : Matrix (Fin inner) (Fin cols) S) (node : Fin n) :
    algorithm.initialView (fillLeft (initialView oldA oldB A B node))
      (fillRight (initialView oldA oldB A B node)) node = algorithm.initialView A B node := by
  apply algorithm.locality
  · intro i k h
    simp [fillLeft, initialView, ScheduledProtocol.sourceView, owner, values, h]
  · intro k j h
    simp [fillRight, initialView, ScheduledProtocol.sourceView, owner, values, h]

abbrev Word (rows inner cols : ℕ) (S : Type uS) (Payload : Type uPayload) :=
  (Packet rows inner cols × S) ⊕ Payload

def decodeRoute {rows inner cols : ℕ} {S : Type uS} {Payload : Type uPayload} :
    Word rows inner cols S Payload → Option (Packet rows inner cols × S)
  | .inl message => some message
  | .inr _ => none

def decodeAlgorithm {rows inner cols : ℕ} {S : Type uS} {Payload : Type uPayload} :
    Word rows inner cols S Payload → Option Payload
  | .inl _ => none
  | .inr message => some message

noncomputable def routeProgram {R : ℕ}
    (algorithm : MatrixAlgorithm.{uS,uView,uState,uPayload} n rows inner cols S oldA oldB)
    (newA : Fin rows → Fin inner → Fin n) (newB : Fin inner → Fin cols → Fin n)
    (slot : Packet rows inner cols → Fin R) :
    Network.Program (Fin n) (ScheduledProtocol.Lookup (Packet rows inner cols) S)
      (ScheduledProtocol.State (Packet rows inner cols) S)
      (Word rows inner cols S algorithm.Payload) algorithm.View R :=
  ((ScheduledProtocol.program (owner newA newB) (owner oldA oldB) slot).mapOutput
    (fun node received => algorithm.initialView (fillLeft received) (fillRight received) node)).mapPayload
      Sum.inl decodeRoute

noncomputable def routeExecution {R : ℕ}
    (algorithm : MatrixAlgorithm.{uS,uView,uState,uPayload} n rows inner cols S oldA oldB)
    (newA : Fin rows → Fin inner → Fin n) (newB : Fin inner → Fin cols → Fin n)
    (slot : Packet rows inner cols → Fin R)
    (hlegal : StaticRouting.LegalOn Finset.univ (owner newA newB) (owner oldA oldB) slot)
    (A : Matrix (Fin rows) (Fin inner) S) (B : Matrix (Fin inner) (Fin cols) S) :
    (routeProgram algorithm newA newB slot).Execution (initialView newA newB A B) :=
  ((ScheduledProtocol.execution (owner newA newB) (owner oldA oldB) slot hlegal (values A B)).mapOutput
    (fun node received => algorithm.initialView (fillLeft received) (fillRight received) node)).mapPayload
      Sum.inl decodeRoute (fun _ => rfl)

theorem routeExecution_output {R : ℕ}
    (algorithm : MatrixAlgorithm.{uS,uView,uState,uPayload} n rows inner cols S oldA oldB)
    (newA : Fin rows → Fin inner → Fin n) (newB : Fin inner → Fin cols → Fin n)
    (slot : Packet rows inner cols → Fin R)
    (hlegal : StaticRouting.LegalOn Finset.univ (owner newA newB) (owner oldA oldB) slot)
    (A : Matrix (Fin rows) (Fin inner) S) (B : Matrix (Fin inner) (Fin cols) S) :
    (routeExecution algorithm newA newB slot hlegal A B).output = algorithm.initialView A B := by
  funext node
  change algorithm.initialView
    (fillLeft ((ScheduledProtocol.execution (owner newA newB) (owner oldA oldB) slot hlegal (values A B)).output node))
    (fillRight ((ScheduledProtocol.execution (owner newA newB) (owner oldA oldB) slot hlegal (values A B)).output node)) node = _
  have hreceived :
      (ScheduledProtocol.execution (owner newA newB) (owner oldA oldB) slot hlegal (values A B)).output node =
        initialView oldA oldB A B node := by
    funext packet
    exact ScheduledProtocol.output_exact (owner newA newB) (owner oldA oldB) slot hlegal (values A B) node packet
  rw [hreceived]
  exact completion_correct algorithm A B node

/-- One fixed legal program realizes any public change of balanced input
ownership. The payload alphabet is an explicit tagged sum. -/
theorem exists_relocated_algorithm [Fintype S] (Lnew Lold : ℕ)
    (algorithm : MatrixAlgorithm.{uS,uView,uState,uPayload} n rows inner cols S oldA oldB)
    (newA : Fin rows → Fin inner → Fin n) (newB : Fin inner → Fin cols → Fin n)
    (hnewA : ∀ node, (Finset.univ.filter (fun ik : Fin rows × Fin inner => newA ik.1 ik.2 = node)).card ≤ Lnew)
    (hnewB : ∀ node, (Finset.univ.filter (fun kj : Fin inner × Fin cols => newB kj.1 kj.2 = node)).card ≤ Lnew)
    (holdA : ∀ node, (Finset.univ.filter (fun ik : Fin rows × Fin inner => oldA ik.1 ik.2 = node)).card ≤ Lold)
    (holdB : ∀ node, (Finset.univ.filter (fun kj : Fin inner × Fin cols => oldB kj.1 kj.2 = node)).card ≤ Lold) :
    ∃ result : MatrixAlgorithm.{uS,uS,max uS uState,max uS uPayload}
        n rows inner cols S newA newB,
      result.rounds = 4 * (Lnew + Lold) + algorithm.rounds ∧
      result.ownerOut = algorithm.ownerOut ∧
      @Fintype.card result.Payload result.payloadFinite =
        Fintype.card (Packet rows inner cols) * Fintype.card S +
          @Fintype.card algorithm.Payload algorithm.payloadFinite := by
  classical
  let _ := algorithm.payloadFinite
  let D := 2 * (Lnew + Lold)
  obtain ⟨slot, hlegal⟩ := StaticRouting.exists_schedule (owner newA newB) (owner oldA oldB) D
    (fun node => (owner_load newA newB hnewA hnewB node).trans (by dsimp [D]; omega))
    (fun node => (owner_load oldA oldB holdA holdB node).trans (by dsimp [D]; omega))
  let code := (routeProgram algorithm newA newB slot).seq
    (algorithm.program.mapPayload Sum.inr decodeAlgorithm)
  let execute A B : code.Execution (initialView newA newB A B) :=
    (routeExecution algorithm newA newB slot hlegal A B).seq
      (((algorithm.execute A B).mapPayload Sum.inr decodeAlgorithm (fun _ => rfl)).rebaseViews
        (routeExecution_output algorithm newA newB slot hlegal A B))
  let result : MatrixAlgorithm.{uS,uS,max uS uState,max uS uPayload}
      n rows inner cols S newA newB := {
    View := ScheduledProtocol.Lookup (Packet rows inner cols) S
    State := ScheduledProtocol.State (Packet rows inner cols) S × algorithm.State
    Payload := Word rows inner cols S algorithm.Payload
    payloadFinite := inferInstance
    rounds := 2 * D + algorithm.rounds
    ownerOut := algorithm.ownerOut
    initialView := initialView newA newB
    locality := initialView_locality newA newB
    program := code
    execute := execute
    correct := by
      intro A B node i j howner
      have h := algorithm.correct A B node i j howner
      simp only [execute, Network.Program.Execution.seq_output,
        Network.Program.Execution.rebaseViews_output]
      have hout := Network.Program.Execution.mapPayload_output
        (Word := Word rows inner cols S algorithm.Payload)
        (algorithm.execute A B) Sum.inr decodeAlgorithm (fun _ => rfl) node
      exact (congrArg (fun output => output i j) hout).trans h
  }
  refine ⟨result, ?_, rfl, ?_⟩
  · dsimp [result, D]
    omega
  · change Fintype.card (Word rows inner cols S algorithm.Payload) = _
    simp only [Word, Fintype.card_sum, Fintype.card_prod]


/-- Polynomial message budgets survive input normalization. This inequality
counts original entry labels, entry values and the original algorithm words. -/
theorem relocated_word_card_le {n rows inner cols e C : ℕ}
    (hn : 1 < n) (hrows : rows ≤ n) (hinner : inner ≤ n) (hcols : cols ≤ n)
    (q p : ℕ) (hq : q ≤ n ^ e) (hp : p ≤ n ^ C) :
    Fintype.card (Packet rows inner cols) * q + p ≤ n ^ (e + C + 4) := by
  have hpacket : Fintype.card (Packet rows inner cols) ≤ 2 * n ^ 2 := by
    simp only [Packet, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have ha := Nat.mul_le_mul hrows hinner
    have hb := Nat.mul_le_mul hinner hcols
    nlinarith only [ha, hb]
  have he : 1 ≤ n ^ e := Nat.succ_le_of_lt (pow_pos (by omega : 0 < n) e)
  have hc : 1 ≤ n ^ C := Nat.succ_le_of_lt (pow_pos (by omega : 0 < n) C)
  have hqe : q ≤ n ^ e * n ^ C := hq.trans (by simpa using Nat.mul_le_mul_left (n ^ e) hc)
  have hpc : p ≤ n ^ e * n ^ C := hp.trans (by simpa using Nat.mul_le_mul_right (n ^ C) he)
  have htwo : 4 ≤ n ^ 2 := by nlinarith
  have hfour := Nat.mul_le_mul_right (n ^ 2) htwo
  have hpower : 2 * n ^ 2 + 1 ≤ n ^ 4 := by nlinarith only [htwo, hfour]
  calc
    _ ≤ (2 * n ^ 2) * (n ^ e * n ^ C) + n ^ e * n ^ C :=
      Nat.add_le_add (Nat.mul_le_mul hpacket hqe) hpc
    _ = (2 * n ^ 2 + 1) * (n ^ e * n ^ C) := by ring
    _ ≤ n ^ 4 * (n ^ e * n ^ C) := Nat.mul_le_mul_right _ hpower
    _ = n ^ (e + C + 4) := by
      simp only [← pow_add]
      congr 1
      omega

end RectangularMM.InputRelocation
