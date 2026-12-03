module

public import RectangularMM.ExecutionDeterminism
public import RectangularMM.NDNUpperBound

@[expose] public section

/-! # A common operational statement interface for matrix multiplication
The code and output assignment are selected before private matrix entries.
Initial-view locality forbids hidden remote input. Every execution is legal,
and global determinism makes the chosen execution witness immaterial.
-/

universe uS uView uState uPayload

namespace RectangularMM

structure MatrixAlgorithm (n rows inner cols : ℕ) (S : Type uS) [Semiring S]
    (ownerA : Fin rows → Fin inner → Fin n) (ownerB : Fin inner → Fin cols → Fin n) where
  View : Type uView
  State : Type uState
  Payload : Type uPayload
  payloadFinite : Fintype Payload
  rounds : ℕ
  ownerOut : Fin rows → Fin cols → Fin n
  initialView : Matrix (Fin rows) (Fin inner) S → Matrix (Fin inner) (Fin cols) S → Fin n → View
  locality : ∀ A A' B B' node,
    (∀ i k, ownerA i k = node → A i k = A' i k) →
    (∀ k j, ownerB k j = node → B k j = B' k j) →
    initialView A B node = initialView A' B' node
  program : Network.Program (Fin n) View State Payload (Matrix (Fin rows) (Fin cols) S) rounds
  execute : ∀ A B, program.Execution (initialView A B)
  correct : ∀ A B node i j, ownerOut i j = node →
    (execute A B).output node i j = (A * B) i j

namespace MatrixAlgorithm

variable {n rows inner cols : ℕ} {S : Type uS} [Semiring S]
    {ownerA : Fin rows → Fin inner → Fin n} {ownerB : Fin inner → Fin cols → Fin n}

def WordBound (algorithm : MatrixAlgorithm n rows inner cols S ownerA ownerB) (exponent : ℕ) : Prop :=
  @Fintype.card algorithm.Payload algorithm.payloadFinite ≤ n ^ exponent

def OutputBound (algorithm : MatrixAlgorithm n rows inner cols S ownerA ownerB) (load : ℕ) : Prop :=
  ∀ node, (Finset.univ.filter (fun ij : Fin rows × Fin cols =>
    algorithm.ownerOut ij.1 ij.2 = node)).card ≤ load

/-- Correctness holds for every legal execution, not only a favorable witness. -/
theorem correct_for_any_execution (algorithm : MatrixAlgorithm n rows inner cols S ownerA ownerB)
    (A : Matrix (Fin rows) (Fin inner) S) (B : Matrix (Fin inner) (Fin cols) S)
    (execution : algorithm.program.Execution (algorithm.initialView A B))
    (node : Fin n) (i : Fin rows) (j : Fin cols) (h : algorithm.ownerOut i j = node) :
    execution.output node i j = (A * B) i j := by
  rw [Network.Program.Execution.output_unique execution (algorithm.execute A B)]
  exact algorithm.correct A B node i j h

end MatrixAlgorithm

/-- Paper Theorem 6's new block upper bound, exposed without internal routing
implementation types: local initialization, legal computation, word budget,
output balance and an explicit uniform real square-root round bound. -/
theorem ndn_block_algorithm_exists {n d κ e : ℕ} {S : Type uS} [Semiring S] [Fintype S]
    (hn : 1 < n) (hd : d ≤ n) (halphabet : Fintype.card S ≤ n ^ e)
    (ownerA : Fin n → Fin d → Fin n) (ownerB : Fin d → Fin n → Fin n)
    (hA : ∀ node, (Finset.univ.filter
      (fun ik : Fin n × Fin d => ownerA ik.1 ik.2 = node)).card ≤ κ * d)
    (hB : ∀ node, (Finset.univ.filter
      (fun kj : Fin d × Fin n => ownerB kj.1 kj.2 = node)).card ≤ κ * d) :
    ∃ algorithm : MatrixAlgorithm.{uS,uS,uS,uS} n n d n S ownerA ownerB,
      algorithm.WordBound (e + 5) ∧ algorithm.OutputBound (16 * n) ∧
      (algorithm.rounds : ℝ) ≤ ((8 * κ + 32 : ℕ) : ℝ) * (d : ℝ) * Real.sqrt (n : ℝ) := by
  classical
  obtain ⟨program, hword, houtput, hrounds, hcorrect⟩ :=
    NDNUpperBound.exists_word_program (S := S) hn hd halphabet ownerA ownerB hA hB
  let algorithm : MatrixAlgorithm.{uS,uS,uS,uS} n n d n S ownerA ownerB := {
    View := ScheduledProtocol.Lookup (NDNGrid.Packet n d) S
    State := ScheduledProtocol.State (NDNGrid.Packet n d) S
    Payload := NDNGrid.Packet n d × S
    payloadFinite := inferInstance
    rounds := NDNUpperBound.rounds n d κ
    ownerOut := NDNGrid.outputOwner (show 0 < n by omega)
    initialView := NDNUpperBound.initialView ownerA ownerB
    locality := fun A A' B B' node hA' hB' =>
      NDNUpperBound.initialView_locality ownerA ownerB A A' B B' node hA' hB'
    program := program
    execute := fun A B => Classical.choose (hcorrect A B)
    correct := fun A B => Classical.choose_spec (hcorrect A B)
  }
  refine ⟨algorithm, hword, houtput, ?_⟩
  have hconstant : (4 * (2 * κ + 8) : ℕ) = 8 * κ + 32 := by omega
  simpa only [algorithm, hconstant] using hrounds

end RectangularMM
