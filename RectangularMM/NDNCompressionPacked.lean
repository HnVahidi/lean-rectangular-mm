module

public import RectangularMM.NDNCompressionData
public import RectangularMM.NDNReduction

@[expose] public section

/-! # Fin-indexed interface to the packed square program

The packing's product indices are relabelled by an equivalence. This is purely
local renaming: multiplication order, physical owners and traffic are preserved.
-/

open scoped BigOperators

universe u

namespace RectangularMM.NDNCompression

def pullMatrix {I J S : Type*} (e : I ≃ J) (A : Matrix J J S) : Matrix I I S :=
  fun i j => A (e i) (e j)

theorem pullMatrix_mul {I J S : Type*} [Fintype I] [Fintype J] [Semiring S]
    (e : I ≃ J) (A B : Matrix J J S) (i j : I) :
    (pullMatrix e A * pullMatrix e B) i j = (A * B) (e i) (e j) :=
  e.sum_comp (fun k => A (e i) k * B k (e j))

theorem pull_owner_load_le {I J Node : Type*} [Fintype I] [Fintype J] [DecidableEq Node]
    (e : I ≃ J) (owner : J → J → Node) (node : Node) :
    (Finset.univ.filter (fun ij : I × I => owner (e ij.1) (e ij.2) = node)).card ≤
      (Finset.univ.filter (fun ij : J × J => owner ij.1 ij.2 = node)).card := by
  have hi : Function.Injective (fun ij : I × I => (e ij.1, e ij.2)) := by
    intro x y hxy
    exact Prod.ext (e.injective (congrArg Prod.fst hxy)) (e.injective (congrArg Prod.snd hxy))
  have h := NDNReduction.Packing.fiber_load_by_replicas
    (fun ij : I × I => (e ij.1, e ij.2)) (fun _ => ())
    (fun _ _ he => hi (congrArg Prod.fst he)) (fun ij : J × J => owner ij.1 ij.2) node
  simpa only [Fintype.card_unit, Nat.one_mul] using h

/-- A real packed oracle execution yields a compact MatrixAlgorithm on the
same n nodes, now with square matrix indices Fin(t*d). -/
theorem packed_algorithm_exists {n t d time κ : ℕ} {S State Payload : Type u}
    [Semiring S] [Fintype S] [Fintype Payload]
    (oracle : NDNReduction.Oracle n d time κ S State Payload)
    (hn : 1 < n) (hd : 0 < d) (hdn : d ≤ n) (ht : 0 < t)
    (hpack : t ^ 3 * d ≤ n) (hlarge : (8 * κ) * (8 * κ) ≤ n)
    (κsquare a b C e : ℕ) (ha : 0 < a) (hb : 0 < b)
    (halphabet : n ^ a ≤ Fintype.card S ^ b) (hscalar : Fintype.card S ≤ n ^ e)
    (hobservation : 1 + n * Fintype.card Payload ≤ n ^ C)
    (ownerA ownerB : Fin (t * d) → Fin (t * d) → Fin n)
    (hA : ∀ node, (Finset.univ.filter
      (fun ik : Fin (t * d) × Fin (t * d) => ownerA ik.1 ik.2 = node)).card ≤ κsquare * d)
    (hB : ∀ node, (Finset.univ.filter
      (fun kj : Fin (t * d) × Fin (t * d) => ownerB kj.1 kj.2 = node)).card ≤ κsquare * d) :
    ∃ algorithm : MatrixAlgorithm.{u,u,u,u} n (t * d) (t * d) (t * d) S ownerA ownerB,
      algorithm.WordBound (e + C + 4) ∧
      algorithm.OutputBound (BlockPadding.blockCount ((t * d) * (t * d)) n) ∧
      algorithm.rounds ≤ NDNReduction.costConstant κsquare κ a b C * time := by
  classical
  let coord : NDNReduction.Packing.Row t d ≃ Fin (t * d) := finProdFinEquiv
  let rowA := fun i k => ownerA (coord i) (coord k)
  let rowB := fun k j => ownerB (coord k) (coord j)
  have hrowA (node) : (Finset.univ.filter
      (fun ik : NDNReduction.Packing.Row t d × NDNReduction.Packing.Row t d =>
        rowA ik.1 ik.2 = node)).card ≤ κsquare * d :=
    (pull_owner_load_le coord ownerA node).trans (hA node)
  have hrowB (node) : (Finset.univ.filter
      (fun kj : NDNReduction.Packing.Row t d × NDNReduction.Packing.Row t d =>
        rowB kj.1 kj.2 = node)).card ≤ κsquare * d :=
    (pull_owner_load_le coord ownerB node).trans (hB node)
  obtain ⟨owner, howner, rounds, TotalState, code, htime, hword, hcorrect⟩ :=
    NDNReduction.exists_balanced_packed_square_program oracle hn hd hdn ht hpack hlarge
      κsquare a b C e ha hb halphabet hscalar hobservation rowA rowB hrowA hrowB
  let outputMap : Fin n → Matrix (NDNReduction.Packing.Row t d)
      (NDNReduction.Packing.Row t d) S → Matrix (Fin (t * d)) (Fin (t * d)) S :=
    fun _node result i j => result (coord.symm i) (coord.symm j)
  let algorithm : MatrixAlgorithm.{u,u,u,u} n (t * d) (t * d) (t * d) S ownerA ownerB := {
    View := ScheduledProtocol.Lookup (NDNReduction.Packing.Input t d) S
    State := TotalState
    Payload := NDNReduction.Word t d S Payload
    payloadFinite := inferInstance
    rounds := rounds
    ownerOut := fun i j => owner (coord.symm i) (coord.symm j)
    initialView := fun A B => NDNReduction.initialView rowA rowB (pullMatrix coord A) (pullMatrix coord B)
    locality := fun A A' B B' node hA' hB' =>
      NDNReduction.initialView_locality rowA rowB _ _ _ _ node
        (fun i k hik => hA' (coord i) (coord k) hik)
        (fun k j hkj => hB' (coord k) (coord j) hkj)
    program := code.mapOutput outputMap
    execute := fun A B => (Classical.choose (hcorrect (pullMatrix coord A) (pullMatrix coord B))).mapOutput outputMap
    correct := by
      intro A B node i j hij
      have h := Classical.choose_spec (hcorrect (pullMatrix coord A) (pullMatrix coord B))
        node (coord.symm i) (coord.symm j) hij
      change (Classical.choose (hcorrect (pullMatrix coord A) (pullMatrix coord B))).output
        node (coord.symm i) (coord.symm j) = _
      calc
        _ = (pullMatrix coord A * pullMatrix coord B) (coord.symm i) (coord.symm j) := h
        _ = (A * B) i j := by
          have he := pullMatrix_mul coord A B (coord.symm i) (coord.symm j)
          simpa only [Equiv.apply_symm_apply] using he
  }
  refine ⟨algorithm, hword, ?_, htime⟩
  intro node
  exact (pull_owner_load_le coord.symm owner node).trans (howner node)

end RectangularMM.NDNCompression
