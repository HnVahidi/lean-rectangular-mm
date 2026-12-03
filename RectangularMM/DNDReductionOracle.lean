module

public import RectangularMM.Network
public import RectangularMM.BlockPadding

@[expose] public section

/-! # Operational oracle contract for the DND-to-square reduction

The oracle is one fixed local program with real executions and matrix-product
correctness for every input. Input indices have unique, public owners. Its
output owners are fixed. No desired reduction cost is an oracle premise.
-/

open scoped BigOperators

namespace RectangularMM.DNDReduction

abbrev RawView (n d : ℕ) (S : Type*) :=
  (Fin d × Fin n → Option S) × (Fin n × Fin d → Option S)

def rawView {n d : ℕ} {S : Type*}
    (ownerA : Fin d → Fin n → Fin n) (ownerB : Fin n → Fin d → Fin n)
    (A : Matrix (Fin d) (Fin n) S) (B : Matrix (Fin n) (Fin d) S)
    (node : Fin n) : RawView n d S :=
  (fun ik => if ownerA ik.1 ik.2 = node then some (A ik.1 ik.2) else none,
   fun kj => if ownerB kj.1 kj.2 = node then some (B kj.1 kj.2) else none)

def knownA {n d : ℕ} (ownerA : Fin d → Fin n → Fin n) (node : Fin n) :
    Finset (Fin d × Fin n) := Finset.univ.filter (fun ik => ownerA ik.1 ik.2 = node)

def knownB {n d : ℕ} (ownerB : Fin n → Fin d → Fin n) (node : Fin n) :
    Finset (Fin n × Fin d) := Finset.univ.filter (fun kj => ownerB kj.1 kj.2 = node)

theorem rawView_locality {n d : ℕ} {S : Type*}
    (ownerA : Fin d → Fin n → Fin n) (ownerB : Fin n → Fin d → Fin n)
    (node : Fin n) (A A' : Matrix (Fin d) (Fin n) S)
    (B B' : Matrix (Fin n) (Fin d) S)
    (hA : ∀ i k, (i, k) ∈ knownA ownerA node → A i k = A' i k)
    (hB : ∀ k j, (k, j) ∈ knownB ownerB node → B k j = B' k j) :
    rawView ownerA ownerB A B node = rawView ownerA ownerB A' B' node := by
  apply Prod.ext
  · funext ik
    by_cases h : ownerA ik.1 ik.2 = node
    · simp only [rawView, h, ite_true, Option.some.injEq]
      exact hA _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · simp [rawView, h]
  · funext kj
    by_cases h : ownerB kj.1 kj.2 = node
    · simp only [rawView, h, ite_true, Option.some.injEq]
      exact hB _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · simp [rawView, h]

structure Oracle (n d time κ : ℕ) (S State Payload : Type*) [Semiring S] where
  ownerA : Fin d → Fin n → Fin n
  ownerB : Fin n → Fin d → Fin n
  ownerC : Fin d → Fin d → Fin n
  inputA_bound : ∀ node, (knownA ownerA node).card ≤ κ * d
  inputB_bound : ∀ node, (knownB ownerB node).card ≤ κ * d
  program : Network.Program (Fin n) (RawView n d S) State Payload
    (Matrix (Fin d) (Fin d) S) time
  execute : ∀ A : Matrix (Fin d) (Fin n) S, ∀ B : Matrix (Fin n) (Fin d) S,
    program.Execution (rawView ownerA ownerB A B)
  correct : ∀ A B node i j, ownerC i j = node →
    (execute A B).output node i j = (A * B) i j

namespace Oracle

variable {n d time κ : ℕ} {S State Payload : Type*} [Semiring S]

def outputCount (oracle : Oracle n d time κ S State Payload) (node : Fin n) : ℕ :=
  ∑ i : Fin d, (Finset.univ.filter (fun j : Fin d => oracle.ownerC i j = node)).card

theorem outputCount_eq_card (oracle : Oracle n d time κ S State Payload)
    (node : Fin n) :
    oracle.outputCount node =
      (Finset.univ.filter (fun ij : Fin d × Fin d => oracle.ownerC ij.1 ij.2 = node)).card := by
  calc
    _ = ∑ i : Fin d, ∑ j : Fin d,
        if oracle.ownerC i j = node then (1 : ℕ) else 0 := by simp [outputCount]
    _ = ∑ ij : Fin d × Fin d,
        if oracle.ownerC ij.1 ij.2 = node then (1 : ℕ) else 0 :=
      (Fintype.sum_prod_type
        (fun ij : Fin d × Fin d => if oracle.ownerC ij.1 ij.2 = node then (1 : ℕ) else 0)).symm
    _ = _ := by simp

variable [Fintype S] [Fintype Payload]

/-- The stronger per-receiver conclusion of the direct DND proof applies to
the oracle's actual executions, even if its internal destinations are adaptive. -/
theorem receiver_bound (oracle : Oracle n d time κ S State Payload)
    (hn : 1 < n) (hd : 0 < d) (hdn : d ≤ n) (hlarge : 8 * κ * κ ≤ n)
    (a b C : ℕ) (ha : 0 < a) (hb : 0 < b)
    (halphabet : n ^ a ≤ Fintype.card S ^ b)
    (hobservation : 1 + n * Fintype.card Payload ≤ n ^ C)
    (node : Fin n) (hmass : d * d ≤ n * oracle.outputCount node) :
    a * oracle.outputCount node ≤ 4 * b * C * time := by
  apply dnd_receiver_round_bound n d κ time a b C hn hd hdn hlarge
    (fun i => Finset.univ.filter (fun j => oracle.ownerC i j = node)) hmass
    (knownA oracle.ownerA node) (knownB oracle.ownerB node)
    (oracle.inputA_bound node) (oracle.inputB_bound node) ha hb halphabet
    (by simpa using hobservation)
    (fun A B => rawView oracle.ownerA oracle.ownerB A B node)
    (fun A B => (oracle.execute A B).incoming node)
    (fun initial incoming => (oracle.program.receiver node).run initial incoming)
    (rawView_locality oracle.ownerA oracle.ownerB node)
  intro A B i j hj
  have h := oracle.correct A B node i j (Finset.mem_filter.mp hj).2
  rw [Network.Program.Execution.output_eq_run] at h
  exact h

theorem round_bound (oracle : Oracle n d time κ S State Payload)
    (hn : 1 < n) (hd : 0 < d) (hdn : d ≤ n) (hlarge : 8 * κ * κ ≤ n)
    (a b C : ℕ) (ha : 0 < a) (hb : 0 < b)
    (halphabet : n ^ a ≤ Fintype.card S ^ b)
    (hobservation : 1 + n * Fintype.card Payload ≤ n ^ C) :
    a * d * d ≤ 4 * b * C * time * n := by
  exact Network.dnd_execution_round_bound n d κ time a b C hn hd hdn hlarge
    oracle.ownerC (knownA oracle.ownerA) (knownB oracle.ownerB)
    oracle.inputA_bound oracle.inputB_bound ha hb halphabet hobservation
    (fun node A B => rawView oracle.ownerA oracle.ownerB A B node)
    oracle.program oracle.execute (rawView_locality oracle.ownerA oracle.ownerB) oracle.correct

/-- Every processor's fixed output load is bounded by the oracle's worst-case
time. Receivers below the average use the global direct lower bound. -/
theorem output_load_bound (oracle : Oracle n d time κ S State Payload)
    (hn : 1 < n) (hd : 0 < d) (hdn : d ≤ n) (hlarge : 8 * κ * κ ≤ n)
    (a b C : ℕ) (ha : 0 < a) (hb : 0 < b)
    (halphabet : n ^ a ≤ Fintype.card S ^ b)
    (hobservation : 1 + n * Fintype.card Payload ≤ n ^ C) (node : Fin n) :
    oracle.outputCount node ≤ 4 * b * C * time := by
  have hone : 1 ≤ a := by omega
  by_cases hmass : d * d ≤ n * oracle.outputCount node
  · have h := oracle.receiver_bound hn hd hdn hlarge a b C ha hb halphabet hobservation node hmass
    have hm := Nat.mul_le_mul_right (oracle.outputCount node) hone
    nlinarith only [h, hm]
  · have h := oracle.round_bound hn hd hdn hlarge a b C ha hb halphabet hobservation
    have hm := Nat.mul_le_mul_right (d * d) hone
    have hscaled : n * oracle.outputCount node ≤ n * (4 * b * C * time) := by
      nlinarith only [h, hm, hmass]
    exact Nat.le_of_mul_le_mul_left hscaled (by omega)

/-- The O(n) cache/finalization overhead is absorbed by the block calls,
without imposing an additional restriction on epsilon or the square exponent. -/
theorem preprocessing_absorbed (oracle : Oracle n d time κ S State Payload)
    (hn : 1 < n) (hd : 0 < d) (hdn : d ≤ n) (hlarge : 8 * κ * κ ≤ n)
    (a b C : ℕ) (ha : 0 < a) (hb : 0 < b)
    (halphabet : n ^ a ≤ Fintype.card S ^ b)
    (hobservation : 1 + n * Fintype.card Payload ≤ n ^ C) :
    n ≤ (4 * b * C) *
      (BlockPadding.blockCount n d * BlockPadding.blockCount n d) * time := by
  have h := oracle.round_bound hn hd hdn hlarge a b C ha hb halphabet hobservation
  have hone := Nat.mul_le_mul_right (d * d) (show 1 ≤ a by omega)
  have hdtime : d * d ≤ 4 * b * C * time * n := by nlinarith only [h, hone]
  have hcover := (BlockPadding.cover_and_size n d (by omega) hd).1
  have hsq := Nat.mul_self_le_mul_self hcover
  have hscaled := Nat.mul_le_mul_left
    (BlockPadding.blockCount n d * BlockPadding.blockCount n d) hdtime
  have hfinal : n * n ≤ n * ((4 * b * C) *
      (BlockPadding.blockCount n d * BlockPadding.blockCount n d) * time) := by
    nlinarith only [hsq, hscaled]
  exact Nat.le_of_mul_le_mul_left hfinal (by omega)

end Oracle
end RectangularMM.DNDReduction
