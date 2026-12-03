module

public import RectangularMM.Network
public import RectangularMM.ForbiddenExposure

@[expose] public section

/-! # An operational NDN oracle and the required output-load bound
The oracle is one fixed local program for all inputs. The marked-output bound
is proved using its actual executions, not postulated as part of the contract.
-/

open scoped BigOperators

namespace RectangularMM.NDNReduction

abbrev RawView (n d : ℕ) (S : Type*) :=
  (Fin n × Fin d → Option S) × (Fin d × Fin n → Option S)

def rawView {n d : ℕ} {S : Type*}
    (ownerA : Fin n → Fin d → Fin n) (ownerB : Fin d → Fin n → Fin n)
    (A : Matrix (Fin n) (Fin d) S) (B : Matrix (Fin d) (Fin n) S)
    (node : Fin n) : RawView n d S :=
  (fun ik => if ownerA ik.1 ik.2 = node then some (A ik.1 ik.2) else none,
   fun kj => if ownerB kj.1 kj.2 = node then some (B kj.1 kj.2) else none)

def knownA {n d : ℕ} (ownerA : Fin n → Fin d → Fin n) (node : Fin n) :
    Finset (Fin n × Fin d) := Finset.univ.filter (fun ik => ownerA ik.1 ik.2 = node)

def knownARow {n d : ℕ} (ownerA : Fin n → Fin d → Fin n) (node i : Fin n) :
    Finset (Fin d) := Finset.univ.filter (fun k => ownerA i k = node)

def knownB {n d : ℕ} (ownerB : Fin d → Fin n → Fin n) (node : Fin n) :
    Finset (Fin d × Fin n) := Finset.univ.filter (fun kj => ownerB kj.1 kj.2 = node)

theorem knownA_sum {n d : ℕ} (ownerA : Fin n → Fin d → Fin n) (node : Fin n) :
    (∑ i, (knownARow ownerA node i).card) = (knownA ownerA node).card := by
  calc
    _ = ∑ i : Fin n, ∑ k : Fin d,
        if ownerA i k = node then (1 : ℕ) else 0 := by simp [knownARow]
    _ = ∑ ik : Fin n × Fin d,
        if ownerA ik.1 ik.2 = node then (1 : ℕ) else 0 :=
      (Fintype.sum_prod_type (fun ik : Fin n × Fin d =>
        if ownerA ik.1 ik.2 = node then (1 : ℕ) else 0)).symm
    _ = _ := by simp [knownA]

theorem rawView_locality {n d : ℕ} {S : Type*}
    (ownerA : Fin n → Fin d → Fin n) (ownerB : Fin d → Fin n → Fin n)
    (node : Fin n) (A A' : Matrix (Fin n) (Fin d) S)
    (B B' : Matrix (Fin d) (Fin n) S)
    (hA : ∀ i k, k ∈ knownARow ownerA node i → A i k = A' i k)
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
  ownerA : Fin n → Fin d → Fin n
  ownerB : Fin d → Fin n → Fin n
  ownerC : Fin n → Fin n → Fin n
  inputA_bound : ∀ node, (knownA ownerA node).card ≤ κ * d
  inputB_bound : ∀ node, (knownB ownerB node).card ≤ κ * d
  output_bound : ∀ node,
    (Finset.univ.filter (fun ij : Fin n × Fin n => ownerC ij.1 ij.2 = node)).card ≤ κ * n
  program : Network.Program (Fin n) (RawView n d S) State Payload
    (Matrix (Fin n) (Fin n) S) time
  execute : ∀ A : Matrix (Fin n) (Fin d) S, ∀ B : Matrix (Fin d) (Fin n) S,
    program.Execution (rawView ownerA ownerB A B)
  correct : ∀ A B node i j, ownerC i j = node →
    (execute A B).output node i j = (A * B) i j

namespace Oracle

variable {n d time κ : ℕ} {S State Payload : Type*} [Semiring S]
    [Fintype S] [Fintype Payload]

theorem round_bound (oracle : Oracle n d time κ S State Payload)
    (hn : 1 < n) (hd : 0 < d) (hlarge : (8 * κ) * (8 * κ) ≤ n)
    (a b C : ℕ) (ha : 0 < a) (hb : 0 < b)
    (halphabet : n ^ a ≤ Fintype.card S ^ b)
    (hobservation : 1 + n * Fintype.card Payload ≤ n ^ C) :
    a * Nat.sqrt n * min d (Nat.sqrt n) ≤ 8 * b * C * time := by
  apply Network.ndn_execution_round_bound n d κ time a b C hn hd hlarge
    oracle.ownerC (knownARow oracle.ownerA) (knownB oracle.ownerB)
    (fun node => by rw [knownA_sum]; exact oracle.inputA_bound node)
    oracle.inputB_bound ha hb halphabet hobservation
    (fun node A B => rawView oracle.ownerA oracle.ownerB A B node)
    oracle.program oracle.execute
    (rawView_locality oracle.ownerA oracle.ownerB)
  exact oracle.correct

/-- A receiver cannot own too many required diagonal positions, even when
its full output ownership is much larger. The row-degree premise is precisely
the geometry of the packed diagonal blocks. -/
theorem marked_output_bound (oracle : Oracle n d time κ S State Payload)
    (hn : 1 < n) (hd : 0 < d)
    (a b C : ℕ) (ha : 0 < a) (hb : 0 < b)
    (halphabet : n ^ a ≤ Fintype.card S ^ b)
    (hobservation : 1 + n * Fintype.card Payload ≤ n ^ C)
    (node : Fin n) (neighbors : Fin n → Finset (Fin n))
    (hdegree : ∀ i, (neighbors i).card ≤ d)
    (howned : ∀ i j, j ∈ neighbors i → oracle.ownerC i j = node) :
    a * (∑ i, (neighbors i).card) ≤ 2 * b * C * time + 2 * a * κ * d := by
  obtain ⟨c, hc⟩ := distinct_neighbor_polynomial_information_bound_avoiding
    (S := S) (View := RawView n d S) (Node := Fin n) (Payload := Payload)
    d d hd le_rfl neighbors (knownARow oracle.ownerA node) hdegree
    n a b C hn ha hb halphabet (by simpa using hobservation)
  have h := hc time
    (fun A => rawView oracle.ownerA oracle.ownerB A (selector (S := S) c) node)
    (fun A => (oracle.execute A (selector (S := S) c)).incoming node)
    (fun initial incoming => (oracle.program.receiver node).run initial incoming)
    (fun A A' hA => rawView_locality oracle.ownerA oracle.ownerB node
      A A' _ _ hA (fun _ _ _ => rfl))
    (fun A i j hj => by
      have hh := oracle.correct A (selector (S := S) c) node i j (howned i j hj)
      rw [Network.Program.Execution.output_eq_run] at hh
      exact hh)
  rw [knownA_sum] at h
  have hfactor : d * (a * (∑ i, (neighbors i).card)) ≤
      d * (2 * b * C * time + 2 * a * (knownA oracle.ownerA node).card) := by
    nlinarith only [h]
  have hcancel := Nat.le_of_mul_le_mul_left hfactor hd
  have hknown := Nat.mul_le_mul_left (2 * a) (oracle.inputA_bound node)
  nlinarith only [hcancel, hknown]

end Oracle

/-- The packed square side is controlled by the already proved NDN lower-bound
scale; hence direct replication and gathering can be absorbed into oracle time. -/
theorem packed_side_le_lower_scale (n d t : ℕ) (hn : 1 < n) (hd : 0 < d)
    (ht : 0 < t) (hpack : t ^ 3 * d ≤ n) :
    t * d ≤ 4 * (Nat.sqrt n * min d (Nat.sqrt n)) := by
  let s := Nat.sqrt n
  change t * d ≤ 4 * (s * min d s)
  have hs : 0 < s := by
    by_contra h
    have hz : Nat.sqrt n = 0 := by dsimp [s] at h; omega
    have hlt := Nat.lt_succ_sqrt n
    rw [hz] at hlt
    omega
  have hsquare := Nat.sqrt_le n
  have hnext := Nat.lt_succ_sqrt n
  change n < (s + 1) * (s + 1) at hnext
  have htd : 1 ≤ t * d := Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (Nat.mul_pos ht hd))
  have ht2 : t * t ≤ n := by
    have hh := Nat.mul_le_mul_left (t * t) htd
    nlinarith only [hh, hpack]
  have hts : t ≤ s := by
    by_contra h
    have hh := Nat.mul_self_le_mul_self (show s + 1 ≤ t by omega)
    omega
  by_cases hds : d ≤ s
  · simp only [Nat.min_eq_left hds]
    nlinarith
  · have htdn : t * d ≤ n := by
      have hsq : 1 ≤ t * t := Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (Nat.mul_pos ht ht))
      have hh := Nat.mul_le_mul_left (t * d) hsq
      nlinarith only [hh, hpack]
    simp only [Nat.min_eq_right (by omega : s ≤ d)]
    nlinarith

namespace Oracle

variable {n d time κ : ℕ} {S State Payload : Type*} [Semiring S]
    [Fintype S] [Fintype Payload]

theorem packed_preprocessing_absorbed (oracle : Oracle n d time κ S State Payload)
    (hn : 1 < n) (hd : 0 < d) (hlarge : (8 * κ) * (8 * κ) ≤ n)
    (a b C t : ℕ) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (hpack : t ^ 3 * d ≤ n)
    (halphabet : n ^ a ≤ Fintype.card S ^ b)
    (hobservation : 1 + n * Fintype.card Payload ≤ n ^ C) :
    t * d ≤ 32 * b * C * time := by
  have hside := packed_side_le_lower_scale n d t hn hd ht hpack
  have hround := oracle.round_bound hn hd hlarge a b C ha hb halphabet hobservation
  have hscale := Nat.mul_le_mul_right (Nat.sqrt n * min d (Nat.sqrt n))
    (show 1 ≤ a by omega)
  nlinarith only [hside, hround, hscale]

end Oracle
end RectangularMM.NDNReduction
