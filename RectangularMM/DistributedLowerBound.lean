module

public import RectangularMM.LowerBound
public import RectangularMM.OutputOwnership
public import Init.Data.Nat.Sqrt.Lemmas

@[expose] public section

/-!
# Arbitrary fixed output ownership across n processors

Every output position has an owner, chosen independently of input values.
Each receiver has local initial information, a bounded incoming transcript,
and a correct output decoder. A global algorithm supplies such data; the
lower bound holds even for arbitrary transcript encodings, so no outgoing
traffic restriction is needed for this information-theoretic argument.
-/

open scoped BigOperators

namespace RectangularMM

/-- Exact finite lower bound for n processors and arbitrary fixed output
ownership. All processors' initial views may depend on their initially known
entries by an arbitrary function. Payloads may encode entries arbitrarily. -/
theorem distributed_rectangular_round_bound
    {S View Payload : Type*} [Semiring S] [Fintype S] [Fintype Payload]
    (n d s κ rounds a b C : ℕ)
    (hn : 1 < n) (hd : 0 < d) (hs : 0 < s)
    (hscale : 8 * κ ≤ s) (hsquare : s * s ≤ n)
    (owner : Fin n → Fin n → Fin n)
    (knownA : Fin n → Fin n → Finset (Fin d))
    (knownB : Fin n → Finset (Fin d × Fin n))
    (hknownA : ∀ p, (∑ i, (knownA p i).card) ≤ κ * d)
    (hknownB : ∀ p, (knownB p).card ≤ κ * d)
    (ha : 0 < a) (hb : 0 < b)
    (halphabet : n ^ a ≤ Fintype.card S ^ b)
    (hobservation : 1 + n * Fintype.card Payload ≤ n ^ C)
    (view : Fin n → Matrix (Fin n) (Fin d) S → Matrix (Fin d) (Fin n) S → View)
    (encode : Fin n → Matrix (Fin n) (Fin d) S → Matrix (Fin d) (Fin n) S →
      Communication.Transcript (Fin n) Payload rounds)
    (decode : Fin n → View → Communication.Transcript (Fin n) Payload rounds →
      Matrix (Fin n) (Fin n) S)
    (locality : ∀ p A A' B B',
      (∀ i k, k ∈ knownA p i → A i k = A' i k) →
      (∀ k j, (k, j) ∈ knownB p → B k j = B' k j) → view p A B = view p A' B')
    (correct : ∀ p A B i j, owner i j = p →
      decode p (view p A B) (encode p A B) i j = (A * B) i j) :
    a * s * min d s ≤ 8 * b * C * rounds := by
  classical
  obtain ⟨p, hp⟩ := exists_owner_many_outputs n (by omega) owner
  apply rectangular_receiver_round_bound d s κ rounds hd hs hscale
    (fun i => Finset.univ.filter (fun j => owner i j = p))
    (hsquare.trans hp) (knownA p) (knownB p) (hknownA p) (hknownB p)
    n a b C hn ha hb halphabet (by simpa using hobservation)
    (view p) (encode p) (decode p) (locality p)
  intro A B i j hj
  exact correct p A B i j (Finset.mem_filter.mp hj).2

/-- The floor-square-root specialization covers every sufficiently large n,
without a perfect-square or divisibility premise. This is the repaired
large-alphabet NDN lower bound in explicit finite form. -/
theorem distributed_rectangular_sqrt_round_bound
    {S View Payload : Type*} [Semiring S] [Fintype S] [Fintype Payload]
    (n d κ rounds a b C : ℕ) (hn : 1 < n) (hd : 0 < d)
    (hlarge : (8 * κ) * (8 * κ) ≤ n)
    (owner : Fin n → Fin n → Fin n)
    (knownA : Fin n → Fin n → Finset (Fin d))
    (knownB : Fin n → Finset (Fin d × Fin n))
    (hknownA : ∀ p, (∑ i, (knownA p i).card) ≤ κ * d)
    (hknownB : ∀ p, (knownB p).card ≤ κ * d)
    (ha : 0 < a) (hb : 0 < b)
    (halphabet : n ^ a ≤ Fintype.card S ^ b)
    (hobservation : 1 + n * Fintype.card Payload ≤ n ^ C)
    (view : Fin n → Matrix (Fin n) (Fin d) S → Matrix (Fin d) (Fin n) S → View)
    (encode : Fin n → Matrix (Fin n) (Fin d) S → Matrix (Fin d) (Fin n) S →
      Communication.Transcript (Fin n) Payload rounds)
    (decode : Fin n → View → Communication.Transcript (Fin n) Payload rounds →
      Matrix (Fin n) (Fin n) S)
    (locality : ∀ p A A' B B',
      (∀ i k, k ∈ knownA p i → A i k = A' i k) →
      (∀ k j, (k, j) ∈ knownB p → B k j = B' k j) → view p A B = view p A' B')
    (correct : ∀ p A B i j, owner i j = p →
      decode p (view p A B) (encode p A B) i j = (A * B) i j) :
    a * Nat.sqrt n * min d (Nat.sqrt n) ≤ 8 * b * C * rounds := by
  have hs : 0 < Nat.sqrt n := by
    by_contra h
    have hz : Nat.sqrt n = 0 := by omega
    have hlt := Nat.lt_succ_sqrt n
    rw [hz] at hlt
    omega
  have hscale : 8 * κ ≤ Nat.sqrt n := by
    by_contra h
    have hle : Nat.sqrt n + 1 ≤ 8 * κ := by omega
    have hsq := Nat.mul_self_le_mul_self hle
    have hlt := Nat.lt_succ_sqrt n
    simp only [Nat.succ_eq_add_one] at hlt
    omega
  exact distributed_rectangular_round_bound n d (Nat.sqrt n) κ rounds a b C
    hn hd hs hscale (Nat.sqrt_le n) owner knownA knownB hknownA hknownB
    ha hb halphabet hobservation view encode decode locality correct

end RectangularMM
