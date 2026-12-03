module

public import RectangularMM.LocalProtocol
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Finite bit-word communication lower bound
The floor binary word length is `Nat.log 2 n`. Sender identity, silence and
all variable-length words are charged in the observation alphabet. A decoder
of the incoming transcript is fixed independently of the unknown vector.
The abstract encoding theorem allows every transcript, a relaxation that is
sound for a lower bound. The receiver corollary explicitly fixes initial view.
-/

namespace RectangularMM.CommunicationBits

open Communication

/-- A word cap measured against the floor binary word length gives a uniform
bound on the complete incoming-observation alphabet. The payload estimate
`2^(w+1)` includes all binary strings of lengths at most w. -/
theorem observation_bound {n C w : ℕ} {Payload : Type*} [Fintype Payload]
    (hn : 2 ≤ n) (hw : w ≤ C * (Nat.log 2 n + 1))
    (hPayload : Fintype.card Payload ≤ 2 ^ (w + 1)) :
    1 + n * Fintype.card Payload ≤ 2 ^ ((2 * C + 4) * Nat.log 2 n) := by
  let L := Nat.log 2 n
  have hL : 0 < L := Nat.log_pos (by decide) hn
  have hsucc : L + 1 ≤ 2 * L := by omega
  have hnPow : n ≤ 2 ^ (2 * L) := by
    exact (Nat.le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n)).trans
      (Nat.pow_le_pow_right (by decide) hsucc)
  have hwScaled := Nat.mul_le_mul_left C hsucc
  have hwPow : w + 1 ≤ (2 * C + 1) * L := by
    change w ≤ C * (L + 1) at hw
    nlinarith only [hw, hwScaled, hL]
  have hP : Fintype.card Payload ≤ 2 ^ ((2 * C + 1) * L) :=
    hPayload.trans (Nat.pow_le_pow_right (by decide) hwPow)
  have hproduct : n * Fintype.card Payload ≤ 2 ^ ((2 * C + 3) * L) := by
    calc
      _ ≤ 2 ^ (2 * L) * 2 ^ ((2 * C + 1) * L) := Nat.mul_le_mul hnPow hP
      _ = _ := by rw [← pow_add]; congr 1; ring
  have hpositive : 1 ≤ 2 ^ ((2 * C + 3) * L) := by
    have h : 0 < 2 ^ ((2 * C + 3) * L) := Nat.pow_pos (by decide)
    omega
  calc
    _ ≤ 2 * 2 ^ ((2 * C + 3) * L) := by omega
    _ = 2 ^ ((2 * C + 3) * L + 1) := by rw [pow_succ']
    _ ≤ 2 ^ ((2 * C + 4) * L) :=
      Nat.pow_le_pow_right (by decide) (by nlinarith only [hL])

/-- Arbitrary bit lengths satisfy the finite information bound; no divisibility
by a word length is required. The decoder has no input-dependent side view. -/
theorem bit_count_round_bound {n bitLength C w rounds : ℕ} {Payload : Type*}
    [Fintype Payload] (hn : 2 ≤ n) (hw : w ≤ C * (Nat.log 2 n + 1))
    (hPayload : Fintype.card Payload ≤ 2 ^ (w + 1))
    (encode : (Fin bitLength → Fin 2) → Transcript (Fin n) Payload rounds)
    (decode : Transcript (Fin n) Payload rounds → (Fin bitLength → Fin 2))
    (correct : ∀ x, decode (encode x) = x) :
    bitLength ≤ ((2 * C + 4) * Nat.log 2 n) * rounds := by
  have hcapacity : 2 ^ bitLength ≤ (1 + n * Fintype.card Payload) ^ rounds := by
    simpa only [Fintype.card_fin] using
      recoverable_vector_capacity 2 bitLength rounds encode decode correct
  have hpower := hcapacity.trans (Nat.pow_le_pow_left
    (observation_bound hn hw hPayload) rounds)
  rw [← pow_mul] at hpower
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpower

/-- The arbitrary-length bound for an actual deterministic receiver with one
fixed initial view across all vectors. Its memory and state may be infinite. -/
theorem fixed_view_bit_count_round_bound
    {n bitLength C w rounds : ℕ} {Payload View State Output : Type*} [Fintype Payload]
    (hn : 2 ≤ n) (hw : w ≤ C * (Nat.log 2 n + 1))
    (hPayload : Fintype.card Payload ≤ 2 ^ (w + 1))
    (receiver : LocalProtocol.Receiver View State (Fin n) Payload Output rounds)
    (view : View)
    (incoming : (Fin bitLength → Fin 2) → Transcript (Fin n) Payload rounds)
    (recover : Output → (Fin bitLength → Fin 2))
    (correct : ∀ x, recover (receiver.run view (incoming x)) = x) :
    bitLength ≤ ((2 * C + 4) * Nat.log 2 n) * rounds :=
  bit_count_round_bound hn hw hPayload incoming (fun trace => recover (receiver.run view trace)) correct

/-- Paper Lemma 8, in a natural-number finite form: recovering b times the
floor binary word length bits requires at least b/(2C+4) rounds. The decoder
is fixed and has no input-dependent side information. -/
theorem binary_vector_round_bound {n b C w rounds : ℕ} {Payload : Type*}
    [Fintype Payload] (hn : 2 ≤ n) (hw : w ≤ C * (Nat.log 2 n + 1))
    (hPayload : Fintype.card Payload ≤ 2 ^ (w + 1))
    (encode : (Fin (b * Nat.log 2 n) → Fin 2) → Transcript (Fin n) Payload rounds)
    (decode : Transcript (Fin n) Payload rounds → (Fin (b * Nat.log 2 n) → Fin 2))
    (correct : ∀ x, decode (encode x) = x) :
    b ≤ (2 * C + 4) * rounds := by
  have hL : 0 < Nat.log 2 n := Nat.log_pos (by decide) hn
  have hexponents := bit_count_round_bound hn hw hPayload encode decode correct
  have hscaled : b * Nat.log 2 n ≤ ((2 * C + 4) * rounds) * Nat.log 2 n := by
    nlinarith only [hexponents]
  exact Nat.le_of_mul_le_mul_right hscaled hL

/-- The same bound for a deterministic receiver, with one fixed local view
for every unknown vector. No finiteness of local state or memory is needed. -/
theorem fixed_view_receiver_round_bound
    {n b C w rounds : ℕ} {Payload View State Output : Type*} [Fintype Payload]
    (hn : 2 ≤ n) (hw : w ≤ C * (Nat.log 2 n + 1))
    (hPayload : Fintype.card Payload ≤ 2 ^ (w + 1))
    (receiver : LocalProtocol.Receiver View State (Fin n) Payload Output rounds)
    (view : View)
    (incoming : (Fin (b * Nat.log 2 n) → Fin 2) → Transcript (Fin n) Payload rounds)
    (recover : Output → (Fin (b * Nat.log 2 n) → Fin 2))
    (correct : ∀ x, recover (receiver.run view (incoming x)) = x) :
    b ≤ (2 * C + 4) * rounds :=
  binary_vector_round_bound hn hw hPayload incoming (fun trace => recover (receiver.run view trace)) correct

end RectangularMM.CommunicationBits
