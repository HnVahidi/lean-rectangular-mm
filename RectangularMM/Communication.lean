module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Finite transcript capacity, including silence

These are finite information-counting results. `none` records silence and
`some (sender, payload)` records a received message with its sender identity.
No theorem in this file asserts a simulation of a distributed algorithm.
Applying the bounds to a protocol requires separately proving that its output,
with the receiver's initial view fixed, is determined by this transcript.

The explicit two-round code below records a defect in the paper's exact
communication claim: observable silence permits eight inputs to be transmitted
in two rounds with one-bit payloads. It does not refute an asymptotic bound that
correctly counts the full observation alphabet.
-/

namespace RectangularMM.Communication

/-- One incoming observation; absence of a message is an observation too. -/
abbrev Observation (Node Payload : Type*) := Option (Node × Payload)

/-- A fixed-length incoming transcript. -/
abbrev Transcript (Node Payload : Type*) (rounds : ℕ) :=
  Fin rounds → Observation Node Payload

/-- The sender label and silence are both included in the alphabet size. -/
theorem observation_card (Node Payload : Type*) [Fintype Node] [Fintype Payload] :
    Fintype.card (Observation Node Payload) =
      1 + Fintype.card Node * Fintype.card Payload := by
  simp [Observation, Nat.add_comm]

/-- There is one independent alphabet position for each round. -/
theorem transcript_card (Node Payload : Type*) [Fintype Node] [Fintype Payload]
    (rounds : ℕ) :
    Fintype.card (Transcript Node Payload rounds) =
      (1 + Fintype.card Node * Fintype.card Payload) ^ rounds := by
  simp only [Transcript, Fintype.card_pi_const, observation_card]

/-- Distinct recoverable inputs require distinct transcripts. -/
theorem recoverable_input_card_le
    {X Node Payload : Type*} [Fintype X] [Fintype Node] [Fintype Payload]
    {rounds : ℕ}
    (encode : X → Transcript Node Payload rounds)
    (decode : Transcript Node Payload rounds → X)
    (correct : ∀ x, decode (encode x) = x) :
    Fintype.card X ≤
      (1 + Fintype.card Node * Fintype.card Payload) ^ rounds := by
  have hinjective : Function.Injective encode := by
    intro x y h
    calc
      x = decode (encode x) := (correct x).symm
      _ = decode (encode y) := congrArg decode h
      _ = y := correct y
  simpa only [transcript_card] using
    Fintype.card_le_of_injective encode hinjective

/-- `k` unknown independent entries over a `q`-element alphabet require this
many distinct transcripts. Any side information must be fixed before applying
this statement, rather than being counted as unknown coordinates. -/
theorem recoverable_vector_capacity
    {Node Payload : Type*} [Fintype Node] [Fintype Payload]
    (q k rounds : ℕ)
    (encode : (Fin k → Fin q) → Transcript Node Payload rounds)
    (decode : Transcript Node Payload rounds → (Fin k → Fin q))
    (correct : ∀ x, decode (encode x) = x) :
    q ^ k ≤ (1 + Fintype.card Node * Fintype.card Payload) ^ rounds := by
  simpa only [Fintype.card_pi_const, Fintype.card_fin] using
    recoverable_input_card_le encode decode correct

/-- The payload alphabet for a fixed `w`-bit message has size `2^w`.
`Node` is the type of possible sender identities, not necessarily all nodes. -/
theorem recoverable_vector_bit_capacity
    {Node : Type*} [Fintype Node]
    (q k rounds w : ℕ)
    (encode : (Fin k → Fin q) → Transcript Node (Fin w → Bool) rounds)
    (decode : Transcript Node (Fin w → Bool) rounds → (Fin k → Fin q))
    (correct : ∀ x, decode (encode x) = x) :
    q ^ k ≤ (1 + Fintype.card Node * 2 ^ w) ^ rounds := by
  simpa only [Fintype.card_pi_const, Fintype.card_bool] using
    recoverable_vector_capacity q k rounds encode decode correct

/-- Exact finite form of a polynomial-alphabet round bound.

The hypothesis `n^a ≤ q^b`, with positive `a,b`, expresses a lower entropy
bound without real logarithms: the input alphabet grows at least as a fixed
positive power of `n`. The other hypothesis bounds the *whole* observation
alphabet, including silence and sender identity. The conclusion is still
about recoverable vectors, not a matrix-multiplication lower bound.
-/
theorem polynomial_alphabet_round_bound
    {Node Payload : Type*} [Fintype Node] [Fintype Payload]
    (n q a b C k rounds : ℕ)
    (hn : 1 < n) (_ha : 0 < a) (_hb : 0 < b)
    (halphabet : n ^ a ≤ q ^ b)
    (hobservation : 1 + Fintype.card Node * Fintype.card Payload ≤ n ^ C)
    (encode : (Fin k → Fin q) → Transcript Node Payload rounds)
    (decode : Transcript Node Payload rounds → (Fin k → Fin q))
    (correct : ∀ x, decode (encode x) = x) :
    a * k ≤ C * rounds * b := by
  have hcapacity := recoverable_vector_capacity q k rounds encode decode correct
  have hpow : n ^ (a * k) ≤ n ^ (C * rounds * b) := by
    calc
      n ^ (a * k) = (n ^ a) ^ k := pow_mul n a k
      _ ≤ (q ^ b) ^ k := Nat.pow_le_pow_left halphabet k
      _ = (q ^ k) ^ b := by simp only [← pow_mul, Nat.mul_comm]
      _ ≤ ((1 + Fintype.card Node * Fintype.card Payload) ^ rounds) ^ b :=
        Nat.pow_le_pow_left hcapacity b
      _ ≤ ((n ^ C) ^ rounds) ^ b :=
        Nat.pow_le_pow_left (Nat.pow_le_pow_left hobservation rounds) b
      _ = n ^ (C * rounds * b) := by simp only [← pow_mul, Nat.mul_assoc]
  exact (Nat.pow_le_pow_iff_right hn).mp hpow

/-- The three symbols available with one-bit payloads and observable silence. -/
def silenceDigit : Option Bool → ℕ
  | none => 0
  | some false => 1
  | some true => 2

/-- Encode a three-bit input (represented by `Fin 8`) in two ternary symbols.
The first symbol is its quotient by three, the second its remainder. -/
def twoRoundSilenceEncode (x : Fin 8) (round : Fin 2) : Option Bool :=
  let digit := if round.val = 0 then x.val / 3 else x.val % 3
  if digit = 0 then none else if digit = 1 then some false else some true

/-- A total decoder; the unused codeword `(some true, some true)` decodes to 0. -/
def twoRoundSilenceDecode (trace : Fin 2 → Option Bool) : Fin 8 :=
  ⟨(3 * silenceDigit (trace 0) + silenceDigit (trace 1)) % 8,
    Nat.mod_lt _ (by decide)⟩

/-- Every one of the eight possible inputs is recovered after two rounds. -/
theorem twoRoundSilence_correct (x : Fin 8) :
    twoRoundSilenceDecode (twoRoundSilenceEncode x) = x := by
  fin_cases x <;> rfl

/-- The construction has distinct transcripts for all eight possible inputs. -/
theorem twoRoundSilence_injective : Function.Injective twoRoundSilenceEncode := by
  intro x y h
  calc
    x = twoRoundSilenceDecode (twoRoundSilenceEncode x) :=
      (twoRoundSilence_correct x).symm
    _ = twoRoundSilenceDecode (twoRoundSilenceEncode y) :=
      congrArg twoRoundSilenceDecode h
    _ = y := twoRoundSilence_correct y

/-- The silence alphabet has nine two-round transcripts, rather than four. -/
theorem twoRoundSilence_transcript_card :
    Fintype.card (Fin 2 → Option Bool) = 9 := by
  norm_num [Fintype.card_pi_const]

/-- Counting only the two payload bits would provide too few transcripts. -/
theorem twoRoundSilence_exceeds_payload_only_capacity :
    2 ^ 2 < Fintype.card (Fin 8) := by
  norm_num

/-- A precise finite counterexample to the exact claim that three bits require
three rounds when the payload cap is one bit but silence is observable. -/
theorem silence_counterexample :
    (∃ encode : Fin 8 → (Fin 2 → Option Bool),
      ∃ decode : (Fin 2 → Option Bool) → Fin 8,
        ∀ x, decode (encode x) = x) ∧
      (2 < 3) ∧ Fintype.card (Fin 8) = 2 ^ 3 := by
  refine ⟨⟨twoRoundSilenceEncode, twoRoundSilenceDecode, twoRoundSilence_correct⟩,
    ?_, ?_⟩ <;> norm_num

end RectangularMM.Communication
