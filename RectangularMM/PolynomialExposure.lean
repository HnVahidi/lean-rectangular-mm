module

public import RectangularMM.Exposure

@[expose] public section

/-!
# Matrix-output information bounds for polynomial-size alphabets

This finite theorem combines an actual selector-matrix recovery problem with
an explicit lower bound on input-alphabet size, an upper bound on the complete
observation alphabet, and an upper bound on initial information. It does not
assert a global distributed execution model, a balance-to-view-size reduction,
or an asymptotic matrix-multiplication lower bound.
-/

open scoped BigOperators

namespace RectangularMM

/-- Some selector exposes sufficiently many independent entries that every
exact marked-output recovery scheme obeys the stated information bound.

`n^a ≤ |S|^b` expresses polynomial input-alphabet growth without logarithms.
The finite initial view contributes `v` to the bound; sender identities and
silence are included in the observation alphabet. The coloring is chosen
before the number of rounds and the recovery scheme.
-/
theorem distinct_neighbor_polynomial_information_bound
    {L R S View Node Payload : Type*}
    [Fintype L] [Fintype R] [DecidableEq R]
    [Semiring S] [Fintype S] [Fintype View] [Fintype Node] [Fintype Payload]
    {d : ℕ} (hd : 0 < d) (neighbors : L → Finset R)
    (hdegree : ∀ i, (neighbors i).card ≤ d)
    (n a b v C : ℕ) (hn : 1 < n) (_ha : 0 < a) (_hb : 0 < b)
    (halphabet : n ^ a ≤ Fintype.card S ^ b)
    (hview : Fintype.card View ≤ n ^ v)
    (hobservation : 1 + Fintype.card Node * Fintype.card Payload ≤ n ^ C) :
    ∃ c : R → Fin d,
      ∀ (rounds : ℕ)
        (localView : Matrix L (Fin d) S → View)
        (encode : Matrix L (Fin d) S → Communication.Transcript Node Payload rounds)
        (decode : View → Communication.Transcript Node Payload rounds → Matrix L R S),
        (∀ A i j, j ∈ neighbors i →
          decode (localView A) (encode A) i j = (A * selector (S := S) c) i j) →
        a * (∑ i : L, (neighbors i).card) ≤ 2 * b * (v + C * rounds) := by
  obtain ⟨c, hc, hcapacity⟩ := distinct_neighbor_information_bound
    (S := S) (View := View) (Node := Node) (Payload := Payload) hd neighbors hdegree
  refine ⟨c, ?_⟩
  intro rounds localView encode decode correct
  let score := ∑ i : L, ((neighbors i).image c).card
  have htotal : Fintype.card S ^ score ≤ n ^ (v + C * rounds) := by
    calc
      Fintype.card S ^ score ≤ Fintype.card View *
          (1 + Fintype.card Node * Fintype.card Payload) ^ rounds :=
        hcapacity rounds localView encode decode correct
      _ ≤ n ^ v * (n ^ C) ^ rounds :=
        Nat.mul_le_mul hview (Nat.pow_le_pow_left hobservation rounds)
      _ = n ^ (v + C * rounds) := by rw [← pow_mul, ← pow_add]
  have hpow : n ^ (a * score) ≤ n ^ (b * (v + C * rounds)) := by
    calc
      n ^ (a * score) = (n ^ a) ^ score := pow_mul n a score
      _ ≤ (Fintype.card S ^ b) ^ score := Nat.pow_le_pow_left halphabet score
      _ = (Fintype.card S ^ score) ^ b := by simp only [← pow_mul, Nat.mul_comm]
      _ ≤ (n ^ (v + C * rounds)) ^ b := Nat.pow_le_pow_left htotal b
      _ = n ^ (b * (v + C * rounds)) := by simp only [← pow_mul, Nat.mul_comm]
  have hscore : a * score ≤ b * (v + C * rounds) :=
    (Nat.pow_le_pow_iff_right hn).mp hpow
  calc
    a * (∑ i : L, (neighbors i).card) ≤ a * (2 * score) :=
      Nat.mul_le_mul_left a hc
    _ = 2 * (a * score) := Nat.mul_left_comm a 2 score
    _ ≤ 2 * (b * (v + C * rounds)) := Nat.mul_le_mul_left 2 hscore
    _ = 2 * b * (v + C * rounds) := (Nat.mul_assoc 2 b _).symm

end RectangularMM
