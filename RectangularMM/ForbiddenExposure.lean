module

public import RectangularMM.Exposure
public import RectangularMM.ForbiddenColoring

@[expose] public section

/-!
# Selector exposure outside initially known coordinates

The receiver's initial information may depend on the entries at designated
`forbidden` coordinates, but on no other entries. Varying only allowed exposed
coordinates therefore leaves the initial view constant. Exact matrix-output
recovery then makes the incoming transcript alone injective on this input
family, avoiding any charge for already fixed initial information.

The final theorem combines this argument with the forbidden-color averaging
bound and polynomial alphabet growth. It is a finite bound for a receiver's
recovery scheme. It does not establish global scheduling semantics, choose an
output owner from a balanced assignment, or perform the paper's heavy/light
decomposition. No finiteness assumption is needed on the initial-view type.
-/

open scoped BigOperators

namespace RectangularMM

/-- Initially known coordinates can be held fixed while every other exposed
entry varies independently. Locality makes the receiver's view constant on
this family, so the bound counts only incoming observations. -/
theorem selector_output_capacity_avoiding
    {L R S View Node Payload : Type*}
    [Fintype L] [Fintype R] [DecidableEq R]
    [Semiring S] [Fintype S] [Fintype Node] [Fintype Payload]
    {d rounds : ℕ} (neighbors : L → Finset R)
    (forbidden : L → Finset (Fin d)) (c : R → Fin d)
    (localView : Matrix L (Fin d) S → View)
    (encode : Matrix L (Fin d) S → Communication.Transcript Node Payload rounds)
    (decode : View → Communication.Transcript Node Payload rounds → Matrix L R S)
    (locality : ∀ A B : Matrix L (Fin d) S,
      (∀ i k, k ∈ forbidden i → A i k = B i k) → localView A = localView B)
    (correct : ∀ A i j, j ∈ neighbors i →
      decode (localView A) (encode A) i j = (A * selector (S := S) c) i j) :
    Fintype.card S ^ (∑ i : L, (((neighbors i).image c) \ forbidden i).card) ≤
      (1 + Fintype.card Node * Fintype.card Payload) ^ rounds := by
  classical
  let E := Σ i : L, ↥(((neighbors i).image c) \ forbidden i)
  let fill : (E → S) → Matrix L (Fin d) S := fun x i k =>
    if h : k ∈ ((neighbors i).image c) \ forbidden i then x ⟨i, ⟨k, h⟩⟩ else 0
  have hview (x : E → S) : localView (fill x) = localView 0 := by
    apply locality
    intro i k hk
    have hnot : k ∉ ((neighbors i).image c) \ forbidden i :=
      fun hmem => (Finset.mem_sdiff.mp hmem).2 hk
    simp only [fill, dif_neg hnot, Matrix.zero_apply]
  have hcorrect (x : E → S) (i : L) (j : R) (hj : j ∈ neighbors i) :
      decode (localView 0) (encode (fill x)) i j = fill x i (c j) := by
    simpa only [hview x, mul_selector] using correct (fill x) i j hj
  let record : (E → S) → Communication.Transcript Node Payload rounds :=
    fun x => encode (fill x)
  have hinj : Function.Injective record := by
    intro x y hxy
    funext e
    rcases e with ⟨i, k, hk⟩
    obtain ⟨j, hj, hcj⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hk).1
    have hv := congrArg (fun trace : Communication.Transcript Node Payload rounds =>
      decode (localView 0) trace i j) hxy
    change decode (localView 0) (encode (fill x)) i j =
      decode (localView 0) (encode (fill y)) i j at hv
    rw [hcorrect x i j hj, hcorrect y i j hj, hcj] at hv
    simpa only [fill, dif_pos hk] using hv
  have hcard := Fintype.card_le_of_injective record hinj
  simpa only [Fintype.card_fun, E, Fintype.card_sigma, Fintype.card_coe,
    Communication.observation_card, Fintype.card_fin] using hcard

/-- A single selector gives a polynomial-alphabet information bound for every
recovery scheme whose initial view depends only on the forbidden coordinates.
The additive term records the average loss from coordinates already known to
the receiver; no cardinality factor for the initial view is assumed or needed. -/
theorem distinct_neighbor_polynomial_information_bound_avoiding
    {L R S View Node Payload : Type*}
    [Fintype L] [Fintype R] [DecidableEq R]
    [Semiring S] [Fintype S] [Fintype Node] [Fintype Payload]
    (d m : ℕ) (hd : 0 < d) (hmd : m ≤ d)
    (neighbors : L → Finset R) (forbidden : L → Finset (Fin d))
    (hdegree : ∀ i, (neighbors i).card ≤ m)
    (n a b C : ℕ) (hn : 1 < n) (_ha : 0 < a) (_hb : 0 < b)
    (halphabet : n ^ a ≤ Fintype.card S ^ b)
    (hobservation : 1 + Fintype.card Node * Fintype.card Payload ≤ n ^ C) :
    ∃ c : R → Fin d,
      ∀ (rounds : ℕ)
        (localView : Matrix L (Fin d) S → View)
        (encode : Matrix L (Fin d) S → Communication.Transcript Node Payload rounds)
        (decode : View → Communication.Transcript Node Payload rounds → Matrix L R S),
        (∀ A B : Matrix L (Fin d) S,
          (∀ i k, k ∈ forbidden i → A i k = B i k) → localView A = localView B) →
        (∀ A i j, j ∈ neighbors i →
          decode (localView A) (encode A) i j = (A * selector (S := S) c) i j) →
        d * a * (∑ i : L, (neighbors i).card) ≤
          2 * d * b * C * rounds + 2 * a * m * (∑ i : L, (forbidden i).card) := by
  obtain ⟨c, hc⟩ :=
    distinct_neighbor_coloring_avoiding d m hd hmd neighbors forbidden hdegree
  refine ⟨c, ?_⟩
  intro rounds localView encode decode locality correct
  let score := ∑ i : L, (((neighbors i).image c) \ forbidden i).card
  have hcapacity := selector_output_capacity_avoiding
    neighbors forbidden c localView encode decode locality correct
  have htotal : Fintype.card S ^ score ≤ n ^ (C * rounds) := by
    calc
      Fintype.card S ^ score ≤
          (1 + Fintype.card Node * Fintype.card Payload) ^ rounds := hcapacity
      _ ≤ (n ^ C) ^ rounds := Nat.pow_le_pow_left hobservation rounds
      _ = n ^ (C * rounds) := (pow_mul n C rounds).symm
  have hpow : n ^ (a * score) ≤ n ^ (b * (C * rounds)) := by
    calc
      n ^ (a * score) = (n ^ a) ^ score := pow_mul n a score
      _ ≤ (Fintype.card S ^ b) ^ score := Nat.pow_le_pow_left halphabet score
      _ = (Fintype.card S ^ score) ^ b := by simp only [← pow_mul, Nat.mul_comm]
      _ ≤ (n ^ (C * rounds)) ^ b := Nat.pow_le_pow_left htotal b
      _ = n ^ (b * (C * rounds)) := by simp only [← pow_mul, Nat.mul_comm]
  have hscore : a * score ≤ b * (C * rounds) :=
    (Nat.pow_le_pow_iff_right hn).mp hpow
  calc
    d * a * (∑ i : L, (neighbors i).card) =
        a * (d * (∑ i : L, (neighbors i).card)) := by ac_rfl
    _ ≤ a * (2 * d * score + 2 * m * (∑ i : L, (forbidden i).card)) :=
      Nat.mul_le_mul_left a hc
    _ = 2 * d * (a * score) + 2 * a * m * (∑ i : L, (forbidden i).card) := by
      simp only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
    _ ≤ 2 * d * (b * (C * rounds)) + 2 * a * m * (∑ i : L, (forbidden i).card) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left (2 * d) hscore) _
    _ = 2 * d * b * C * rounds + 2 * a * m * (∑ i : L, (forbidden i).card) := by
      simp only [Nat.mul_assoc]

end RectangularMM
