module

public import RectangularMM.Exposure

@[expose] public section

/-!
# Injective row-selector exposure outside initially known coordinates

An injective assignment of selected output rows to middle coordinates exposes
distinct entries of the right input matrix. We vary only exposed coordinates
outside the receiver's initially known set. Locality makes the initial view
constant, so the incoming transcript must distinguish these assignments.

The resulting finite polynomial-alphabet bound does not assume a full network
model, a legal message-delivery schedule, or an ownership decomposition.
-/

open scoped BigOperators

namespace RectangularMM

/-- A one-hot row selector: output row i copies right-input row c(i). -/
def rowSelector {L S : Type*} [Semiring S] {d : ℕ} (c : L → Fin d) :
    Matrix L (Fin d) S :=
  fun i k => if c i = k then 1 else 0

/-- Exact matrix correctness of the row-selector gadget. -/
theorem rowSelector_mul {L R S : Type*} [Semiring S] {d : ℕ}
    (c : L → Fin d) (B : Matrix (Fin d) R S) (i : L) (j : R) :
    (rowSelector (S := S) c * B) i j = B (c i) j := by
  simp [Matrix.mul_apply, rowSelector, ite_mul]

/-- The selected allowed output entries independently expose this many input
entries. Initial information depending only on forbidden coordinates is fixed
on the varying family, so it contributes no capacity factor. -/
theorem row_selector_output_capacity_avoiding
    {L R S View Node Payload : Type*}
    [Fintype L] [Fintype R] [DecidableEq R]
    [Semiring S] [Fintype S] [Fintype Node] [Fintype Payload]
    {d rounds : ℕ} (selected : Finset L) (neighbors : L → Finset R)
    (forbidden : Finset (Fin d × R)) (c : L → Fin d)
    (hinjective : Set.InjOn c (selected : Set L))
    (localView : Matrix (Fin d) R S → View)
    (encode : Matrix (Fin d) R S → Communication.Transcript Node Payload rounds)
    (decode : View → Communication.Transcript Node Payload rounds → Matrix L R S)
    (locality : ∀ B B' : Matrix (Fin d) R S,
      (∀ k j, (k, j) ∈ forbidden → B k j = B' k j) → localView B = localView B')
    (correct : ∀ B i j, i ∈ selected → j ∈ neighbors i →
      decode (localView B) (encode B) i j = (rowSelector (S := S) c * B) i j) :
    Fintype.card S ^ (∑ i ∈ selected,
      ((neighbors i).filter (fun j => (c i, j) ∉ forbidden)).card) ≤
      (1 + Fintype.card Node * Fintype.card Payload) ^ rounds := by
  classical
  let E := Σ i : ↥selected,
    ↥((neighbors i.val).filter (fun j => (c i.val, j) ∉ forbidden))
  let coordinate : E → Fin d × R := fun e => (c e.1.val, e.2.val)
  have hcoordinate : Function.Injective coordinate := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    have hi : i = i' := Subtype.ext
      (hinjective i.property i'.property (congrArg Prod.fst h))
    subst i'
    have hj : j = j' := Subtype.ext (congrArg Prod.snd h)
    subst j'
    rfl
  have hallowed (e : E) : coordinate e ∉ forbidden :=
    (Finset.mem_filter.mp e.2.property).2
  let fill : (E → S) → Matrix (Fin d) R S := fun x k j =>
    Function.extend coordinate x (fun _ => 0) (k, j)
  have hfill (x : E → S) (e : E) : fill x (c e.1.val) e.2.val = x e :=
    hcoordinate.extend_apply x (fun _ => 0) e
  have hview (x : E → S) : localView (fill x) = localView 0 := by
    apply locality
    intro k j hk
    have hnot : ¬∃ e, coordinate e = (k, j) := by
      rintro ⟨e, he⟩
      apply hallowed e
      rwa [he]
    change Function.extend coordinate x (fun _ => 0) (k, j) = 0
    exact Function.extend_apply' x (fun _ => 0) (k, j) hnot
  have hcorrect (x : E → S) (e : E) :
      decode (localView 0) (encode (fill x)) e.1.val e.2.val = x e := by
    have h := correct (fill x) e.1.val e.2.val e.1.property
      (Finset.mem_filter.mp e.2.property).1
    rw [hview x, rowSelector_mul, hfill x e] at h
    exact h
  let record : (E → S) → Communication.Transcript Node Payload rounds :=
    fun x => encode (fill x)
  have hinj : Function.Injective record := by
    intro x y hxy
    funext e
    have h := congrArg (fun trace : Communication.Transcript Node Payload rounds =>
      decode (localView 0) trace e.1.val e.2.val) hxy
    change decode (localView 0) (encode (fill x)) e.1.val e.2.val =
      decode (localView 0) (encode (fill y)) e.1.val e.2.val at h
    simpa only [hcorrect x e, hcorrect y e] using h
  have hcard := Fintype.card_le_of_injective record hinj
  have hsum : (∑ i : ↥selected,
      ((neighbors i.val).filter (fun j => (c i.val, j) ∉ forbidden)).card) =
      ∑ i ∈ selected, ((neighbors i).filter (fun j => (c i, j) ∉ forbidden)).card :=
    Finset.sum_coe_sort selected
      (fun i => ((neighbors i).filter (fun j => (c i, j) ∉ forbidden)).card)
  simpa only [Fintype.card_fun, E, Fintype.card_sigma, Fintype.card_coe,
    hsum, Communication.observation_card, Fintype.card_fin] using hcard

/-- Polynomial input-alphabet growth converts allowed row-selector exposure
into an exact round bound. The initial-view type may be infinite because
locality fixes that view on the independent input family. -/
theorem row_selector_polynomial_information_bound_avoiding
    {L R S View Node Payload : Type*}
    [Fintype L] [Fintype R] [DecidableEq R]
    [Semiring S] [Fintype S] [Fintype Node] [Fintype Payload]
    {d rounds : ℕ} (selected : Finset L) (neighbors : L → Finset R)
    (forbidden : Finset (Fin d × R)) (c : L → Fin d)
    (hinjective : Set.InjOn c (selected : Set L))
    (n a b C : ℕ) (hn : 1 < n) (_ha : 0 < a) (_hb : 0 < b)
    (halphabet : n ^ a ≤ Fintype.card S ^ b)
    (hobservation : 1 + Fintype.card Node * Fintype.card Payload ≤ n ^ C)
    (localView : Matrix (Fin d) R S → View)
    (encode : Matrix (Fin d) R S → Communication.Transcript Node Payload rounds)
    (decode : View → Communication.Transcript Node Payload rounds → Matrix L R S)
    (locality : ∀ B B' : Matrix (Fin d) R S,
      (∀ k j, (k, j) ∈ forbidden → B k j = B' k j) → localView B = localView B')
    (correct : ∀ B i j, i ∈ selected → j ∈ neighbors i →
      decode (localView B) (encode B) i j = (rowSelector (S := S) c * B) i j) :
    a * (∑ i ∈ selected,
      ((neighbors i).filter (fun j => (c i, j) ∉ forbidden)).card) ≤ b * C * rounds := by
  let score := ∑ i ∈ selected,
    ((neighbors i).filter (fun j => (c i, j) ∉ forbidden)).card
  have hcapacity := row_selector_output_capacity_avoiding
    selected neighbors forbidden c hinjective localView encode decode locality correct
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
  simpa only [score, Nat.mul_assoc] using (Nat.pow_le_pow_iff_right hn).mp hpow

end RectangularMM
