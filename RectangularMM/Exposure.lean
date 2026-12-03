module

public import RectangularMM.Algebra
public import RectangularMM.Coloring
public import RectangularMM.Communication

@[expose] public section

/-!
# Matrix-output exposure and finite information capacity

This joins the coloring gadget to a genuine matrix-output recovery statement.
The receiver's initial view is an arbitrary finite type `View`; its cardinality
is counted explicitly. The decoder must work for every input matrix, but only
at the declared output positions. Silence and sender identities are included.

This is an information bound on encodings, not yet a theorem that every legal
distributed execution induces such an encoding with the required view size.
-/

open scoped BigOperators

namespace RectangularMM

/-- For a fixed selector, the output positions expose one independent input
entry for each distinct neighbor color in each row. Any correct encoder and
decoder must accommodate all assignments to those entries, counting both the
receiver's initial view and its incoming transcript. -/
theorem selector_output_capacity
    {L R S View Node Payload : Type*}
    [Fintype L] [Fintype R] [DecidableEq R]
    [Semiring S] [Fintype S] [Fintype View] [Fintype Node] [Fintype Payload]
    {d rounds : ℕ} (neighbors : L → Finset R) (c : R → Fin d)
    (localView : Matrix L (Fin d) S → View)
    (encode : Matrix L (Fin d) S → Communication.Transcript Node Payload rounds)
    (decode : View → Communication.Transcript Node Payload rounds → Matrix L R S)
    (correct : ∀ A i j, j ∈ neighbors i →
      decode (localView A) (encode A) i j = (A * selector (S := S) c) i j) :
    Fintype.card S ^ (∑ i : L, ((neighbors i).image c).card) ≤
      Fintype.card View *
        (1 + Fintype.card Node * Fintype.card Payload) ^ rounds := by
  classical
  let E := Σ i : L, ↥((neighbors i).image c)
  let fill : (E → S) → Matrix L (Fin d) S := fun x i k =>
    if h : k ∈ (neighbors i).image c then x ⟨i, ⟨k, h⟩⟩ else 0
  let record : (E → S) → View × Communication.Transcript Node Payload rounds :=
    fun x => (localView (fill x), encode (fill x))
  have hinj : Function.Injective record := by
    intro x y hxy
    funext e
    rcases e with ⟨i, k, hk⟩
    obtain ⟨j, hj, hcj⟩ := Finset.mem_image.mp hk
    have hv := congrArg (fun z : View × Communication.Transcript Node Payload rounds =>
      decode z.1 z.2 i j) hxy
    change decode (localView (fill x)) (encode (fill x)) i j =
      decode (localView (fill y)) (encode (fill y)) i j at hv
    rw [correct (fill x) i j hj, correct (fill y) i j hj,
      mul_selector, mul_selector, hcj] at hv
    simpa only [fill, dif_pos hk] using hv
  have hcard := Fintype.card_le_of_injective record hinj
  simpa only [Fintype.card_fun, E, Fintype.card_sigma, Fintype.card_coe,
    Fintype.card_prod, Communication.observation_card, Fintype.card_fin] using hcard

/-- A single coloring exposes at least half the marked entries and gives the
finite capacity bound for every exact output-recovery scheme. This is the
formalized combinatorial/information core of the light-row argument, with
arbitrary finite alphabets and explicit initial information. -/
theorem distinct_neighbor_information_bound
    {L R S View Node Payload : Type*}
    [Fintype L] [Fintype R] [DecidableEq R]
    [Semiring S] [Fintype S] [Fintype View] [Fintype Node] [Fintype Payload]
    {d : ℕ} (hd : 0 < d) (neighbors : L → Finset R)
    (hdegree : ∀ i, (neighbors i).card ≤ d) :
    ∃ c : R → Fin d,
      (∑ i : L, (neighbors i).card) ≤
        2 * (∑ i : L, ((neighbors i).image c).card) ∧
      ∀ (rounds : ℕ)
        (localView : Matrix L (Fin d) S → View)
        (encode : Matrix L (Fin d) S → Communication.Transcript Node Payload rounds)
        (decode : View → Communication.Transcript Node Payload rounds → Matrix L R S),
        (∀ A i j, j ∈ neighbors i →
          decode (localView A) (encode A) i j = (A * selector (S := S) c) i j) →
        Fintype.card S ^ (∑ i : L, ((neighbors i).image c).card) ≤
          Fintype.card View *
            (1 + Fintype.card Node * Fintype.card Payload) ^ rounds := by
  obtain ⟨c, hc⟩ := distinct_neighbor_coloring d hd neighbors hdegree
  exact ⟨c, hc, fun rounds localView encode decode correct =>
    selector_output_capacity neighbors c localView encode decode correct⟩

end RectangularMM
