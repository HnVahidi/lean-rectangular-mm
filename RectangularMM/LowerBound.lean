module

public import RectangularMM.ForbiddenExposure
public import RectangularMM.HeavySelection
public import RectangularMM.HeavyExposure
public import RectangularMM.OutputDichotomy

@[expose] public section

/-!
# Finite one-receiver lower bound for rectangular multiplication

This is the repaired heavy/light argument with explicit alphabet, initial
knowledge, observation, and correctness hypotheses. It applies to an arbitrary
deterministic incoming encoding and decoder, a permissive abstraction of a
bandwidth-limited receiver. No packing restriction is imposed.

The scale parameter s is integral: the receiver owns at least s^2 output
positions. Choosing s=floor(sqrt(n)) gives the paper's scale once ownership
and asymptotic constants are discharged. This file does not assert the
paper's upper bounds or conditional reductions.
-/

open scoped BigOperators

namespace RectangularMM

/-- Extend a suitably permuted injection of selected rows to a selector on all
rows. Values outside the selected set are immaterial. -/
theorem exists_heavy_row_selector
    {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (d : ℕ) (hd : 0 < d) (selected : Finset L) (hsize : selected.card ≤ d)
    (neighbors : L → Finset R) (forbidden : Finset (Fin d × R)) :
    ∃ c : L → Fin d, Set.InjOn c (selected : Set L) ∧
      d * (∑ i ∈ selected, (neighbors i).card) ≤
        d * (∑ i ∈ selected,
          ((neighbors i).filter (fun j => (c i, j) ∉ forbidden)).card) +
          selected.card * forbidden.card := by
  classical
  have hle : Fintype.card selected ≤ d := by simpa using hsize
  let embed : selected → Fin d := fun i =>
    Fin.castLE hle (Fintype.equivFin selected i)
  have hembed : Function.Injective embed := by
    intro i j hij
    apply (Fintype.equivFin selected).injective
    apply Fin.ext
    exact congrArg (fun k : Fin d => k.val) hij
  obtain ⟨p, hp⟩ := heavy_selection_avoiding_embedding d embed
    (fun i : selected => neighbors i) forbidden
  let c : L → Fin d := fun i =>
    if hi : i ∈ selected then p (embed ⟨i, hi⟩) else ⟨0, hd⟩
  have hc (i : selected) : c i = p (embed i) := by simp only [c, dif_pos i.property]
  refine ⟨c, ?_, ?_⟩
  · intro i hi j hj hij
    change i ∈ selected at hi
    change j ∈ selected at hj
    have he : embed ⟨i, hi⟩ = embed ⟨j, hj⟩ := by
      apply p.injective
      simpa only [c, dif_pos hi, dif_pos hj] using hij
    exact congrArg Subtype.val (hembed he)
  · have hs : (∑ i : selected,
        ((neighbors i).filter (fun j => (p (embed i), j) ∉ forbidden)).card) =
        ∑ i ∈ selected, ((neighbors i).filter (fun j => (c i, j) ∉ forbidden)).card := by
      calc
        _ = ∑ i : selected, ((neighbors i).filter (fun j => (c i, j) ∉ forbidden)).card := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hc i]
        _ = _ := Finset.sum_coe_sort selected
          (fun i => ((neighbors i).filter (fun j => (c i, j) ∉ forbidden)).card)
    have ht : (∑ i : selected, (neighbors i).card) =
        ∑ i ∈ selected, (neighbors i).card :=
          Finset.sum_coe_sort selected (fun i => (neighbors i).card)
    simpa only [hs, ht, Fintype.card_coe] using hp

/-- Finite rectangular-multiplication lower bound for a receiver that owns at
least `s²` output positions and initially knows at most `κ*d` entries of each
input. Locality allows an arbitrary function of those entries; all sender and
silence information is included in the incoming observation alphabet.

The input alphabet has at least polynomial cardinality in `n`. This is the author-approved
repair of the paper's lower-bound claim, not a claim about Boolean entries. -/
theorem rectangular_receiver_round_bound
    {L R S View Node Payload : Type*}
    [Fintype L] [Fintype R] [DecidableEq R]
    [Semiring S] [Fintype S] [Fintype Node] [Fintype Payload]
    (d s κ rounds : ℕ) (hd : 0 < d) (hs : 0 < s) (hscale : 8 * κ ≤ s)
    (neighbors : L → Finset R) (houtputs : s * s ≤ ∑ i, (neighbors i).card)
    (knownA : L → Finset (Fin d)) (knownB : Finset (Fin d × R))
    (hknownA : (∑ i, (knownA i).card) ≤ κ * d)
    (hknownB : knownB.card ≤ κ * d)
    (n a b C : ℕ) (hn : 1 < n) (ha : 0 < a) (hb : 0 < b)
    (halphabet : n ^ a ≤ Fintype.card S ^ b)
    (hobservation : 1 + Fintype.card Node * Fintype.card Payload ≤ n ^ C)
    (view : Matrix L (Fin d) S → Matrix (Fin d) R S → View)
    (encode : Matrix L (Fin d) S → Matrix (Fin d) R S →
      Communication.Transcript Node Payload rounds)
    (decode : View → Communication.Transcript Node Payload rounds → Matrix L R S)
    (locality : ∀ A A' : Matrix L (Fin d) S, ∀ B B' : Matrix (Fin d) R S,
      (∀ i k, k ∈ knownA i → A i k = A' i k) →
      (∀ k j, (k, j) ∈ knownB → B k j = B' k j) → view A B = view A' B')
    (correct : ∀ A B i j, j ∈ neighbors i →
      decode (view A B) (encode A B) i j = (A * B) i j) :
    a * s * min d s ≤ 8 * b * C * rounds := by
  classical
  obtain hlight | hheavy := output_dichotomy d s hd hs neighbors houtputs
  · obtain ⟨marked, hsub, hdegree, hmass⟩ := hlight
    obtain ⟨c, hc⟩ := distinct_neighbor_polynomial_information_bound_avoiding
      (S := S) (View := View) (Node := Node) (Payload := Payload)
      d (min d s) hd (Nat.min_le_left _ _) marked knownA hdegree
      n a b C hn ha hb halphabet hobservation
    have hcapacity := hc rounds (fun A => view A (selector (S := S) c))
      (fun A => encode A (selector (S := S) c)) decode
      (fun A A' he => locality A A' _ _ he (fun _ _ _ => rfl))
      (fun A i j hj => correct A _ i j (hsub i hj))
    have hraw : d * (a * min d s * s) ≤
        d * (4 * b * C * rounds + 4 * a * min d s * κ) := by
      have hm := Nat.mul_le_mul_left (d * a) hmass
      have hk := Nat.mul_le_mul_left (2 * a * min d s) hknownA
      nlinarith only [hcapacity, hm, hk]
    have hcancel : a * min d s * s ≤
        4 * b * C * rounds + 4 * a * min d s * κ :=
      Nat.le_of_mul_le_mul_left hraw hd
    have hscale' := Nat.mul_le_mul_left (a * min d s) hscale
    nlinarith only [hcancel, hscale']
  · obtain ⟨rows, hsize, hdegree, hmass⟩ := hheavy
    obtain ⟨c, hinj, hc⟩ := exists_heavy_row_selector d hd rows hsize neighbors knownB
    let allowed := ∑ i ∈ rows,
      ((neighbors i).filter (fun j => (c i, j) ∉ knownB)).card
    let total := ∑ i ∈ rows, (neighbors i).card
    have hraw : d * total ≤ d * (allowed + κ * rows.card) := by
      have hk := Nat.mul_le_mul_left rows.card hknownB
      change d * total ≤ d * allowed + rows.card * knownB.card at hc
      nlinarith only [hc, hk]
    have hcancel : total ≤ allowed + κ * rows.card :=
      Nat.le_of_mul_le_mul_left hraw hd
    have hrows : rows.card * s ≤ total := by
      calc
        rows.card * s = ∑ _i ∈ rows, s := by simp
        _ ≤ total := Finset.sum_le_sum (fun i hi => hdegree i hi)
    have hscale' := Nat.mul_le_mul_left rows.card hscale
    have htotal : total ≤ 2 * allowed := by
      nlinarith only [hcancel, hrows, hscale']
    have hcapacity := row_selector_polynomial_information_bound_avoiding
      rows neighbors knownB c hinj n a b C hn ha hb halphabet hobservation
      (fun B => view (rowSelector (S := S) c) B)
      (fun B => encode (rowSelector (S := S) c) B) decode
      (fun B B' he => locality _ _ B B' (fun _ _ _ => rfl) he)
      (fun B i j _hi hj => correct _ B i j hj)
    change a * allowed ≤ b * C * rounds at hcapacity
    change min d s * s ≤ 2 * total at hmass
    have hm := Nat.mul_le_mul_left a hmass
    have ht := Nat.mul_le_mul_left a htotal
    nlinarith only [hm, ht, hcapacity]

end RectangularMM
