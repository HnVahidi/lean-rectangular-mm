module

public import RectangularMM.LowerBound

@[expose] public section

/-!
# Direct finite lower bound for DND multiplication

This is the manuscript's direct heavy-known-column argument. The middle
dimension is the number `n` used in the alphabet and observation bounds, while
the two outer dimensions are `d`. A receiver's initial view may be any function
of its declared known coordinates. Its incoming encoding is deliberately
arbitrary: proving a lower bound for this larger class also covers legal
deterministic receivers once their local semantics supplies these functions.

No global schedule, asymptotic assertion, Boolean word bound, or reduction to
square multiplication is assumed or proved here.
-/

open scoped BigOperators

namespace RectangularMM
namespace DNDLowerBound

/-- Initially known middle coordinates in one right-input column. -/
def knownColumn {n d : ℕ} (known : Finset (Fin n × Fin d)) (j : Fin d) :
    Finset (Fin n) :=
  Finset.univ.filter (fun k => (k, j) ∈ known)

/-- Output rows incident to a given output column. -/
def columnNeighbors {d : ℕ} (neighbors : Fin d → Finset (Fin d)) (j : Fin d) :
    Finset (Fin d) :=
  Finset.univ.filter (fun i => j ∈ neighbors i)

theorem knownColumn_sum {n d : ℕ} (known : Finset (Fin n × Fin d)) :
    (∑ j, (knownColumn known j).card) = known.card := by
  classical
  calc
    _ = ∑ j : Fin d, ∑ k : Fin n,
        if (k, j) ∈ known then (1 : ℕ) else 0 := by simp [knownColumn]
    _ = ∑ k : Fin n, ∑ j : Fin d,
        if (k, j) ∈ known then (1 : ℕ) else 0 := Finset.sum_comm
    _ = ∑ p : Fin n × Fin d, if p ∈ known then (1 : ℕ) else 0 :=
      (Fintype.sum_prod_type
        (fun p : Fin n × Fin d => if p ∈ known then (1 : ℕ) else 0)).symm
    _ = known.card := by simp

theorem columnNeighbors_sum {d : ℕ} (neighbors : Fin d → Finset (Fin d))
    (columns : Finset (Fin d)) :
    (∑ j ∈ columns, (columnNeighbors neighbors j).card) =
      ∑ i, ((neighbors i).filter (fun j => j ∈ columns)).card := by
  classical
  have hrow (i : Fin d) :
      (∑ j ∈ columns, if j ∈ neighbors i then (1 : ℕ) else 0) =
        ((neighbors i).filter (fun j => j ∈ columns)).card := by
    calc
      _ = (columns ∩ neighbors i).card := by simp
      _ = _ := by
        congr 1
        ext j
        simp only [Finset.mem_inter, Finset.mem_filter, and_comm]
  calc
    _ = ∑ j ∈ columns, ∑ i : Fin d,
        if j ∈ neighbors i then (1 : ℕ) else 0 := by simp [columnNeighbors]
    _ = ∑ i : Fin d, ∑ j ∈ columns,
        if j ∈ neighbors i then (1 : ℕ) else 0 := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun i _ => hrow i)

/-- Half-known columns give a half-loss bound for one uniformly permuted row.
All denominators are cleared; independence between columns is unnecessary. -/
theorem badCount_sum_twice_le {n d : ℕ}
    (neighbors : Finset (Fin d)) (known : Finset (Fin n × Fin d)) (x : Fin n)
    (hknown : ∀ j ∈ neighbors, 2 * (knownColumn known j).card ≤ n) :
    2 * n * (∑ p : Equiv.Perm (Fin n),
      HeavySelection.badCount neighbors known p x) ≤
        Fintype.card (Equiv.Perm (Fin n)) * n * neighbors.card := by
  classical
  have hcol (j : Fin d) (hj : j ∈ neighbors) :
      2 * n * (∑ p : Equiv.Perm (Fin n),
        if (p x, j) ∈ known then (1 : ℕ) else 0) ≤
          Fintype.card (Equiv.Perm (Fin n)) * n := by
    have hm := HeavySelection.permutation_marginal_sum x
      (fun k => if (k, j) ∈ known then (1 : ℕ) else 0)
    have hcount : (∑ k : Fin n, if (k, j) ∈ known then (1 : ℕ) else 0) =
        (knownColumn known j).card := by simp [knownColumn]
    rw [Fintype.card_fin, hcount] at hm
    have hb := Nat.mul_le_mul_left (Fintype.card (Equiv.Perm (Fin n))) (hknown j hj)
    nlinarith only [hm, hb]
  calc
    _ = ∑ j ∈ neighbors, 2 * n * (∑ p : Equiv.Perm (Fin n),
        if (p x, j) ∈ known then (1 : ℕ) else 0) := by
      simp only [HeavySelection.badCount]
      rw [Finset.sum_comm, Finset.mul_sum]
    _ ≤ ∑ _j ∈ neighbors, Fintype.card (Equiv.Perm (Fin n)) * n :=
      Finset.sum_le_sum (fun j hj => hcol j hj)
    _ = _ := by simp [Nat.mul_comm, Nat.mul_left_comm]

/-- Select distinct middle rows while retaining at least half the incidences
when every incident right-input column is at most half initially known. -/
theorem row_selector_of_column_bounds {n d : ℕ} (hn : 0 < n) (hdn : d ≤ n)
    (neighbors : Fin d → Finset (Fin d)) (known : Finset (Fin n × Fin d))
    (hknown : ∀ i j, j ∈ neighbors i → 2 * (knownColumn known j).card ≤ n) :
    ∃ c : Fin d → Fin n, Function.Injective c ∧
      (∑ i, (neighbors i).card) ≤
        2 * ∑ i, ((neighbors i).filter (fun j => (c i, j) ∉ known)).card := by
  classical
  let E := ∑ i, (neighbors i).card
  let score (p : Equiv.Perm (Fin n)) :=
    ∑ i, ((neighbors i).filter (fun j => (p (Fin.castLE hdn i), j) ∉ known)).card
  let loss (p : Equiv.Perm (Fin n)) :=
    ∑ i, HeavySelection.badCount (neighbors i) known p (Fin.castLE hdn i)
  let P := Fintype.card (Equiv.Perm (Fin n))
  have hpartition (p : Equiv.Perm (Fin n)) : score p + loss p = E := by
    have hrow (i : Fin d) :
        ((neighbors i).filter
          (fun j => (p (Fin.castLE hdn i), j) ∉ known)).card +
          HeavySelection.badCount (neighbors i) known p (Fin.castLE hdn i) =
            (neighbors i).card := by
      simpa [HeavySelection.badCount, Nat.add_comm] using
        Finset.card_filter_add_card_filter_not (s := neighbors i)
          (fun j => (p (Fin.castLE hdn i), j) ∈ known)
    simpa [score, loss, E, Finset.sum_add_distrib] using
      Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin d))) rfl (fun i _ => hrow i)
  have hloss : 2 * n * (∑ p : Equiv.Perm (Fin n), loss p) ≤ P * n * E := by
    calc
      _ = ∑ i, 2 * n * (∑ p : Equiv.Perm (Fin n),
          HeavySelection.badCount (neighbors i) known p (Fin.castLE hdn i)) := by
        simp only [loss]
        rw [Finset.sum_comm, Finset.mul_sum]
      _ ≤ ∑ i, P * n * (neighbors i).card := by
        apply Finset.sum_le_sum
        intro i _
        exact badCount_sum_twice_le (neighbors i) known (Fin.castLE hdn i) (hknown i)
      _ = P * n * E := by simp only [E, Finset.mul_sum]
  have hsum : (∑ p : Equiv.Perm (Fin n), score p) +
      (∑ p : Equiv.Perm (Fin n), loss p) = P * E := by
    simpa [P, Finset.sum_add_distrib] using
      Finset.sum_congr (s₁ := (Finset.univ : Finset (Equiv.Perm (Fin n)))) rfl
        (fun p _ => hpartition p)
  have havg : P * E ≤ 2 * ∑ p : Equiv.Perm (Fin n), score p := by
    apply Nat.le_of_mul_le_mul_left (c := n) _ hn
    have hsumN := congrArg (fun k : ℕ => n * k) hsum
    nlinarith only [hloss, hsumN]
  have hexists : ∃ p : Equiv.Perm (Fin n), E ≤ 2 * score p := by
    by_contra! hbad
    have hstrict : (∑ p : Equiv.Perm (Fin n), 2 * score p) <
        ∑ _p : Equiv.Perm (Fin n), E := by
      apply Finset.sum_lt_sum
      · intro p _
        exact Nat.le_of_lt (hbad p)
      · exact ⟨Equiv.refl _, Finset.mem_univ _, hbad _⟩
    have hreverse : (∑ _p : Equiv.Perm (Fin n), E) ≤
        ∑ p : Equiv.Perm (Fin n), 2 * score p := by
      simpa [P, ← Finset.mul_sum] using havg
    exact Nat.not_lt_of_ge hreverse hstrict
  obtain ⟨p, hp⟩ := hexists
  exact ⟨fun i => p (Fin.castLE hdn i),
    HeavySelection.selected_rows_injective hdn p, hp⟩

end DNDLowerBound

/-- The direct DND bound for any receiver whose output mass is at least the
average d²/n. Initial views need not be finite. The premise `d*d ≤ n*M`
expresses the average threshold without natural division or rounding. -/
theorem dnd_receiver_round_bound
    {S View Node Payload : Type*}
    [Semiring S] [Fintype S] [Fintype Node] [Fintype Payload]
    (n d κ rounds a b C : ℕ) (hn : 1 < n) (_hd : 0 < d) (hdn : d ≤ n)
    (hlarge : 8 * κ * κ ≤ n)
    (neighbors : Fin d → Finset (Fin d))
    (houtputs : d * d ≤ n * ∑ i, (neighbors i).card)
    (knownA : Finset (Fin d × Fin n)) (knownB : Finset (Fin n × Fin d))
    (hknownA : knownA.card ≤ κ * d) (hknownB : knownB.card ≤ κ * d)
    (ha : 0 < a) (hb : 0 < b)
    (halphabet : n ^ a ≤ Fintype.card S ^ b)
    (hobservation : 1 + Fintype.card Node * Fintype.card Payload ≤ n ^ C)
    (view : Matrix (Fin d) (Fin n) S → Matrix (Fin n) (Fin d) S → View)
    (encode : Matrix (Fin d) (Fin n) S → Matrix (Fin n) (Fin d) S →
      Communication.Transcript Node Payload rounds)
    (decode : View → Communication.Transcript Node Payload rounds →
      Matrix (Fin d) (Fin d) S)
    (locality : ∀ A A' B B',
      (∀ i k, (i, k) ∈ knownA → A i k = A' i k) →
      (∀ k j, (k, j) ∈ knownB → B k j = B' k j) → view A B = view A' B')
    (correct : ∀ A B i j, j ∈ neighbors i →
      decode (view A B) (encode A B) i j = (A * B) i j) :
    a * (∑ i, (neighbors i).card) ≤ 4 * b * C * rounds := by
  classical
  let M := ∑ i, (neighbors i).card
  let H : Finset (Fin d) := Finset.univ.filter
    (fun j => n < 2 * (DNDLowerBound.knownColumn knownB j).card)
  let outside := fun i => (neighbors i).filter (fun j => j ∉ H)
  let inside := fun i => (neighbors i).filter (fun j => j ∈ H)
  have hpartition : (∑ i, (inside i).card) + (∑ i, (outside i).card) = M := by
    simpa [inside, outside, M, Finset.sum_add_distrib] using
      Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin d))) rfl
        (fun i _ => Finset.card_filter_add_card_filter_not (s := neighbors i)
          (fun j => j ∈ H))
  have hnpos : 0 < n := by omega
  by_cases hout : M ≤ 2 * ∑ i, (outside i).card
  · have hcolumns : ∀ i j, j ∈ outside i →
        2 * (DNDLowerBound.knownColumn knownB j).card ≤ n := by
      intro i j hj
      have hnot := (Finset.mem_filter.mp hj).2
      by_contra h
      apply hnot
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    obtain ⟨c, hinj, hscore⟩ := DNDLowerBound.row_selector_of_column_bounds
      hnpos hdn outside knownB hcolumns
    have hcapacity := row_selector_polynomial_information_bound_avoiding
      (Finset.univ : Finset (Fin d)) outside knownB c
      (fun _ _ _ _ he => hinj he) n a b C hn ha hb halphabet hobservation
      (fun B => view (rowSelector (S := S) c) B)
      (fun B => encode (rowSelector (S := S) c) B) decode
      (fun B B' he => locality _ _ B B' (fun _ _ _ => rfl) he)
      (fun B i j _ hj => correct _ B i j (Finset.mem_filter.mp hj).1)
    have hm := Nat.mul_le_mul_left a hout
    have hs := Nat.mul_le_mul_left (2 * a) hscore
    change a * M ≤ 4 * b * C * rounds
    nlinarith only [hm, hs, hcapacity]
  · have hin : M ≤ 2 * ∑ i, (inside i).card := by omega
    have hH : n * H.card ≤ 2 * knownB.card := by
      calc
        n * H.card = ∑ _j ∈ H, n := by simp [Nat.mul_comm]
        _ ≤ ∑ j ∈ H, 2 * (DNDLowerBound.knownColumn knownB j).card := by
          apply Finset.sum_le_sum
          intro j hj
          exact (Finset.mem_filter.mp hj).2.le
        _ ≤ ∑ j : Fin d, 2 * (DNDLowerBound.knownColumn knownB j).card :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ H)
        _ = 2 * knownB.card := by
          rw [← Finset.mul_sum, DNDLowerBound.knownColumn_sum]
    have hHknown : n * H.card ≤ 2 * κ * d := by
      have h := Nat.mul_le_mul_left 2 hknownB
      nlinarith only [hH, h]
    let transposedKnown := knownA.image Prod.swap
    have htransposedKnown : transposedKnown.card ≤ κ * d :=
      Finset.card_image_le.trans hknownA
    let columns := DNDLowerBound.columnNeighbors neighbors
    have hsize : H.card ≤ n := by
      have hcard : H.card ≤ d := by
        simpa using Finset.card_le_card (Finset.subset_univ H)
      exact hcard.trans hdn
    obtain ⟨c, hinj, hselect⟩ := exists_heavy_row_selector
      n hnpos H hsize columns transposedKnown
    let I := ∑ j ∈ H, (columns j).card
    let Q := ∑ j ∈ H,
      ((columns j).filter (fun i => (c j, i) ∉ transposedKnown)).card
    have hI : M ≤ 2 * I := by
      simpa only [I, columns, DNDLowerBound.columnNeighbors_sum] using hin
    have hselect' : n * I ≤ n * Q + H.card * (κ * d) := by
      have hk := Nat.mul_le_mul_left H.card htransposedKnown
      change n * I ≤ n * Q + H.card * transposedKnown.card at hselect
      nlinarith only [hselect, hk]
    have hfour : M ≤ 4 * Q := by
      change d * d ≤ n * M at houtputs
      have hs := Nat.mul_le_mul_left n hselect'
      have hh := Nat.mul_le_mul_right (κ * d) hHknown
      have hm := Nat.mul_le_mul_left (4 * κ * κ) houtputs
      have hi := Nat.mul_le_mul_left (n * n) hI
      have hl := Nat.mul_le_mul_right (n * M) hlarge
      have hscaled : n * n * M ≤ n * n * (4 * Q) := by
        nlinarith only [hs, hh, hm, hi, hl]
      exact Nat.le_of_mul_le_mul_left hscaled (Nat.mul_pos hnpos hnpos)
    have hcapacity := row_selector_polynomial_information_bound_avoiding
      H columns transposedKnown c hinj n a b C hn ha hb halphabet hobservation
      (fun B => view B.transpose (selector (S := S) c))
      (fun B => encode B.transpose (selector (S := S) c))
      (fun v trace => (decode v trace).transpose)
      (fun B B' he => locality _ _ _ _
        (fun i k hik => he k i (Finset.mem_image.mpr ⟨(i, k), hik, rfl⟩))
        (fun _ _ _ => rfl))
      (fun B j i _ hi => by
        have h := correct B.transpose (selector (S := S) c) i j
          (Finset.mem_filter.mp hi).2
        simpa only [Matrix.transpose_apply, mul_selector, rowSelector_mul] using h)
    change a * Q ≤ b * C * rounds at hcapacity
    have hm := Nat.mul_le_mul_left a hfour
    change a * M ≤ 4 * b * C * rounds
    nlinarith only [hm, hcapacity]

/-- Every output is counted once, with no balance equality assumed. -/
theorem dnd_output_ownership_counts_sum (n d : ℕ)
    (owner : Fin d → Fin d → Fin n) :
    (∑ p : Fin n, ∑ i : Fin d,
      (Finset.univ.filter (fun j : Fin d => owner i j = p)).card) = d * d := by
  have hrow (i : Fin d) :
      (∑ p : Fin n, (Finset.univ.filter (fun j : Fin d => owner i j = p)).card) = d := by
    calc
      _ = ∑ p : Fin n, ∑ j : Fin d,
          if owner i j = p then (1 : ℕ) else 0 := by simp
      _ = ∑ j : Fin d, ∑ p : Fin n,
          if owner i j = p then (1 : ℕ) else 0 := Finset.sum_comm
      _ = d := by simp
  rw [Finset.sum_comm]
  simp_rw [hrow]
  simp

/-- An arbitrary ownership map has a receiver meeting the average threshold. -/
theorem exists_dnd_owner_many_outputs (n d : ℕ) (hn : 0 < n)
    (owner : Fin d → Fin d → Fin n) :
    ∃ p : Fin n, d * d ≤ n * ∑ i : Fin d,
      (Finset.univ.filter (fun j : Fin d => owner i j = p)).card := by
  by_contra! hbad
  have hstrict : (∑ p : Fin n, n * ∑ i : Fin d,
      (Finset.univ.filter (fun j : Fin d => owner i j = p)).card) <
        ∑ _p : Fin n, d * d := by
    apply Finset.sum_lt_sum
    · intro p _
      exact Nat.le_of_lt (hbad p)
    · exact ⟨⟨0, hn⟩, Finset.mem_univ _, hbad _⟩
  rw [← Finset.mul_sum, dnd_output_ownership_counts_sum] at hstrict
  simp at hstrict

/-- The direct DND lower bound for n processors with arbitrary fixed output
ownership. The natural form `a*d² ≤ 4*b*C*T*n` avoids division and is valid
even when the average output load d²/n is below one. -/
theorem distributed_dnd_round_bound
    {S View Payload : Type*} [Semiring S] [Fintype S] [Fintype Payload]
    (n d κ rounds a b C : ℕ) (hn : 1 < n) (hd : 0 < d) (hdn : d ≤ n)
    (hlarge : 8 * κ * κ ≤ n)
    (owner : Fin d → Fin d → Fin n)
    (knownA : Fin n → Finset (Fin d × Fin n))
    (knownB : Fin n → Finset (Fin n × Fin d))
    (hknownA : ∀ p, (knownA p).card ≤ κ * d)
    (hknownB : ∀ p, (knownB p).card ≤ κ * d)
    (ha : 0 < a) (hb : 0 < b)
    (halphabet : n ^ a ≤ Fintype.card S ^ b)
    (hobservation : 1 + n * Fintype.card Payload ≤ n ^ C)
    (view : Fin n → Matrix (Fin d) (Fin n) S → Matrix (Fin n) (Fin d) S → View)
    (encode : Fin n → Matrix (Fin d) (Fin n) S → Matrix (Fin n) (Fin d) S →
      Communication.Transcript (Fin n) Payload rounds)
    (decode : Fin n → View → Communication.Transcript (Fin n) Payload rounds →
      Matrix (Fin d) (Fin d) S)
    (locality : ∀ p A A' B B',
      (∀ i k, (i, k) ∈ knownA p → A i k = A' i k) →
      (∀ k j, (k, j) ∈ knownB p → B k j = B' k j) → view p A B = view p A' B')
    (correct : ∀ p A B i j, owner i j = p →
      decode p (view p A B) (encode p A B) i j = (A * B) i j) :
    a * d * d ≤ 4 * b * C * rounds * n := by
  classical
  obtain ⟨p, hp⟩ := exists_dnd_owner_many_outputs n d (by omega) owner
  have h := dnd_receiver_round_bound n d κ rounds a b C hn hd hdn hlarge
    (fun i => Finset.univ.filter (fun j => owner i j = p)) hp
    (knownA p) (knownB p) (hknownA p) (hknownB p) ha hb halphabet
    (by simpa using hobservation) (view p) (encode p) (decode p) (locality p)
    (fun A B i j hj => correct p A B i j (Finset.mem_filter.mp hj).2)
  have hm := Nat.mul_le_mul_left a hp
  have hr := Nat.mul_le_mul_left n h
  nlinarith only [hm, hr]

end RectangularMM
