module

public import RectangularMM.DNDUpperPrimitives
public import RectangularMM.InputRelocation

@[expose] public section

/-! # NDN multiplication by locally padding a cited square primitive
Only original n-by-d and d-by-n entries are routed. Padding zeros are generated
locally, and locality of the padded square view is proved. The existing generic
input-relocation program then supplies all communication and actual executions.
-/

open scoped BigOperators

universe uS uState uPayload

namespace RectangularMM.SquarePadding

def left {n d : ℕ} {S : Type*} [Zero S] (A : Matrix (Fin n) (Fin d) S) :
    Matrix (Fin n) (Fin n) S :=
  fun i k => if h : k.val < d then A i ⟨k.val, h⟩ else 0

def right {n d : ℕ} {S : Type*} [Zero S] (B : Matrix (Fin d) (Fin n) S) :
    Matrix (Fin n) (Fin n) S :=
  fun k j => if h : k.val < d then B ⟨k.val, h⟩ j else 0

theorem product_eq {n d : ℕ} {S : Type*} [Semiring S] (hdn : d ≤ n)
    (A : Matrix (Fin n) (Fin d) S) (B : Matrix (Fin d) (Fin n) S) :
    left A * right B = A * B := by
  classical
  ext i j
  let f : ℕ → S := fun k => if h : k < d then A i ⟨k, h⟩ * B ⟨k, h⟩ j else 0
  have hterm (k : Fin n) : left A i k * right B k j = f k.val := by
    by_cases h : k.val < d <;> simp [left, right, f, h]
  calc
    _ = ∑ k : Fin n, f k.val := by
      simp only [Matrix.mul_apply]
      exact Finset.sum_congr rfl (fun k _ => hterm k)
    _ = ∑ k ∈ Finset.range n, f k := Fin.sum_univ_eq_sum_range f n
    _ = ∑ k ∈ Finset.range d, f k := by
      symm
      apply Finset.sum_subset (Finset.range_mono hdn)
      intro k _ hk
      simp only [Finset.mem_range] at hk
      simp [f, hk]
    _ = ∑ k : Fin d, f k.val := (Fin.sum_univ_eq_sum_range f d).symm
    _ = (A * B) i j := by simp [Matrix.mul_apply, f]

def restrictedA {n d : ℕ} (hdn : d ≤ n) (owner : Fin n → Fin n → Fin n) :
    Fin n → Fin d → Fin n := fun i k => owner i (Fin.castLE hdn k)

def restrictedB {n d : ℕ} (hdn : d ≤ n) (owner : Fin n → Fin n → Fin n) :
    Fin d → Fin n → Fin n := fun k j => owner (Fin.castLE hdn k) j

theorem restrictedA_load {n d L : ℕ} (hdn : d ≤ n) (owner : Fin n → Fin n → Fin n)
    (hload : ∀ node, (Finset.univ.filter (fun p : Fin n × Fin n => owner p.1 p.2 = node)).card ≤ L)
    (node : Fin n) :
    (Finset.univ.filter (fun p : Fin n × Fin d => restrictedA hdn owner p.1 p.2 = node)).card ≤ L := by
  classical
  apply (Finset.card_le_card_of_injOn (fun p : Fin n × Fin d => (p.1, Fin.castLE hdn p.2)) ?_ ?_).trans (hload node)
  · intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
  · intro p _ q _ h
    apply Prod.ext
    · exact congrArg (fun p : Fin n × Fin n => p.1) h
    · apply Fin.ext
      simpa only [Fin.val_castLE] using congrArg (fun p : Fin n × Fin n => p.2.val) h

theorem restrictedB_load {n d L : ℕ} (hdn : d ≤ n) (owner : Fin n → Fin n → Fin n)
    (hload : ∀ node, (Finset.univ.filter (fun p : Fin n × Fin n => owner p.1 p.2 = node)).card ≤ L)
    (node : Fin n) :
    (Finset.univ.filter (fun p : Fin d × Fin n => restrictedB hdn owner p.1 p.2 = node)).card ≤ L := by
  classical
  apply (Finset.card_le_card_of_injOn (fun p : Fin d × Fin n => (Fin.castLE hdn p.1, p.2)) ?_ ?_).trans (hload node)
  · intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
  · intro p _ q _ h
    apply Prod.ext
    · apply Fin.ext
      simpa only [Fin.val_castLE] using congrArg (fun p : Fin n × Fin n => p.1.val) h
    · exact congrArg (fun p : Fin n × Fin n => p.2) h

theorem padded_view_locality {n d : ℕ} {S : Type*} [Zero S]
    (hdn : d ≤ n) (ownerA ownerB : Fin n → Fin n → Fin n)
    (A A' : Matrix (Fin n) (Fin d) S) (B B' : Matrix (Fin d) (Fin n) S) (node : Fin n)
    (hA : ∀ i k, restrictedA hdn ownerA i k = node → A i k = A' i k)
    (hB : ∀ k j, restrictedB hdn ownerB k j = node → B k j = B' k j) :
    DNDUpperBound.squareInitialView ownerA ownerB (left A) (right B) node =
      DNDUpperBound.squareInitialView ownerA ownerB (left A') (right B') node := by
  apply DNDUpperBound.squareInitialView_locality
  · intro i k hk
    by_cases h : k.val < d
    · let original : Fin d := ⟨k.val, h⟩
      have he : Fin.castLE hdn original = k := Fin.ext rfl
      have ho : restrictedA hdn ownerA i original = node := by
        simpa only [restrictedA, he] using hk
      simpa only [left, dite_eq_left h] using hA i original ho
    · simp only [left, dite_eq_right h]
  · intro k j hk
    by_cases h : k.val < d
    · let original : Fin d := ⟨k.val, h⟩
      have he : Fin.castLE hdn original = k := Fin.ext rfl
      have ho : restrictedB hdn ownerB original j = node := by
        simpa only [restrictedB, he] using hk
      simpa only [right, dite_eq_left h] using hB original j ho
    · simp only [right, dite_eq_right h]

variable {n d κ κin κout R : ℕ} {S : Type uS} [Semiring S]

/-- Before relocation, the same square code operates on locally generated
padded views. Only real input entries have owners in this NDN interface. -/
noncomputable def asNDNAlgorithm (hdn : d ≤ n)
    (square : DNDUpperBound.SquarePrimitive.{uS,uState,uPayload} S n κin κout R)
    [Fintype square.Payload] :
    MatrixAlgorithm.{uS,uS,uState,uPayload} n n d n S
      (restrictedA hdn square.ownerA) (restrictedB hdn square.ownerB) where
  View := DNDUpperBound.SquareView n S
  State := square.State
  Payload := square.Payload
  payloadFinite := inferInstance
  rounds := R
  ownerOut := square.ownerOut
  initialView A B := DNDUpperBound.squareInitialView square.ownerA square.ownerB (left A) (right B)
  locality := padded_view_locality hdn square.ownerA square.ownerB
  program := square.program
  execute A B := square.execute (left A) (right B)
  correct A B node i j howner :=
    (square.correct (left A) (right B) node i j howner).trans
      (congrArg (fun matrix => matrix i j) (product_eq hdn A B))

def rounds (n d κ κin R : ℕ) : ℕ := 4 * (κ * d + κin * n) + R

theorem rounds_le (hdn : d ≤ n) : rounds n d κ κin R ≤ 4 * (κ + κin) * n + R := by
  have h := Nat.mul_le_mul_left κ hdn
  dsimp [rounds]
  nlinarith only [h]

omit [Semiring S] in
/-- Only original entries contribute routing words. No padded zero is a packet. -/
theorem relocated_payload_card_le {Q : Type*} [Fintype S] [Fintype Q] {c cq : ℕ}
    (hn : 1 < n) (hdn : d ≤ n) (hS : Fintype.card S ≤ n ^ c) (hQ : Fintype.card Q ≤ n ^ cq) :
    Fintype.card (InputRelocation.Packet n d n) * Fintype.card S + Fintype.card Q ≤
      n ^ (c + cq + 4) := by
  have hnpos : 0 < n := by omega
  have hdnMul := Nat.mul_le_mul_right n hdn
  have hCube := Nat.mul_le_mul_left (n * n) (show 2 ≤ n by omega)
  have hpacket : Fintype.card (InputRelocation.Packet n d n) ≤ n ^ 3 := by
    simp only [InputRelocation.Packet, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    nlinarith only [hdnMul, hCube]
  have hroute : Fintype.card (InputRelocation.Packet n d n) * Fintype.card S ≤ n ^ (c + 3) := by
    calc
      _ ≤ n ^ 3 * n ^ c := Nat.mul_le_mul hpacket hS
      _ = _ := by simp only [← pow_add]; congr 1; omega
  have h1 := hroute.trans (Nat.pow_le_pow_right hnpos (show c + 3 ≤ c + cq + 3 by omega))
  have h2 := hQ.trans (Nat.pow_le_pow_right hnpos (show cq ≤ c + cq + 3 by omega))
  calc
    _ ≤ 2 * n ^ (c + cq + 3) := by omega
    _ ≤ n * n ^ (c + cq + 3) := Nat.mul_le_mul_right _ (by omega : 2 ≤ n)
    _ = _ := by simp only [← pow_succ']

/-- A word-bounded actual NDN algorithm obtained from the cited n-node square
primitive, with arbitrary balanced original input owners and O(n) routing. -/
theorem exists_algorithm [Fintype S] {c cq : ℕ} (hn : 1 < n) (hdn : d ≤ n)
    (square : DNDUpperBound.SquarePrimitive.{uS,uState,uPayload} S n κin κout R)
    [Fintype square.Payload]
    (hS : Fintype.card S ≤ n ^ c) (hQ : Fintype.card square.Payload ≤ n ^ cq)
    (ownerA : Fin n → Fin d → Fin n) (ownerB : Fin d → Fin n → Fin n)
    (hA : ∀ node, (Finset.univ.filter (fun p : Fin n × Fin d => ownerA p.1 p.2 = node)).card ≤ κ * d)
    (hB : ∀ node, (Finset.univ.filter (fun p : Fin d × Fin n => ownerB p.1 p.2 = node)).card ≤ κ * d) :
    ∃ algorithm : MatrixAlgorithm.{uS,uS,max uS uState,max uS uPayload} n n d n S ownerA ownerB,
      algorithm.rounds = rounds n d κ κin R ∧ algorithm.ownerOut = square.ownerOut ∧
      algorithm.WordBound (c + cq + 4) ∧ algorithm.OutputBound (κout * n) ∧
      algorithm.rounds ≤ 4 * (κ + κin) * n + R := by
  obtain ⟨algorithm, htime, howner, hcard⟩ :=
    InputRelocation.exists_relocated_algorithm (κ * d) (κin * n) (asNDNAlgorithm hdn square)
      ownerA ownerB hA hB
      (restrictedA_load hdn square.ownerA square.input_loadA)
      (restrictedB_load hdn square.ownerB square.input_loadB)
  have hrounds : algorithm.rounds = rounds n d κ κin R := htime
  have hout : algorithm.ownerOut = square.ownerOut := howner
  refine ⟨algorithm, hrounds, hout, ?_, ?_, ?_⟩
  · change @Fintype.card algorithm.Payload algorithm.payloadFinite ≤ _
    rw [hcard]
    change Fintype.card (InputRelocation.Packet n d n) * Fintype.card S + Fintype.card square.Payload ≤ _
    exact relocated_payload_card_le hn hdn hS hQ
  · intro node
    rw [hout]
    exact square.output_load node
  · rw [hrounds]
    exact rounds_le hdn

end RectangularMM.SquarePadding
