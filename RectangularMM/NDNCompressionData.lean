module

public import RectangularMM.MatrixAlgorithm
public import RectangularMM.GroupedExecution
public import RectangularMM.ScheduledProtocol
public import RectangularMM.CubeRounding

@[expose] public section

/-! # Local data movement for compressing virtual square algorithms

Startup packets carry independent matrix entries once. Each physical node then
forms zero-filled completions for its hosted virtual nodes and uses the proved
initial-view locality of the virtual algorithm. Final packets read only the
owned output at the physical host of its virtual owner.
-/

open scoped BigOperators

namespace RectangularMM.NDNCompression

abbrev Entry (K : ℕ) := (Fin K × Fin K) ⊕ (Fin K × Fin K)

instance entryDecidableEq (K : ℕ) : DecidableEq (Entry K) :=
  @instDecidableEqSum (Fin K × Fin K) (Fin K × Fin K) inferInstance inferInstance

def entryOwner {nodes K : ℕ} (ownerA ownerB : Fin K → Fin K → Fin nodes) : Entry K → Fin nodes
  | .inl (i, k) => ownerA i k
  | .inr (k, j) => ownerB k j

def entryValue {K : ℕ} {S : Type*} (A B : Matrix (Fin K) (Fin K) S) : Entry K → S
  | .inl (i, k) => A i k
  | .inr (k, j) => B k j

/-- Public bounded fibers compose, including parallel packet labels. -/
theorem fiber_comp_bound {A B P : Type*} [Fintype A] [Fintype B]
    [DecidableEq B] [DecidableEq P] (f : A → B) (g : B → P) (D s : ℕ)
    (hf : ∀ b, (Finset.univ.filter (fun a => f a = b)).card ≤ D)
    (hg : ∀ p, (Finset.univ.filter (fun b => g b = p)).card ≤ s) (p : P) :
    (Finset.univ.filter (fun a => g (f a) = p)).card ≤ s * D := by
  classical
  let fiber := Finset.univ.filter (fun b => g b = p)
  have heq : (∑ b ∈ fiber, (Finset.univ.filter (fun a => f a = b)).card) =
      (Finset.univ.filter (fun a => g (f a) = p)).card := by
    simpa only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] using
      Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset A) fiber f
  calc
    _ = ∑ b ∈ fiber, (Finset.univ.filter (fun a => f a = b)).card := heq.symm
    _ ≤ ∑ _b ∈ fiber, D := Finset.sum_le_sum (fun b _ => hf b)
    _ = fiber.card * D := by simp
    _ ≤ s * D := Nat.mul_le_mul_right D (hg p)

theorem entry_owner_load {nodes K D : ℕ} (ownerA ownerB : Fin K → Fin K → Fin nodes)
    (hA : ∀ node, (Finset.univ.filter
      (fun ik : Fin K × Fin K => ownerA ik.1 ik.2 = node)).card ≤ D)
    (hB : ∀ node, (Finset.univ.filter
      (fun kj : Fin K × Fin K => ownerB kj.1 kj.2 = node)).card ≤ D) (node : Fin nodes) :
    (Finset.univ.filter (fun p : Entry K => entryOwner ownerA ownerB p = node)).card ≤ 2 * D := by
  classical
  have hcount :
      (Finset.univ.filter (fun p : Entry K => entryOwner ownerA ownerB p = node)).card =
      (Finset.univ.filter (fun ik : Fin K × Fin K => ownerA ik.1 ik.2 = node)).card +
      (Finset.univ.filter (fun kj : Fin K × Fin K => ownerB kj.1 kj.2 = node)).card := by
    calc
      _ = ∑ p : Entry K, if entryOwner ownerA ownerB p = node then (1 : ℕ) else 0 := by simp
      _ = (∑ ik : Fin K × Fin K, if ownerA ik.1 ik.2 = node then (1 : ℕ) else 0) +
          ∑ kj : Fin K × Fin K, if ownerB kj.1 kj.2 = node then (1 : ℕ) else 0 := by
        simp only [Fintype.sum_sum_type, entryOwner]
        rfl
      _ = _ := by simp
  have ha := hA node
  have hb := hB node
  omega

def startupDestination {n K s : ℕ} (placement : Fin n → Fin K × Fin s)
    (virtualA virtualB : Fin K → Fin K → Fin n) (entry : Entry K) : Fin K :=
  (placement (entryOwner virtualA virtualB entry)).1

theorem startup_destination_load {n K s d κ : ℕ} (placement : Fin n → Fin K × Fin s)
    (hinj : Function.Injective placement) (virtualA virtualB : Fin K → Fin K → Fin n)
    (hA : ∀ node, (Finset.univ.filter
      (fun ik : Fin K × Fin K => virtualA ik.1 ik.2 = node)).card ≤ κ * d)
    (hB : ∀ node, (Finset.univ.filter
      (fun kj : Fin K × Fin K => virtualB kj.1 kj.2 = node)).card ≤ κ * d) (node : Fin K) :
    (Finset.univ.filter (fun p : Entry K => startupDestination placement virtualA virtualB p = node)).card ≤
      2 * s * κ * d := by
  have h := fiber_comp_bound (entryOwner virtualA virtualB) (fun v => (placement v).1)
    (2 * (κ * d)) s (entry_owner_load virtualA virtualB hA hB)
    (Simulation.fiber_card_le_slots placement hinj (fun v : Fin n => v) Function.injective_id) node
  calc
    _ ≤ s * (2 * (κ * d)) := h
    _ = 2 * s * κ * d := by ring

def completeA {n K : ℕ} {S : Type*} [Zero S]
    (owner : Fin K → Fin K → Fin n) (v : Fin n)
    (received : ScheduledProtocol.Lookup (Entry K) S) : Matrix (Fin K) (Fin K) S :=
  fun i k => if owner i k = v then (received (.inl (i, k))).getD 0 else 0

def completeB {n K : ℕ} {S : Type*} [Zero S]
    (owner : Fin K → Fin K → Fin n) (v : Fin n)
    (received : ScheduledProtocol.Lookup (Entry K) S) : Matrix (Fin K) (Fin K) S :=
  fun k j => if owner k j = v then (received (.inr (k, j))).getD 0 else 0

noncomputable def hostedViews {n K s : ℕ} {S : Type*} [Semiring S]
    {virtualA virtualB : Fin K → Fin K → Fin n}
    (algorithm : MatrixAlgorithm n K K K S virtualA virtualB)
    (placement : Fin n → Fin K × Fin s) (node : Fin K)
    (received : ScheduledProtocol.Lookup (Entry K) S) : GroupedExecution.Owned (Fin n) algorithm.View := by
  classical
  exact fun v => if (placement v).1 = node then
    some (algorithm.initialView (completeA virtualA v received) (completeB virtualB v received) v)
  else none

theorem hostedViews_correct {n K s routingTime : ℕ} {S : Type*} [Semiring S]
    {virtualA virtualB : Fin K → Fin K → Fin n}
    (algorithm : MatrixAlgorithm n K K K S virtualA virtualB)
    (placement : Fin n → Fin K × Fin s) (physicalA physicalB : Fin K → Fin K → Fin K)
    (slot : Entry K → Fin routingTime)
    (hlegal : StaticRouting.LegalOn Finset.univ (entryOwner physicalA physicalB)
      (startupDestination placement virtualA virtualB) slot)
    (A B : Matrix (Fin K) (Fin K) S) :
    (fun node => hostedViews algorithm placement node
      ((ScheduledProtocol.execution (entryOwner physicalA physicalB)
        (startupDestination placement virtualA virtualB) slot hlegal (entryValue A B)).output node)) =
      GroupedExecution.ownedValues placement (algorithm.initialView A B) := by
  classical
  funext node v
  by_cases hv : (placement v).1 = node
  · simp only [hostedViews, GroupedExecution.ownedValues, ite_eq_left hv, Option.some.injEq]
    apply algorithm.locality
    · intro i k hik
      have hdest : startupDestination placement virtualA virtualB (.inl (i, k)) = node := by
        change (placement (virtualA i k)).1 = node
        rwa [hik]
      simp only [completeA, ite_eq_left hik]
      rw [ScheduledProtocol.output_exact, ite_eq_left hdest]
      rfl
    · intro k j hkj
      have hdest : startupDestination placement virtualA virtualB (.inr (k, j)) = node := by
        change (placement (virtualB k j)).1 = node
        rwa [hkj]
      simp only [completeB, ite_eq_left hkj]
      rw [ScheduledProtocol.output_exact, ite_eq_left hdest]
      rfl
  · simp only [hostedViews, GroupedExecution.ownedValues, ite_eq_right hv]

theorem startup_locality {K : ℕ} {S : Type*}
    (ownerA ownerB : Fin K → Fin K → Fin K)
    (A A' B B' : Matrix (Fin K) (Fin K) S) (node : Fin K)
    (hA : ∀ i k, ownerA i k = node → A i k = A' i k)
    (hB : ∀ k j, ownerB k j = node → B k j = B' k j) :
    ScheduledProtocol.sourceView (entryOwner ownerA ownerB) (entryValue A B) node =
      ScheduledProtocol.sourceView (entryOwner ownerA ownerB) (entryValue A' B') node := by
  apply ScheduledProtocol.sourceView_locality
  intro p hp
  rcases p with ⟨i, k⟩ | ⟨k, j⟩
  · exact hA i k hp
  · exact hB k j hp

def finalSource {n K s : ℕ} (placement : Fin n → Fin K × Fin s)
    (owner : Fin K → Fin K → Fin n) (ij : Fin K × Fin K) : Fin K :=
  (placement (owner ij.1 ij.2)).1

theorem final_source_load {n K s d : ℕ} (placement : Fin n → Fin K × Fin s)
    (hinj : Function.Injective placement) (owner : Fin K → Fin K → Fin n)
    (howner : ∀ node, (Finset.univ.filter
      (fun ij : Fin K × Fin K => owner ij.1 ij.2 = node)).card ≤ d) (node : Fin K) :
    (Finset.univ.filter (fun ij : Fin K × Fin K => finalSource placement owner ij = node)).card ≤ s * d :=
  fiber_comp_bound (fun ij : Fin K × Fin K => owner ij.1 ij.2) (fun v => (placement v).1)
    d s howner (Simulation.fiber_card_le_slots placement hinj (fun v : Fin n => v) Function.injective_id) node

def finalView {n K s : ℕ} {S : Type*} (placement : Fin n → Fin K × Fin s)
    (owner : Fin K → Fin K → Fin n) (node : Fin K)
    (outputs : GroupedExecution.Owned (Fin n) (Matrix (Fin K) (Fin K) S)) :
    ScheduledProtocol.Lookup (Fin K × Fin K) S :=
  fun ij => if finalSource placement owner ij = node then
    (outputs (owner ij.1 ij.2)).map (fun result => result ij.1 ij.2)
  else none

theorem finalView_correct {n K s : ℕ} {S : Type*} [Semiring S]
    {virtualA virtualB : Fin K → Fin K → Fin n}
    (algorithm : MatrixAlgorithm n K K K S virtualA virtualB)
    (placement : Fin n → Fin K × Fin s) (A B : Matrix (Fin K) (Fin K) S) :
    (fun node => finalView placement algorithm.ownerOut node
      (GroupedExecution.ownedValues placement (algorithm.execute A B).output node)) =
        ScheduledProtocol.sourceView (finalSource placement algorithm.ownerOut)
          (fun ij => (A * B) ij.1 ij.2) := by
  classical
  funext node ij
  by_cases h : finalSource placement algorithm.ownerOut ij = node
  · have hp : (placement (algorithm.ownerOut ij.1 ij.2)).1 = node := h
    simp only [finalView, ScheduledProtocol.sourceView, ite_eq_left h,
      GroupedExecution.ownedValues, ite_eq_left hp, Option.map_some, Option.some.injEq]
    exact algorithm.correct A B _ _ _ rfl
  · simp only [finalView, ScheduledProtocol.sourceView, ite_eq_right h]

end RectangularMM.NDNCompression
