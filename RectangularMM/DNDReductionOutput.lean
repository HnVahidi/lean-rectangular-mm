module

public import RectangularMM.DNDReductionCache

@[expose] public section

/-! # Final output collection for sequential DND calls

Only genuine square output positions are routed. Their sources are the fixed
owners of the corresponding local oracle output indices. The source-load bound
is derived from oracle correctness and the direct DND information lower bound.
-/

open scoped BigOperators

namespace RectangularMM.DNDReduction.Output

open BlockPadding

abbrev Results (n d : ℕ) (S : Type*) :=
  (Fin (blockCount n d) × Fin (blockCount n d)) → Matrix (Fin d) (Fin d) S

theorem index_pair_injective {n d : ℕ} (hd : 0 < d) :
    Function.Injective (fun i : Fin n => (blockOf hd i, offsetOf hd i)) := by
  intro i j h
  have hv := congrArg
    (fun p : Fin (blockCount n d) × Fin d => p.1.val * d + p.2.val) h
  apply Fin.ext
  simpa only [index_reconstruction] using hv

def source {n d : ℕ} (hd : 0 < d) (owner : Fin d → Fin d → Fin n)
    (ij : Fin n × Fin n) : Fin n := owner (offsetOf hd ij.1) (offsetOf hd ij.2)

theorem source_load {n d : ℕ} (hd : 0 < d) (owner : Fin d → Fin d → Fin n)
    (node : Fin n) :
    (Finset.univ.filter (fun ij : Fin n × Fin n => source hd owner ij = node)).card ≤
      (blockCount n d * blockCount n d) *
        (Finset.univ.filter (fun ij : Fin d × Fin d => owner ij.1 ij.2 = node)).card := by
  classical
  let fiber := Finset.univ.filter (fun ij : Fin n × Fin n => source hd owner ij = node)
  let localOwned := Finset.univ.filter (fun ij : Fin d × Fin d => owner ij.1 ij.2 = node)
  let code : fiber → (Fin (blockCount n d) × Fin (blockCount n d)) × localOwned := fun p =>
    ((blockOf hd p.val.1, blockOf hd p.val.2),
      ⟨(offsetOf hd p.val.1, offsetOf hd p.val.2),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp p.property).2⟩⟩)
  have hinj : Function.Injective code := by
    intro x y hxy
    have hb := congrArg Prod.fst hxy
    have ho := congrArg (fun p => p.2.val) hxy
    have hrowBlock : blockOf hd x.val.1 = blockOf hd y.val.1 :=
      congrArg (fun p : Fin (blockCount n d) × Fin (blockCount n d) => p.1) hb
    have hcolumnBlock : blockOf hd x.val.2 = blockOf hd y.val.2 :=
      congrArg (fun p : Fin (blockCount n d) × Fin (blockCount n d) => p.2) hb
    have hrowOffset : offsetOf hd x.val.1 = offsetOf hd y.val.1 :=
      congrArg (fun p : Fin d × Fin d => p.1) ho
    have hcolumnOffset : offsetOf hd x.val.2 = offsetOf hd y.val.2 :=
      congrArg (fun p : Fin d × Fin d => p.2) ho
    apply Subtype.ext
    exact Prod.ext (index_pair_injective hd (Prod.ext hrowBlock hrowOffset))
      (index_pair_injective hd (Prod.ext hcolumnBlock hcolumnOffset))
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] using
    Fintype.card_le_of_injective code hinj

theorem oracle_source_load {n d time κ : ℕ} {S State Payload : Type*}
    [Semiring S] [Fintype S] [Fintype Payload]
    (oracle : Oracle n d time κ S State Payload)
    (hn : 1 < n) (hd : 0 < d) (hdn : d ≤ n) (hlarge : 8 * κ * κ ≤ n)
    (a b C : ℕ) (ha : 0 < a) (hb : 0 < b)
    (halphabet : n ^ a ≤ Fintype.card S ^ b)
    (hobservation : 1 + n * Fintype.card Payload ≤ n ^ C) (node : Fin n) :
    (Finset.univ.filter (fun ij : Fin n × Fin n => source hd oracle.ownerC ij = node)).card ≤
      (4 * b * C) * (blockCount n d * blockCount n d) * time := by
  have hload := source_load hd oracle.ownerC node
  rw [← oracle.outputCount_eq_card node] at hload
  have h := Nat.mul_le_mul_left (blockCount n d * blockCount n d)
    (oracle.output_load_bound hn hd hdn hlarge a b C ha hb halphabet hobservation node)
  nlinarith only [hload, h]

def sourceView {n d : ℕ} {S : Type*} (hd : 0 < d)
    (owner : Fin d → Fin d → Fin n) (node : Fin n) (results : Results n d S) :
    ScheduledProtocol.Lookup (Fin n × Fin n) S :=
  fun ij => if source hd owner ij = node then
    some (results (blockOf hd ij.1, blockOf hd ij.2) (offsetOf hd ij.1) (offsetOf hd ij.2))
  else none

/-- Exact partial-product correctness at each oracle owner supplies the real
square-product values to the final routing program. -/
theorem sourceView_correct {n d : ℕ} {S : Type*} [Semiring S]
    (hd : 0 < d) (owner : Fin d → Fin d → Fin n)
    (A B : Matrix (Fin n) (Fin n) S) (results : Fin n → Results n d S)
    (hresults : ∀ node row column i j, owner i j = node →
      results node (row, column) i j = (leftBlock A row * rightBlock B column) i j) :
    (fun node => sourceView hd owner node (results node)) =
      ScheduledProtocol.sourceView (source hd owner) (fun ij => (A * B) ij.1 ij.2) := by
  funext node ij
  by_cases h : source hd owner ij = node
  · simp only [sourceView, ScheduledProtocol.sourceView, ite_eq_left h, Option.some.injEq]
    exact (hresults node _ _ _ _ h).trans (block_call_correct hd A B ij.1 ij.2)
  · simp [sourceView, ScheduledProtocol.sourceView, h]

theorem exists_final_schedule {n d time κ κoutput : ℕ} {S State Payload : Type*}
    [Semiring S] [Fintype S] [Fintype Payload]
    (oracle : Oracle n d time κ S State Payload)
    (hn : 1 < n) (hd : 0 < d) (hdn : d ≤ n) (hlarge : 8 * κ * κ ≤ n)
    (a b C : ℕ) (ha : 0 < a) (hb : 0 < b)
    (halphabet : n ^ a ≤ Fintype.card S ^ b)
    (hobservation : 1 + n * Fintype.card Payload ≤ n ^ C)
    (ownerSquare : Fin n → Fin n → Fin n)
    (hSquare : ∀ node, (Finset.univ.filter
      (fun ij : Fin n × Fin n => ownerSquare ij.1 ij.2 = node)).card ≤ κoutput * n) :
    ∃ slot : (Fin n × Fin n) → Fin
        (2 * ((4 * b * C) * (blockCount n d * blockCount n d) * time + κoutput * n)),
      StaticRouting.LegalOn Finset.univ (source hd oracle.ownerC)
        (fun ij => ownerSquare ij.1 ij.2) slot := by
  apply StaticRouting.exists_schedule
  · intro node
    exact (oracle_source_load oracle hn hd hdn hlarge a b C ha hb
      halphabet hobservation node).trans (Nat.le_add_right _ _)
  · intro node
    exact (hSquare node).trans (Nat.le_add_left _ _)

end RectangularMM.DNDReduction.Output
