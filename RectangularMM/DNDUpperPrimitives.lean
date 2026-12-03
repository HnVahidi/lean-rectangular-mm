module

public import RectangularMM.DNDUpperLayout
public import RectangularMM.ScheduledProtocol

@[expose] public section

/-! # Explicit cited prerequisites for the DND upper bound
Each prerequisite contains one local program fixed before its input values,
actual legal executions, and correctness only for the cited square or vector
task. No rectangular algorithm or rectangular running-time conclusion is a
field. Payload cardinality bounds are supplied at the outer processor count,
so invoking a d-node primitive does not assume O(log d)-bit field elements.
-/

open scoped BigOperators

universe uS uState uPayload

namespace RectangularMM.DNDUpperBound

open DNDUpperLayout

abbrev SquareView (d : ℕ) (S : Type*) := ScheduledProtocol.Lookup (SquarePacket d) S

def squareValues {d : ℕ} {S : Type*} (A B : Matrix (Fin d) (Fin d) S) : SquarePacket d → S :=
  Sum.elim (fun p => A p.1 p.2) (fun p => B p.1 p.2)

def squareInitialView {d : ℕ} {S : Type*} (ownerA ownerB : Fin d → Fin d → Fin d)
    (A B : Matrix (Fin d) (Fin d) S) : Fin d → SquareView d S :=
  ScheduledProtocol.sourceView (squareOwner ownerA ownerB) (squareValues A B)

theorem squareInitialView_locality {d : ℕ} {S : Type*}
    (ownerA ownerB : Fin d → Fin d → Fin d)
    (A A' B B' : Matrix (Fin d) (Fin d) S) (node : Fin d)
    (hA : ∀ i k, ownerA i k = node → A i k = A' i k)
    (hB : ∀ k j, ownerB k j = node → B k j = B' k j) :
    squareInitialView ownerA ownerB A B node = squareInitialView ownerA ownerB A' B' node := by
  apply ScheduledProtocol.sourceView_locality
  intro packet howner
  rcases packet with ⟨i, k⟩ | ⟨k, j⟩
  · exact hA i k howner
  · exact hB k j howner

/-- The cited square-multiplication prerequisite, including its genuine fixed
input/output distribution and legal local-state execution semantics. -/
structure SquarePrimitive (S : Type uS) [Semiring S] (d κin κout R : ℕ) where
  State : Type uState
  Payload : Type uPayload
  ownerA : Fin d → Fin d → Fin d
  ownerB : Fin d → Fin d → Fin d
  ownerOut : Fin d → Fin d → Fin d
  input_loadA : ∀ node, (Finset.univ.filter
    (fun p : Fin d × Fin d => ownerA p.1 p.2 = node)).card ≤ κin * d
  input_loadB : ∀ node, (Finset.univ.filter
    (fun p : Fin d × Fin d => ownerB p.1 p.2 = node)).card ≤ κin * d
  output_load : ∀ node, (Finset.univ.filter
    (fun p : Fin d × Fin d => ownerOut p.1 p.2 = node)).card ≤ κout * d
  program : Network.Program (Fin d) (SquareView d S) State Payload
    (Matrix (Fin d) (Fin d) S) R
  execute : ∀ A B : Matrix (Fin d) (Fin d) S,
    program.Execution (squareInitialView ownerA ownerB A B)
  correct : ∀ A B : Matrix (Fin d) (Fin d) S, ∀ node i j,
    ownerOut i j = node → (execute A B).output node i j = (A * B) i j

/-- The cited vector-aggregation prerequisite. Every node initially has its
own vector; the specified root obtains the coordinatewise sum. -/
structure VectorAggregationPrimitive (S : Type uS) [AddCommMonoid S]
    (m d R : ℕ) (root : Fin m) where
  State : Type uState
  Payload : Type uPayload
  program : Network.Program (Fin m) (Fin d → S) State Payload (Fin d → S) R
  execute : ∀ values : Fin m → Fin d → S, program.Execution values
  correct : ∀ (values : Fin m → Fin d → S) (j : Fin d),
    (execute values).output root j = ∑ g, values g j

end RectangularMM.DNDUpperBound
