module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
# Algebraic identities used by the rectangular algorithms

These are identities over arbitrary semirings. They do not assert that inputs
can be routed to their owners in a given number of communication rounds.
Product index types make every block boundary explicit, avoiding implicit
divisibility and padding assumptions.
-/

open scoped BigOperators

namespace RectangularMM

variable {S I J K P Q R U : Type*} [Semiring S]

/-- A one-hot column selector. Each output column copies one input column. -/
def selector [DecidableEq K] (c : J → K) : Matrix K J S :=
  fun k j => if k = c j then 1 else 0

/-- The selector gadget in the proof after Lemma 9. -/
theorem mul_selector [Fintype K] [DecidableEq K]
    (A : Matrix I K S) (c : J → K) (i : I) (j : J) :
    (A * selector (S := S) c) i j = A i (c j) := by
  simp [Matrix.mul_apply, selector, mul_ite]

/-- Computing an output block from its row and column slices (Theorem 6). -/
theorem output_block_mul [Fintype K]
    (A : Matrix (P × I) K S) (B : Matrix K (Q × J) S)
    (p : P) (q : Q) (i : I) (j : J) :
    (A * B) (p, i) (q, j) =
      (Matrix.of (fun i k => A (p, i) k) *
        Matrix.of (fun k j => B k (q, j))) i j := rfl

/-- Splitting the contracted dimension and summing partial products
    (the algebraic content of Theorem 19, also used in Lemma 16). -/
theorem inner_block_mul [Fintype Q] [Fintype K]
    (A : Matrix I (Q × K) S) (B : Matrix (Q × K) J S) (i : I) (j : J) :
    (A * B) i j = ∑ q : Q,
      (Matrix.of (fun i k => A i (q, k)) *
        Matrix.of (fun k j => B (q, k) j)) i j := by
  simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]

/-- Left factor for the rectangular packing in Lemma 16. -/
def packedLeft (A : Matrix (P × U) (Q × K) S) :
    Matrix ((P × Q × R) × U) K S :=
  fun x k => A (x.1.1, x.2) (x.1.2.1, k)

/-- Right factor for the rectangular packing in Lemma 16. -/
def packedRight (B : Matrix (Q × K) (R × J) S) :
    Matrix K ((P × Q × R) × J) S :=
  fun k x => B (x.1.2.1, k) (x.1.2.2, x.2)

/-- A diagonal block of the rectangular product is the chosen partial product.
    This statement makes no assumption about which machine receives it. -/
theorem packed_diagonal [Fintype K]
    (A : Matrix (P × U) (Q × K) S) (B : Matrix (Q × K) (R × J) S)
    (p : P) (q : Q) (r : R) (u : U) (j : J) :
    (packedLeft (R := R) A * packedRight (P := P) B)
        ((p, q, r), u) ((p, q, r), j) =
      ∑ k : K, A (p, u) (q, k) * B (q, k) (r, j) := rfl

/-- Summing the packed diagonal blocks reconstructs the square product. -/
theorem packed_reconstruction [Fintype Q] [Fintype K]
    (A : Matrix (P × U) (Q × K) S) (B : Matrix (Q × K) (R × J) S)
    (p : P) (r : R) (u : U) (j : J) :
    (A * B) (p, u) (r, j) = ∑ q : Q,
      (packedLeft (R := R) A * packedRight (P := P) B)
        ((p, q, r), u) ((p, q, r), j) := by
  simp only [Matrix.mul_apply, packedLeft, packedRight, Fintype.sum_prod_type]

end RectangularMM
