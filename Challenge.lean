module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Init.Data.Nat.Sqrt.Lemmas

@[expose] public section

/-! Source: paper/paper.pdf, SHA256 e73063d0f84ba98de50d7c4f8aaf99bba05c9ba9e8986f79b23354bf41cf5c6e.
Concrete operational model and explicit cited prerequisites; only theorem proofs
are intentionally omitted here. See docs/coverage.md for source correspondence. -/

open scoped BigOperators
open Filter Asymptotics
universe u v uS uView uState uPayload

namespace RectangularMM.Communication

abbrev Observation (Node Payload : Type*) := Option (Node × Payload)

abbrev Transcript (Node Payload : Type*) (rounds : ℕ) :=
  Fin rounds → Observation Node Payload

end RectangularMM.Communication

namespace RectangularMM.CanonicalDND

variable {Node Payload : Type*}

structure LegalRound (Node Payload : Type*) where
  outgoing : Node → Option (Node × Payload)
  incoming : Node → Option (Node × Payload)
  delivered : ∀ sender receiver payload,
    outgoing sender = some (receiver, payload) ↔
      incoming receiver = some (sender, payload)

end RectangularMM.CanonicalDND

namespace RectangularMM.Network

open RectangularMM.Communication

structure Program (Node View State Payload Output : Type*) (rounds : ℕ) where
  init : Node → View → State
  send : Fin rounds → Node → State → Option (Node × Payload)
  step : Fin rounds → Node → State → Observation Node Payload → State
  finish : Node → State → Output

end RectangularMM.Network

namespace RectangularMM.Network.Program

variable {Node View State Payload Output : Type*} {rounds : ℕ}

structure Execution (program : Program Node View State Payload Output rounds)
    (views : Node → View) where
  state : Fin (rounds + 1) → Node → State
  traffic : Fin rounds → CanonicalDND.LegalRound Node Payload
  initial : ∀ node, state 0 node = program.init node (views node)
  outgoing : ∀ time node,
    (traffic time).outgoing node = program.send time node (state time.castSucc node)
  noSelfSend : ∀ time node payload,
    (traffic time).outgoing node ≠ some (node, payload)
  transition : ∀ time node,
    state time.succ node =
      program.step time node (state time.castSucc node) ((traffic time).incoming node)

end RectangularMM.Network.Program

namespace RectangularMM.Network.Program.Execution

variable {Node View State Payload Output : Type*} {rounds : ℕ}
variable {program : Program Node View State Payload Output rounds} {views : Node → View}

def output (execution : program.Execution views) (node : Node) : Output :=
  program.finish node (execution.state (Fin.last rounds) node)

end RectangularMM.Network.Program.Execution

namespace RectangularMM

structure MatrixAlgorithm (n rows inner cols : ℕ) (S : Type uS) [Semiring S]
    (ownerA : Fin rows → Fin inner → Fin n) (ownerB : Fin inner → Fin cols → Fin n) where
  View : Type uView
  State : Type uState
  Payload : Type uPayload
  payloadFinite : Fintype Payload
  rounds : ℕ
  ownerOut : Fin rows → Fin cols → Fin n
  initialView : Matrix (Fin rows) (Fin inner) S → Matrix (Fin inner) (Fin cols) S → Fin n → View
  locality : ∀ A A' B B' node,
    (∀ i k, ownerA i k = node → A i k = A' i k) →
    (∀ k j, ownerB k j = node → B k j = B' k j) →
    initialView A B node = initialView A' B' node
  program : Network.Program (Fin n) View State Payload (Matrix (Fin rows) (Fin cols) S) rounds
  execute : ∀ A B, program.Execution (initialView A B)
  correct : ∀ A B node i j, ownerOut i j = node →
    (execute A B).output node i j = (A * B) i j

end RectangularMM

namespace RectangularMM.MatrixAlgorithm

variable {n rows inner cols : ℕ} {S : Type uS} [Semiring S]
variable {ownerA : Fin rows → Fin inner → Fin n} {ownerB : Fin inner → Fin cols → Fin n}

def WordBound (algorithm : MatrixAlgorithm n rows inner cols S ownerA ownerB) (exponent : ℕ) : Prop :=
  @Fintype.card algorithm.Payload algorithm.payloadFinite ≤ n ^ exponent

def OutputBound (algorithm : MatrixAlgorithm n rows inner cols S ownerA ownerB) (load : ℕ) : Prop :=
  ∀ node, (Finset.univ.filter (fun ij : Fin rows × Fin cols =>
    algorithm.ownerOut ij.1 ij.2 = node)).card ≤ load

end RectangularMM.MatrixAlgorithm

namespace RectangularMM.ScheduledProtocol

variable {Packet Node Value : Type*} [Fintype Packet]

abbrev Lookup (Packet Value : Type*) := Packet → Option Value

abbrev State (Packet Value : Type*) := Lookup Packet Value × Lookup Packet Value

def sourceView [DecidableEq Node] (source : Packet → Node) (value : Packet → Value)
    (node : Node) : Lookup Packet Value :=
  fun p => if source p = node then some (value p) else none

end RectangularMM.ScheduledProtocol

namespace RectangularMM.BlockPadding

def blockCount (n d : ℕ) : ℕ := (n - 1) / d + 1

end RectangularMM.BlockPadding

namespace RectangularMM.DNDUpperLayout

abbrev count (n d : ℕ) := BlockPadding.blockCount n d

abbrev SquarePacket (d : ℕ) := (Fin d × Fin d) ⊕ (Fin d × Fin d)

def squareOwner {d : ℕ} (ownerA ownerB : Fin d → Fin d → Fin d) : SquarePacket d → Fin d :=
  Sum.elim (fun p => ownerA p.1 p.2) (fun p => ownerB p.1 p.2)

theorem count_pos (n d : ℕ) : 0 < count n d := by
  sorry

def rootGroup (n d : ℕ) : Fin (count n d) := ⟨0, count_pos n d⟩

end RectangularMM.DNDUpperLayout

namespace RectangularMM.DNDUpperBound

open DNDUpperLayout

abbrev SquareView (d : ℕ) (S : Type*) := ScheduledProtocol.Lookup (SquarePacket d) S

def squareValues {d : ℕ} {S : Type*} (A B : Matrix (Fin d) (Fin d) S) : SquarePacket d → S :=
  Sum.elim (fun p => A p.1 p.2) (fun p => B p.1 p.2)

def squareInitialView {d : ℕ} {S : Type*} (ownerA ownerB : Fin d → Fin d → Fin d)
    (A B : Matrix (Fin d) (Fin d) S) : Fin d → SquareView d S :=
  ScheduledProtocol.sourceView (squareOwner ownerA ownerB) (squareValues A B)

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

structure VectorAggregationPrimitive (S : Type uS) [AddCommMonoid S]
    (m d R : ℕ) (root : Fin m) where
  State : Type uState
  Payload : Type uPayload
  program : Network.Program (Fin m) (Fin d → S) State Payload (Fin d → S) R
  execute : ∀ values : Fin m → Fin d → S, program.Execution values
  correct : ∀ (values : Fin m → Fin d → S) (j : Fin d),
    (execute values).output root j = ∑ g, values g j

end RectangularMM.DNDUpperBound

namespace RectangularMM.DNDUpperBound

def inputDegree (d κ κin : ℕ) : ℕ := (2 * κ + 4 * κin) * d

def rowDegree (d κout : ℕ) : ℕ := (2 * κout + 2) * d

def rounds (d κ κin κout R_sq R_agg : ℕ) : ℕ :=
  2 * inputDegree d κ κin + (R_sq * 4 + (2 * rowDegree d κout + R_agg * 4))

end RectangularMM.DNDUpperBound

namespace RectangularMM.SortingProtocol

structure Layer (m : ℕ) where
  partner : Equiv.Perm (Fin m)
  involutive : Function.Involutive partner

end RectangularMM.SortingProtocol

namespace RectangularMM.SortingProtocol.Layer

variable {m : ℕ}

def low (layer : Layer m) (i : Fin m) := min i (layer.partner i)

def high (layer : Layer m) (i : Fin m) := max i (layer.partner i)

def swapAt {Word Key : Type*} [LinearOrder Key]
    (layer : Layer m) (key : Word → Key) (input : Fin m → Word) (i : Fin m) : Prop :=
  key (input (layer.high i)) < key (input (layer.low i))

end RectangularMM.SortingProtocol.Layer

namespace RectangularMM.SortingProtocol.Layer
instance {m : ℕ} {Word Key : Type*} [LinearOrder Key]
    (layer : Layer m) (key : Word → Key) (input : Fin m → Word) (i : Fin m) :
    Decidable (layer.swapAt key input i) :=
  inferInstanceAs (Decidable (key (input (layer.high i)) < key (input (layer.low i))))
end RectangularMM.SortingProtocol.Layer

namespace RectangularMM.SortingProtocol.Layer

variable {m : ℕ}

def exchange {Word Key : Type*} [LinearOrder Key]
    (layer : Layer m) (key : Word → Key) (input : Fin m → Word) (i : Fin m) : Fin m :=
  if layer.swapAt key input i then layer.partner i else i

def evaluate {Word Key : Type*} [LinearOrder Key]
    (layer : Layer m) (key : Word → Key) (input : Fin m → Word) (i : Fin m) : Word :=
  input (layer.exchange key input i)

end RectangularMM.SortingProtocol.Layer

namespace RectangularMM.OnlineRouting

def blockOwner {n b : ℕ} (hb : 0 < b) (r : Fin (n * b)) : Fin n :=
  ⟨r.val / b, (Nat.div_lt_iff_lt_mul hb).mpr r.isLt⟩

def deliveryTime {n b : ℕ} (hb : 0 < b) (r : Fin (n * b)) : Fin b :=
  ⟨r.val % b, Nat.mod_lt _ hb⟩

end RectangularMM.OnlineRouting

namespace RectangularMM.SortingProtocol
def evaluate {m : ℕ} {Word Key : Type*} [LinearOrder Key]
    (key : Word → Key) : List (Layer m) → (Fin m → Word) → (Fin m → Word)
  | [], input => input
  | layer :: rest, input => evaluate key rest (layer.evaluate key input)

def Sorts {m : ℕ} {Word Key : Type*} [LinearOrder Key]
    (key : Word → Key) (layers : List (Layer m)) : Prop :=
  ∀ input : Fin m → Word, Monotone (fun i => key (evaluate key layers input i))

end RectangularMM.SortingProtocol

namespace RectangularMM.NDNReduction

abbrev RawView (n d : ℕ) (S : Type*) :=
  (Fin n × Fin d → Option S) × (Fin d × Fin n → Option S)

def rawView {n d : ℕ} {S : Type*}
    (ownerA : Fin n → Fin d → Fin n) (ownerB : Fin d → Fin n → Fin n)
    (A : Matrix (Fin n) (Fin d) S) (B : Matrix (Fin d) (Fin n) S)
    (node : Fin n) : RawView n d S :=
  (fun ik => if ownerA ik.1 ik.2 = node then some (A ik.1 ik.2) else none,
   fun kj => if ownerB kj.1 kj.2 = node then some (B kj.1 kj.2) else none)

def knownA {n d : ℕ} (ownerA : Fin n → Fin d → Fin n) (node : Fin n) :
    Finset (Fin n × Fin d) := Finset.univ.filter (fun ik => ownerA ik.1 ik.2 = node)

def knownB {n d : ℕ} (ownerB : Fin d → Fin n → Fin n) (node : Fin n) :
    Finset (Fin d × Fin n) := Finset.univ.filter (fun kj => ownerB kj.1 kj.2 = node)

structure Oracle (n d time κ : ℕ) (S State Payload : Type*) [Semiring S] where
  ownerA : Fin n → Fin d → Fin n
  ownerB : Fin d → Fin n → Fin n
  ownerC : Fin n → Fin n → Fin n
  inputA_bound : ∀ node, (knownA ownerA node).card ≤ κ * d
  inputB_bound : ∀ node, (knownB ownerB node).card ≤ κ * d
  output_bound : ∀ node,
    (Finset.univ.filter (fun ij : Fin n × Fin n => ownerC ij.1 ij.2 = node)).card ≤ κ * n
  program : Network.Program (Fin n) (RawView n d S) State Payload
    (Matrix (Fin n) (Fin n) S) time
  execute : ∀ A : Matrix (Fin n) (Fin d) S, ∀ B : Matrix (Fin d) (Fin n) S,
    program.Execution (rawView ownerA ownerB A B)
  correct : ∀ A B node i j, ownerC i j = node →
    (execute A B).output node i j = (A * B) i j

end RectangularMM.NDNReduction

namespace RectangularMM.DNDReduction

abbrev RawView (n d : ℕ) (S : Type*) :=
  (Fin d × Fin n → Option S) × (Fin n × Fin d → Option S)

def rawView {n d : ℕ} {S : Type*}
    (ownerA : Fin d → Fin n → Fin n) (ownerB : Fin n → Fin d → Fin n)
    (A : Matrix (Fin d) (Fin n) S) (B : Matrix (Fin n) (Fin d) S)
    (node : Fin n) : RawView n d S :=
  (fun ik => if ownerA ik.1 ik.2 = node then some (A ik.1 ik.2) else none,
   fun kj => if ownerB kj.1 kj.2 = node then some (B kj.1 kj.2) else none)

def knownA {n d : ℕ} (ownerA : Fin d → Fin n → Fin n) (node : Fin n) :
    Finset (Fin d × Fin n) := Finset.univ.filter (fun ik => ownerA ik.1 ik.2 = node)

def knownB {n d : ℕ} (ownerB : Fin n → Fin d → Fin n) (node : Fin n) :
    Finset (Fin n × Fin d) := Finset.univ.filter (fun kj => ownerB kj.1 kj.2 = node)

structure Oracle (n d time κ : ℕ) (S State Payload : Type*) [Semiring S] where
  ownerA : Fin d → Fin n → Fin n
  ownerB : Fin n → Fin d → Fin n
  ownerC : Fin d → Fin d → Fin n
  inputA_bound : ∀ node, (knownA ownerA node).card ≤ κ * d
  inputB_bound : ∀ node, (knownB ownerB node).card ≤ κ * d
  program : Network.Program (Fin n) (RawView n d S) State Payload
    (Matrix (Fin d) (Fin d) S) time
  execute : ∀ A : Matrix (Fin d) (Fin n) S, ∀ B : Matrix (Fin n) (Fin d) S,
    program.Execution (rawView ownerA ownerB A B)
  correct : ∀ A B node i j, ownerC i j = node →
    (execute A B).output node i j = (A * B) i j

end RectangularMM.DNDReduction

namespace RectangularMM.CubeRounding

def feasible (n d : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter (fun t => 1 ≤ t ∧ t ^ 3 * d ≤ n)

def blocks (n d : ℕ) : ℕ :=
  if h : (feasible n d).Nonempty then (feasible n d).max' h else 0

def side (n d : ℕ) : ℕ := blocks n d * d

def slots (n d : ℕ) : ℕ := BlockPadding.blockCount n (side n d)

end RectangularMM.CubeRounding

namespace RectangularMM

structure NDNAlgorithmInstance (n d rounds κ a b C : ℕ) (S : Type u)
    [Semiring S] [Fintype S] where
  ownerA : Fin n → Fin d → Fin n
  ownerB : Fin d → Fin n → Fin n
  algorithm : MatrixAlgorithm.{u,u,u,u} n n d n S ownerA ownerB
  inputA_bound : ∀ node, (Finset.univ.filter
    (fun ik : Fin n × Fin d => ownerA ik.1 ik.2 = node)).card ≤ κ * d
  inputB_bound : ∀ node, (Finset.univ.filter
    (fun kj : Fin d × Fin n => ownerB kj.1 kj.2 = node)).card ≤ κ * d
  rounds_eq : algorithm.rounds = rounds
  alphabet_bound : n ^ a ≤ Fintype.card S ^ b
  word_bound : algorithm.WordBound C

structure DNDAlgorithmInstance (n d rounds κ a b C : ℕ) (S : Type u)
    [Semiring S] [Fintype S] where
  ownerA : Fin d → Fin n → Fin n
  ownerB : Fin n → Fin d → Fin n
  algorithm : MatrixAlgorithm.{u,u,u,u} n d n d S ownerA ownerB
  inputA_bound : ∀ node, (Finset.univ.filter
    (fun ik : Fin d × Fin n => ownerA ik.1 ik.2 = node)).card ≤ κ * d
  inputB_bound : ∀ node, (Finset.univ.filter
    (fun kj : Fin n × Fin d => ownerB kj.1 kj.2 = node)).card ≤ κ * d
  rounds_eq : algorithm.rounds = rounds
  alphabet_bound : n ^ a ≤ Fintype.card S ^ b
  word_bound : algorithm.WordBound C

end RectangularMM

namespace RectangularMM.ConditionalBounds

abbrev SquareMatrix (n : ℕ) (S : Type*) := Matrix (Fin n) (Fin n) S

def BalancedOwner (n κ : ℕ) (owner : Fin n → Fin n → Fin n) : Prop :=
  ∀ node, (Finset.univ.filter (fun ij : Fin n × Fin n => owner ij.1 ij.2 = node)).card ≤ κ * n

def LocalSquareView {n : ℕ} {S View : Type*}
    (ownerA ownerB : Fin n → Fin n → Fin n)
    (view : SquareMatrix n S → SquareMatrix n S → Fin n → View) : Prop :=
  ∀ node A A' B B',
    (∀ i k, ownerA i k = node → A i k = A' i k) →
    (∀ k j, ownerB k j = node → B k j = B' k j) →
    view A B node = view A' B' node

def SquareHardness (n : ℕ) (S : Type u) [Semiring S]
    (wordExponent κinput κoutput : ℕ) (lower : ℝ) : Prop :=
  ∀ (View State Payload : Type u) [Fintype Payload] (rounds : ℕ)
    (ownerA ownerB ownerC : Fin n → Fin n → Fin n),
    BalancedOwner n κinput ownerA →
    BalancedOwner n κinput ownerB →
    BalancedOwner n κoutput ownerC →
    ∀ (view : SquareMatrix n S → SquareMatrix n S → Fin n → View),
      LocalSquareView ownerA ownerB view →
      ∀ (program : Network.Program (Fin n) View State Payload (SquareMatrix n S) rounds),
        Fintype.card Payload ≤ n ^ wordExponent →
        (∀ A B, ∃ run : program.Execution (view A B),
          ∀ node i j, ownerC i j = node → run.output node i j = (A * B) i j) →
        lower ≤ (rounds : ℝ)

structure SquareProgram (n : ℕ) (S : Type u) [Semiring S]
    (wordExponent κinput κoutput : ℕ) where
  View : Type u
  State : Type u
  Payload : Type u
  payloadFinite : Fintype Payload
  time : ℕ
  ownerA : Fin n → Fin n → Fin n
  ownerB : Fin n → Fin n → Fin n
  ownerC : Fin n → Fin n → Fin n
  inputA_bound : BalancedOwner n κinput ownerA
  inputB_bound : BalancedOwner n κinput ownerB
  output_bound : BalancedOwner n κoutput ownerC
  view : SquareMatrix n S → SquareMatrix n S → Fin n → View
  locality : LocalSquareView ownerA ownerB view
  program : Network.Program (Fin n) View State Payload (SquareMatrix n S) time
  word_bound : @Fintype.card Payload payloadFinite ≤ n ^ wordExponent
  correct : ∀ A B, ∃ run : program.Execution (view A B),
    ∀ node i j, ownerC i j = node → run.output node i j = (A * B) i j

structure DNDInstance (n d time κ a b C e : ℕ) (S State Payload : Type u)
    [Semiring S] [Fintype S] [Fintype Payload] where
  oracle : DNDReduction.Oracle n d time κ S State Payload
  n_gt_one : 1 < n
  d_pos : 0 < d
  d_le_n : d ≤ n
  large : 8 * κ * κ ≤ n
  alphabet_lower : n ^ a ≤ Fintype.card S ^ b
  alphabet_upper : Fintype.card S ≤ n ^ e
  observation_bound : 1 + n * Fintype.card Payload ≤ n ^ C

end RectangularMM.ConditionalBounds

namespace RectangularMM.ConditionalBounds

def SquareFamily (S : ℕ → Type u) [∀ n, Semiring (S n)]
    (wordExponent κinput κoutput : ℕ) (time : ℕ → ℕ) : Prop :=
  ∀ᶠ n in atTop, ∃ code : SquareProgram n (S n) wordExponent κinput κoutput,
    code.time = time n

def SquareNoPolynomialSaving (S : ℕ → Type u) [∀ n, Semiring (S n)]
    (wordExponent κinput κoutput : ℕ) (p : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ¬ ∃ squareTime : ℕ → ℕ,
      SquareFamily S wordExponent κinput κoutput squareTime ∧
      (fun n => (squareTime n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (p - ε))

end RectangularMM.ConditionalBounds

namespace RectangularMM.CommunicationBits

open Communication

theorem bit_count_round_bound {n bitLength C w rounds : ℕ} {Payload : Type*}
    [Fintype Payload] (hn : 2 ≤ n) (hw : w ≤ C * (Nat.log 2 n + 1))
    (hPayload : Fintype.card Payload ≤ 2 ^ (w + 1))
    (encode : (Fin bitLength → Fin 2) → Transcript (Fin n) Payload rounds)
    (decode : Transcript (Fin n) Payload rounds → (Fin bitLength → Fin 2))
    (correct : ∀ x, decode (encode x) = x) :
    bitLength ≤ ((2 * C + 4) * Nat.log 2 n) * rounds := by
  sorry

end RectangularMM.CommunicationBits

namespace RectangularMM

theorem distinct_neighbor_coloring {L R : Type*} [Fintype L] [Fintype R]
    [DecidableEq R] (d : ℕ) (hd : 0 < d) (neighbors : L → Finset R)
    (hdegree : ∀ v, (neighbors v).card ≤ d) :
    ∃ c : R → Fin d,
      (∑ v, (neighbors v).card) ≤ 2 * ∑ v, ((neighbors v).image c).card := by
  sorry

end RectangularMM

namespace RectangularMM.LabelFreeRouting

open ScheduledProtocol Communication
variable {Packet Node Value : Type*} [Fintype Packet] [DecidableEq Packet] [DecidableEq Node]

theorem exists_routing_program
    (source destination : Packet → Node) (D : ℕ)
    (hout : ∀ node, (Finset.univ.filter (fun packet => source packet = node)).card ≤ D)
    (hin : ∀ node, (Finset.univ.filter (fun packet => destination packet = node)).card ≤ D) :
    ∃ code : Network.Program Node (Lookup Packet Value) (State Packet Value)
        Value (Lookup Packet Value) (2 * D),
      ∀ value : Packet → Value,
        ∃ run : code.Execution (sourceView source value),
          ∀ node packet, run.output node packet =
            if destination packet = node then some (value packet) else none := by
  sorry

end RectangularMM.LabelFreeRouting

namespace RectangularMM

theorem ndn_algorithm_family_lower_bound
    {S : ℕ → Type u} [∀ n, Semiring (S n)] [∀ n, Fintype (S n)]
    (d rounds : ℕ → ℕ) (κ a b C : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hd : ∀ᶠ n in atTop, 0 < d n ∧ d n ≤ n)
    (hinstances : ∀ᶠ n in atTop,
      Nonempty (NDNAlgorithmInstance n (d n) (rounds n) κ a b C (S n))) :
    Asymptotics.IsBigO atTop
      (fun n : ℕ => min ((d n : ℝ) * Real.sqrt (n : ℝ)) (n : ℝ))
      (fun n => (rounds n : ℝ)) := by
  sorry

theorem dnd_algorithm_family_lower_bound
    {S : ℕ → Type u} [∀ n, Semiring (S n)] [∀ n, Fintype (S n)]
    (d rounds : ℕ → ℕ) (κ a b C : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hd : ∀ᶠ n in atTop, 0 < d n ∧ d n ≤ n)
    (hinstances : ∀ᶠ n in atTop,
      Nonempty (DNDAlgorithmInstance n (d n) (rounds n) κ a b C (S n))) :
    Asymptotics.IsBigO atTop
      (fun n : ℕ => (d n : ℝ) ^ 2 / (n : ℝ))
      (fun n => (rounds n : ℝ)) := by
  sorry

theorem square_algorithm_family_lower_bound
    {S : ℕ → Type u} [∀ n, Semiring (S n)] [∀ n, Fintype (S n)]
    (rounds : ℕ → ℕ) (κ a b C : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hinstances : ∀ᶠ n in atTop,
      Nonempty (NDNAlgorithmInstance n n (rounds n) κ a b C (S n))) :
    Asymptotics.IsBigO atTop (fun n : ℕ => (n : ℝ))
      (fun n => (rounds n : ℝ)) := by
  sorry

end RectangularMM

namespace RectangularMM

theorem ndn_block_algorithm_exists {n d κ e : ℕ} {S : Type uS} [Semiring S] [Fintype S]
    (hn : 1 < n) (hd : d ≤ n) (halphabet : Fintype.card S ≤ n ^ e)
    (ownerA : Fin n → Fin d → Fin n) (ownerB : Fin d → Fin n → Fin n)
    (hA : ∀ node, (Finset.univ.filter
      (fun ik : Fin n × Fin d => ownerA ik.1 ik.2 = node)).card ≤ κ * d)
    (hB : ∀ node, (Finset.univ.filter
      (fun kj : Fin d × Fin n => ownerB kj.1 kj.2 = node)).card ≤ κ * d) :
    ∃ algorithm : MatrixAlgorithm.{uS,uS,uS,uS} n n d n S ownerA ownerB,
      algorithm.WordBound (e + 5) ∧ algorithm.OutputBound (16 * n) ∧
      (algorithm.rounds : ℝ) ≤ ((8 * κ + 32 : ℕ) : ℝ) * (d : ℝ) * Real.sqrt (n : ℝ) := by
  sorry

end RectangularMM

namespace RectangularMM.MainUpperBounds

noncomputable def blockProfile (n d : ℕ) : ℝ := (d : ℝ) * Real.sqrt (n : ℝ)

noncomputable def inheritedProfile (n d : ℕ) : ℝ :=
  (n : ℝ) + (d : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ)

noncomputable def semiringProfile (n d : ℕ) : ℝ :=
  min (blockProfile n d) (inheritedProfile n d)

noncomputable def fieldProfile (n d : ℕ) (p : ℝ) : ℝ :=
  min (semiringProfile n d) ((n : ℝ) ^ p)

noncomputable def blockConstant (κ : ℕ) : ℝ := ((8 * κ + 32 : ℕ) : ℝ)

noncomputable def inheritedConstant (κ κold : ℕ) (K : ℝ) : ℝ :=
  4 * ((κ : ℝ) + (κold : ℝ)) + K

noncomputable def semiringConstant (κ κold : ℕ) (K : ℝ) : ℝ :=
  max (blockConstant κ) (inheritedConstant κ κold K)

section NDN

variable {n d κ κold κout c eOld : ℕ} {S : Type u} [Semiring S] [Fintype S]
    (hn : 1 < n) (hdn : d ≤ n) (hS : Fintype.card S ≤ n ^ c)
    (ownerA : Fin n → Fin d → Fin n) (ownerB : Fin d → Fin n → Fin n)
    (hA : ∀ node, (Finset.univ.filter
      (fun p : Fin n × Fin d => ownerA p.1 p.2 = node)).card ≤ κ * d)
    (hB : ∀ node, (Finset.univ.filter
      (fun p : Fin d × Fin n => ownerB p.1 p.2 = node)).card ≤ κ * d)
    {oldA : Fin n → Fin d → Fin n} {oldB : Fin d → Fin n → Fin n}
    (inherited : MatrixAlgorithm.{u,u,u,u} n n d n S oldA oldB)
    (holdA : ∀ node, (Finset.univ.filter
      (fun p : Fin n × Fin d => oldA p.1 p.2 = node)).card ≤ κold * d)
    (holdB : ∀ node, (Finset.univ.filter
      (fun p : Fin d × Fin n => oldB p.1 p.2 = node)).card ≤ κold * d)
    (hword : inherited.WordBound eOld) (hout : inherited.OutputBound (κout * n))
    (K : ℝ) (htime : (inherited.rounds : ℝ) ≤ K * inheritedProfile n d)

include hn hdn hS hA hB inherited holdA holdB hword hout htime

theorem ndn_semiring_algorithm_exists :
    ∃ algorithm : MatrixAlgorithm.{u,u,u,u} n n d n S ownerA ownerB,
      algorithm.WordBound (c + eOld + 5) ∧ algorithm.OutputBound ((16 + κout) * n) ∧
      (algorithm.rounds : ℝ) ≤ semiringConstant κ κold K * semiringProfile n d := by
  sorry

theorem ndn_three_branch_algorithm_exists {κsqin κsqout R cq : ℕ}
    (square : DNDUpperBound.SquarePrimitive.{u,u,u} S n κsqin κsqout R)
    [Fintype square.Payload] (hQ : Fintype.card square.Payload ≤ n ^ cq)
    (p : ℝ) (hp : 1 ≤ p) (Ksq : ℝ) (hSq : (R : ℝ) ≤ Ksq * (n : ℝ) ^ p) :
    ∃ algorithm : MatrixAlgorithm.{u,u,u,u} n n d n S ownerA ownerB,
      algorithm.WordBound (c + eOld + cq + 6) ∧
      algorithm.OutputBound ((16 + κout + κsqout) * n) ∧
      (algorithm.rounds : ℝ) ≤
        max (semiringConstant κ κold K) (4 * ((κ : ℝ) + (κsqin : ℝ)) + Ksq) *
          fieldProfile n d p := by
  sorry

end NDN
section DND
open DNDUpperLayout

theorem dnd_algorithm_exists {n d κ κin κout Rsq Ragg c cq ca : ℕ}
    {S : Type u} [Semiring S] [Fintype S]
    (hn : 1 < n) (hd : 0 < d) (hdn : d ≤ n)
    (square : DNDUpperBound.SquarePrimitive.{u,u,u} S d κin κout Rsq)
    (aggregation : DNDUpperBound.VectorAggregationPrimitive.{u,u,u}
      S (count n d) d Ragg (rootGroup n d))
    [Fintype square.Payload] [Fintype aggregation.Payload]
    (hS : Fintype.card S ≤ n ^ c) (hQ : Fintype.card square.Payload ≤ n ^ cq)
    (hAgg : Fintype.card aggregation.Payload ≤ n ^ ca)
    (ownerA : Fin d → Fin n → Fin n) (ownerB : Fin n → Fin d → Fin n)
    (hA : ∀ node, (Finset.univ.filter
      (fun p : Fin d × Fin n => ownerA p.1 p.2 = node)).card ≤ κ * d)
    (hB : ∀ node, (Finset.univ.filter
      (fun p : Fin n × Fin d => ownerB p.1 p.2 = node)).card ≤ κ * d)
    (p : ℝ) (hp : 1 ≤ p) (Csq Cagg : ℝ) (hCsq : 0 ≤ Csq) (hCagg : 0 ≤ Cagg)
    (hSq : (Rsq : ℝ) ≤ Csq * (d : ℝ) ^ p)
    (hAggregation : (Ragg : ℝ) ≤ Cagg * ((d : ℝ) + Real.log (n : ℝ))) :
    ∃ algorithm : MatrixAlgorithm.{u,u,u,u} n d n d S ownerA ownerB,
      algorithm.WordBound (c + cq + ca + 6) ∧ algorithm.OutputBound d ∧
      algorithm.rounds = DNDUpperBound.rounds d κ κin κout Rsq Ragg ∧
      (algorithm.rounds : ℝ) ≤
        (((4 * κ + 8 * κin + 4 * κout + 4 : ℕ) : ℝ) + 4 * Csq + 4 * Cagg) *
          ((d : ℝ) ^ p + Real.log (n : ℝ)) := by
  sorry

end DND
end RectangularMM.MainUpperBounds

namespace RectangularMM.ConditionalBounds

section Families

variable (S State Payload : ℕ → Type u)
variable [∀ n, Semiring (S n)] [∀ n, Fintype (S n)] [∀ n, Fintype (Payload n)]
variable (d time : ℕ → ℕ)
variable (κ κsquare κoutput a b C e : ℕ)
variable (hκsquare : 1 ≤ κsquare) (hκoutput : 1 ≤ κoutput) (ha : 0 < a) (hb : 0 < b)
include hκsquare hκoutput ha hb

theorem dnd_family_lower_bound (c p : ℝ) (hc : 0 < c)
    (havailable : ∀ᶠ n in atTop,
      Nonempty (DNDInstance n (d n) (time n) κ a b C e (S n) (State n) (Payload n)))
    (hhard : ∀ᶠ n in atTop,
      SquareHardness n (S n) (e + C + 5) κsquare κoutput (c * (n : ℝ) ^ p)) :
    (fun n => (d n : ℝ) ^ 2 / (n : ℝ) ^ (2 - p)) =O[atTop]
      (fun n => (time n : ℝ)) := by
  sorry

theorem dnd_family_saving (p ε : ℝ)
    (havailable : ∀ᶠ n in atTop,
      Nonempty (DNDInstance n (d n) (time n) κ a b C e (S n) (State n) (Payload n)))
    (hfast : (fun n => (time n : ℝ)) =O[atTop]
      (fun n => (d n : ℝ) ^ 2 / (n : ℝ) ^ (2 - p + ε))) :
    ∃ squareTime : ℕ → ℕ,
      SquareFamily S (e + C + 5) κsquare κoutput squareTime ∧
      (fun n => (squareTime n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (p - ε)) := by
  sorry

end Families

theorem dnd_no_polynomial_saving
    (S State Payload : ℕ → Type u)
    [∀ n, Semiring (S n)] [∀ n, Fintype (S n)] [∀ n, Fintype (Payload n)]
    (d time : ℕ → ℕ) (κ κsquare κoutput a b C e : ℕ)
    (hκsquare : 1 ≤ κsquare) (hκoutput : 1 ≤ κoutput) (ha : 0 < a) (hb : 0 < b)
    (p ε : ℝ) (hε : 0 < ε)
    (havailable : ∀ᶠ n in atTop,
      Nonempty (DNDInstance n (d n) (time n) κ a b C e (S n) (State n) (Payload n)))
    (hhard : SquareNoPolynomialSaving S (e + C + 5) κsquare κoutput p) :
    ¬ (fun n => (time n : ℝ)) =O[atTop]
      (fun n => (d n : ℝ) ^ 2 / (n : ℝ) ^ (2 - p + ε)) := by
  sorry

end RectangularMM.ConditionalBounds

namespace RectangularMM.LabelFreeSorting

theorem exists_word_program {n b : ℕ} {Word : Type u} {Key : Type v}
    [Fintype Word] [LinearOrder Key]
    (hb : 0 < b) (key : Word → Key) (layers : List (SortingProtocol.Layer (n * b)))
    (hkeys : SortingProtocol.Sorts (id : Key → Key) layers)
    (e : ℕ) (hword : Fintype.card Word ≤ n ^ e) :
    ∃ R : ℕ, ∃ State : Type u,
      ∃ code : Network.Program (Fin n) (Fin (n * b) → Option Word) State Word
          (Fin (n * b) → Option Word) R,
        R = (layers.length + 1) * (4 * b) ∧
        Fintype.card Word ≤ n ^ e ∧
        ∀ input : Fin (n * b) → Word,
          ∃ run : code.Execution (ScheduledProtocol.sourceView (OnlineRouting.blockOwner hb) input),
            ∃ perm : Equiv.Perm (Fin (n * b)),
              Monotone (fun i => key (input (perm i))) ∧
              ∀ node i, run.output node i =
                if OnlineRouting.blockOwner hb i = node then some (input (perm i)) else none := by
  sorry

end RectangularMM.LabelFreeSorting

namespace RectangularMM.PaperRouting

abbrev View (n b : ℕ) (Value : Type u) := Fin b → Option (Fin n × Value)

def flattened {n b : ℕ} {Value : Type u} (hb : 0 < b)
    (views : Fin n → View n b Value) (r : Fin (n * b)) : Option (Fin n × Value) :=
  views (OnlineRouting.blockOwner hb r) (OnlineRouting.deliveryTime hb r)

def destinationKey {n b : ℕ} {Value : Type u} (hb : 0 < b)
    (views : Fin n → View n b Value) (r : Fin (n * b)) : Fin (n + 1) :=
  match flattened hb views r with
  | none => Fin.last n
  | some record => record.1.castSucc

end RectangularMM.PaperRouting

namespace RectangularMM.MainRouting

theorem online_redistribution_exists {n b k c : ℕ} {Value : Type u} [Fintype Value]
    (hn : 2 ≤ n) (hb : 0 < b) (hbpoly : b ≤ n ^ k)
    (hvalues : Fintype.card Value ≤ n ^ c)
    (layers : List (SortingProtocol.Layer (n * b)))
    (hkeys : SortingProtocol.Sorts (id : Fin (n + 1) → Fin (n + 1)) layers) :
    ∃ R : ℕ, ∃ State : Type u, ∃ Payload : Type u, ∃ payloadFinite : Fintype Payload,
      ∃ code : Network.Program (Fin n) (PaperRouting.View n b Value) State Payload
          (Finset (Fin (n * b) × Value)) R,
        R = (layers.length + 1) * (4 * b) + b ∧
        @Fintype.card Payload payloadFinite ≤ n ^ (2 * k + c + 7) ∧
        ∀ views : Fin n → PaperRouting.View n b Value,
          (∀ node : Fin n, (Finset.univ.filter
            (fun r => PaperRouting.destinationKey hb views r = node.castSucc)).card ≤ b) →
          ∃ run : code.Execution views,
            (∀ node label value, (label, value) ∈ run.output node ↔
              PaperRouting.flattened hb views label = some (node, value)) ∧
            (∀ node, (run.output node).card = (Finset.univ.filter
              (fun r => PaperRouting.destinationKey hb views r = node.castSucc)).card) ∧
            (∀ node, (run.output node).card ≤ b) := by
  sorry

end RectangularMM.MainRouting

namespace RectangularMM.ConditionalBounds

structure NDNInstance (n d time κ a b C e : ℕ) (S State Payload : Type u)
    [Semiring S] [Fintype S] [Fintype Payload] where
  oracle : NDNReduction.Oracle n d time κ S State Payload
  n_gt_one : 1 < n
  d_pos : 0 < d
  d_le_n : d ≤ n
  large : (8 * κ) * (8 * κ) ≤ n
  side_ge_two : 2 ≤ CubeRounding.side n d
  alphabet_lower : n ^ a ≤ Fintype.card S ^ b
  alphabet_upper : Fintype.card S ≤ n ^ e
  observation_bound : 1 + n * Fintype.card Payload ≤ n ^ C

def ndnWordExponent (e C : ℕ) : ℕ := 6 * (2 * e + C + 15)

noncomputable abbrev ndnProfile (n d : ℕ) (p : ℝ) : ℝ :=
  (n : ℝ) ^ ((p - (2 : ℕ)) / (3 : ℕ)) * (d : ℝ) ^ ((2 : ℕ) * (p + 1) / (3 : ℕ))

end RectangularMM.ConditionalBounds

namespace RectangularMM.NDNReduction

def costConstant (κsquare κoracle a b C : ℕ) : ℕ :=
  (4 * κsquare + 4 * κoracle + 4 * a * κoracle + 2) * (32 * b * C) + 1 + 4 * b * C

end RectangularMM.NDNReduction

namespace RectangularMM.NDNCompression

theorem packed_algorithm_exists {n t d time κ : ℕ} {S State Payload : Type u}
    [Semiring S] [Fintype S] [Fintype Payload]
    (oracle : NDNReduction.Oracle n d time κ S State Payload)
    (hn : 1 < n) (hd : 0 < d) (hdn : d ≤ n) (ht : 0 < t)
    (hpack : t ^ 3 * d ≤ n) (hlarge : (8 * κ) * (8 * κ) ≤ n)
    (κsquare a b C e : ℕ) (ha : 0 < a) (hb : 0 < b)
    (halphabet : n ^ a ≤ Fintype.card S ^ b) (hscalar : Fintype.card S ≤ n ^ e)
    (hobservation : 1 + n * Fintype.card Payload ≤ n ^ C)
    (ownerA ownerB : Fin (t * d) → Fin (t * d) → Fin n)
    (hA : ∀ node, (Finset.univ.filter
      (fun ik : Fin (t * d) × Fin (t * d) => ownerA ik.1 ik.2 = node)).card ≤ κsquare * d)
    (hB : ∀ node, (Finset.univ.filter
      (fun kj : Fin (t * d) × Fin (t * d) => ownerB kj.1 kj.2 = node)).card ≤ κsquare * d) :
    ∃ algorithm : MatrixAlgorithm.{u,u,u,u} n (t * d) (t * d) (t * d) S ownerA ownerB,
      algorithm.WordBound (e + C + 4) ∧
      algorithm.OutputBound (BlockPadding.blockCount ((t * d) * (t * d)) n) ∧
      algorithm.rounds ≤ NDNReduction.costConstant κsquare κ a b C * time := by
  sorry

end RectangularMM.NDNCompression

namespace RectangularMM.ConditionalBounds

section Families

variable (S State Payload : ℕ → Type u)
variable [∀ n, Semiring (S n)] [∀ n, Fintype (S n)] [∀ n, Fintype (Payload n)]
variable (d time : ℕ → ℕ)
variable (κ κsquare κoutput a b C e D : ℕ)
variable (hκsquare : 1 ≤ κsquare) (hκoutput : 1 ≤ κoutput) (ha : 0 < a) (hb : 0 < b)
include hκsquare hκoutput ha hb

theorem ndn_family_lower_bound (c p : ℝ) (hc : 0 < c) (hp : 1 ≤ p) (hp' : p ≤ 2)
    (havailable : ∀ᶠ n in atTop,
      Nonempty (NDNInstance n (d n) (time n) κ a b C e (S n) (State n) (Payload n)))
    (layers : ∀ n, List (SortingProtocol.Layer
      (CubeRounding.side n (d n) * CubeRounding.slots n (d n))))
    (hkeys : ∀ᶠ n in atTop, SortingProtocol.Sorts
      (id : Fin (CubeRounding.side n (d n) + 1) → Fin (CubeRounding.side n (d n) + 1)) (layers n))
    (hdepth : ∀ᶠ n in atTop, ((layers n).length + 1 : ℝ) ≤ (D : ℝ) * Real.log (n : ℝ))
    (hhard : ∀ᶠ n in atTop,
      SquareHardness (CubeRounding.side n (d n)) (S n) (ndnWordExponent e C) κsquare κoutput
        (c * (CubeRounding.side n (d n) : ℝ) ^ p)) :
    (fun n => ndnProfile n (d n) p / Real.log (n : ℝ)) =O[atTop]
      (fun n => (time n : ℝ)) := by
  sorry

end Families

section NDNFamilies

variable (S State Payload : ℕ → Type u)
variable [∀ n, Semiring (S n)] [∀ n, Fintype (S n)] [∀ n, Fintype (Payload n)]
variable (d time : ℕ → ℕ) (κ κsquare κoutput a b C e D : ℕ)
variable (hκsquare : 1 ≤ κsquare) (hκoutput : 1 ≤ κoutput) (ha : 0 < a) (hb : 0 < b)
include hκsquare hκoutput ha hb

theorem ndn_family_saving_rounded_power (p ε α : ℝ)
    (hp : 1 ≤ p) (hp' : p ≤ 2) (hε : 0 < ε) (hα : 0 ≤ α)
    (havailable : ∀ᶠ n in atTop,
      Nonempty (NDNInstance n (d n) (time n) κ a b C e (S n) (State n) (Payload n)))
    (layers : ∀ n, List (SortingProtocol.Layer
      (CubeRounding.side n (d n) * CubeRounding.slots n (d n))))
    (hkeys : ∀ᶠ n in atTop, SortingProtocol.Sorts
      (id : Fin (CubeRounding.side n (d n) + 1) → Fin (CubeRounding.side n (d n) + 1)) (layers n))
    (hdepth : ∀ᶠ n in atTop, ((layers n).length + 1 : ℝ) ≤ (D : ℝ) * Real.log (n : ℝ))
    (hfast : (fun n => (time n : ℝ)) =O[atTop]
      (fun n => ndnProfile n (d n) p * (n : ℝ) ^ (-ε)))
    (hpower : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ α / 2 ≤ d n ∧ (d n : ℝ) ≤ 2 * (n : ℝ) ^ α) :
    ∃ index : ℕ → ℕ, Tendsto index atTop atTop ∧
      ∃ targetTime : ℕ → ℕ,
        SquareFamily (fun m => S (index m))
          (2 * (6 * e + ndnWordExponent e C + 4)) κsquare κoutput targetTime ∧
        (fun m => (targetTime m : ℝ)) =O[atTop]
          (fun m : ℕ => (m : ℝ) ^ (p - ε / 2)) ∧
        ∀ᶠ m in atTop,
          m ^ a ≤ Fintype.card (S (index m)) ^ b ∧
            Fintype.card (S (index m)) ≤ m ^ (12 * e) := by
  sorry

end NDNFamilies

end RectangularMM.ConditionalBounds

namespace RectangularMM.ModelSignatures

def CanonicalDND_LegalRound_constructor := @RectangularMM.CanonicalDND.LegalRound.mk
def Network_Program_constructor := @RectangularMM.Network.Program.mk
def Network_Program_Execution_constructor := @RectangularMM.Network.Program.Execution.mk
def MatrixAlgorithm_constructor := @RectangularMM.MatrixAlgorithm.mk
def NDNAlgorithmInstance_constructor := @RectangularMM.NDNAlgorithmInstance.mk
def DNDAlgorithmInstance_constructor := @RectangularMM.DNDAlgorithmInstance.mk
def DNDUpperBound_SquarePrimitive_constructor := @RectangularMM.DNDUpperBound.SquarePrimitive.mk
def DNDUpperBound_VectorAggregationPrimitive_constructor := @RectangularMM.DNDUpperBound.VectorAggregationPrimitive.mk
def SortingProtocol_Layer_constructor := @RectangularMM.SortingProtocol.Layer.mk
def NDNReduction_Oracle_constructor := @RectangularMM.NDNReduction.Oracle.mk
def DNDReduction_Oracle_constructor := @RectangularMM.DNDReduction.Oracle.mk
def ConditionalBounds_SquareProgram_constructor := @RectangularMM.ConditionalBounds.SquareProgram.mk
def ConditionalBounds_DNDInstance_constructor := @RectangularMM.ConditionalBounds.DNDInstance.mk

def ConditionalBounds_NDNInstance_constructor := @RectangularMM.ConditionalBounds.NDNInstance.mk

end RectangularMM.ModelSignatures
