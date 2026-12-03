module

public import RectangularMM.NDNGrid
public import RectangularMM.ScheduledProtocol
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
# An actual NDN block algorithm for every positive processor count

Input owners are arbitrary fixed maps with the stated per-operand balance.
Each input entry is locally copied into packets for all grid blocks needing it.
The grid and its hosts are public and the packet schedule is chosen before any
matrix values. A ScheduledProtocol execution delivers the packets under the
one-send/one-receive model, including local copies. Final multiplication uses
only the received lookup. No algorithmic correctness or routing cost is assumed.
-/

open scoped BigOperators
open Filter

namespace RectangularMM.NDNUpperBound

open NDNGrid

def rounds (n d κ : ℕ) : ℕ := 2 * ((2 * κ + 8) * d * side n)

def packetValue {n d : ℕ} {S : Type*}
    (A : Matrix (Fin n) (Fin d) S) (B : Matrix (Fin d) (Fin n) S) : Packet n d → S
  | .inl ((i, k), _) => A i k
  | .inr ((k, j), _) => B k j

def initialView {n d : ℕ} {S : Type*}
    (ownerA : Fin n → Fin d → Fin n) (ownerB : Fin d → Fin n → Fin n)
    (A : Matrix (Fin n) (Fin d) S) (B : Matrix (Fin d) (Fin n) S) :
    Fin n → ScheduledProtocol.Lookup (Packet n d) S :=
  ScheduledProtocol.sourceView (source ownerA ownerB) (packetValue A B)

/-- Replicating entries in local packet slots reveals no unowned input value. -/
theorem initialView_locality {n d : ℕ} {S : Type*}
    (ownerA : Fin n → Fin d → Fin n) (ownerB : Fin d → Fin n → Fin n)
    (A A' : Matrix (Fin n) (Fin d) S) (B B' : Matrix (Fin d) (Fin n) S)
    (node : Fin n)
    (hA : ∀ i k, ownerA i k = node → A i k = A' i k)
    (hB : ∀ k j, ownerB k j = node → B k j = B' k j) :
    initialView ownerA ownerB A B node = initialView ownerA ownerB A' B' node := by
  apply ScheduledProtocol.sourceView_locality
  intro p hp
  rcases p with ⟨⟨i, k⟩, col⟩ | ⟨⟨k, j⟩, row⟩
  · exact hA i k hp
  · exact hB k j hp

/-- Local output calculation. Unassigned positions are explicitly masked. -/
def finish {n d : ℕ} {S : Type*} [Semiring S] (hn : 0 < n)
    (node : Fin n) (received : ScheduledProtocol.Lookup (Packet n d) S) :
    Matrix (Fin n) (Fin n) S :=
  fun i j => if outputOwner hn i j = node then
    ∑ k : Fin d,
      (received (.inl ((i, k), rowIndex j))).getD 0 *
        (received (.inr ((k, j), rowIndex i))).getD 0
  else 0

noncomputable def code {n d time : ℕ} {S : Type*} [Semiring S]
    (hn : 0 < n) (ownerA : Fin n → Fin d → Fin n)
    (ownerB : Fin d → Fin n → Fin n) (slot : Packet n d → Fin time) :
    Network.Program (Fin n) (ScheduledProtocol.Lookup (Packet n d) S)
      (ScheduledProtocol.State (Packet n d) S) (Packet n d × S)
      (Matrix (Fin n) (Fin n) S) time :=
  (ScheduledProtocol.program (source ownerA ownerB) (destination hn) slot).mapOutput (finish hn)

noncomputable def execution {n d time : ℕ} {S : Type*} [Semiring S]
    (hn : 0 < n) (ownerA : Fin n → Fin d → Fin n)
    (ownerB : Fin d → Fin n → Fin n) (slot : Packet n d → Fin time)
    (hlegal : StaticRouting.LegalOn Finset.univ (source ownerA ownerB) (destination hn) slot)
    (A : Matrix (Fin n) (Fin d) S) (B : Matrix (Fin d) (Fin n) S) :
    (code hn ownerA ownerB slot).Execution (initialView ownerA ownerB A B) :=
  (ScheduledProtocol.execution (source ownerA ownerB) (destination hn) slot hlegal
    (packetValue A B)).mapOutput (finish hn)

theorem execution_correct {n d time : ℕ} {S : Type*} [Semiring S]
    (hn : 0 < n) (ownerA : Fin n → Fin d → Fin n)
    (ownerB : Fin d → Fin n → Fin n) (slot : Packet n d → Fin time)
    (hlegal : StaticRouting.LegalOn Finset.univ (source ownerA ownerB) (destination hn) slot)
    (A : Matrix (Fin n) (Fin d) S) (B : Matrix (Fin d) (Fin n) S)
    (node i j : Fin n) (howner : outputOwner hn i j = node) :
    (execution hn ownerA ownerB slot hlegal A B).output node i j = (A * B) i j := by
  change finish hn node
    ((ScheduledProtocol.execution (source ownerA ownerB) (destination hn) slot hlegal
      (packetValue A B)).output node) i j = _
  simp only [finish, ite_eq_left howner, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  have ha := ScheduledProtocol.output_exact (source ownerA ownerB) (destination hn)
    slot hlegal (packetValue A B) node (Sum.inl ((i, k), rowIndex j))
  have hb := ScheduledProtocol.output_exact (source ownerA ownerB) (destination hn)
    slot hlegal (packetValue A B) node (Sum.inr ((k, j), rowIndex i))
  have hda : destination hn (Sum.inl ((i, k), rowIndex j) : Packet n d) = node := howner
  have hdb : destination hn (Sum.inr ((k, j), rowIndex i) : Packet n d) = node := howner
  rw [ite_eq_left hda] at ha
  rw [ite_eq_left hdb] at hb
  simp only [ha, hb, packetValue, Option.getD_some]

/-- Select one local program before any input values. For every input pair an
actual legal global execution is constructed and multiplication is proved. -/
theorem exists_program {n d κ : ℕ} {S : Type*} [Semiring S]
    (hn : 0 < n) (ownerA : Fin n → Fin d → Fin n)
    (ownerB : Fin d → Fin n → Fin n)
    (hA : ∀ node, (Finset.univ.filter
      (fun ik : Fin n × Fin d => ownerA ik.1 ik.2 = node)).card ≤ κ * d)
    (hB : ∀ node, (Finset.univ.filter
      (fun kj : Fin d × Fin n => ownerB kj.1 kj.2 = node)).card ≤ κ * d) :
    ∃ program : Network.Program (Fin n) (ScheduledProtocol.Lookup (Packet n d) S)
        (ScheduledProtocol.State (Packet n d) S) (Packet n d × S)
        (Matrix (Fin n) (Fin n) S) (rounds n d κ),
      ∀ A : Matrix (Fin n) (Fin d) S, ∀ B : Matrix (Fin d) (Fin n) S,
        ∃ run : program.Execution (initialView ownerA ownerB A B),
          ∀ node i j, outputOwner hn i j = node → run.output node i j = (A * B) i j := by
  classical
  let D := (2 * κ + 8) * d * side n
  have hout (node : Fin n) :
      (Finset.univ.filter (fun p : Packet n d => source ownerA ownerB p = node)).card ≤ D := by
    apply (source_load ownerA ownerB hA hB node).trans
    have h := Nat.mul_le_mul_right (d * side n) (show 2 * κ ≤ 2 * κ + 8 by omega)
    simpa only [D, Nat.mul_assoc] using h
  have hin (node : Fin n) :
      (Finset.univ.filter (fun p : Packet n d => destination hn p = node)).card ≤ D := by
    apply (destination_load hn node).trans
    have h := Nat.mul_le_mul_right (d * side n) (show 8 ≤ 2 * κ + 8 by omega)
    simpa only [D, Nat.mul_assoc] using h
  obtain ⟨slot, hlegal⟩ := StaticRouting.exists_schedule
    (source ownerA ownerB) (destination hn) D hout hin
  refine ⟨code hn ownerA ownerB slot, ?_⟩
  intro A B
  exact ⟨execution hn ownerA ownerB slot hlegal A B,
    fun node i j hij => execution_correct hn ownerA ownerB slot hlegal A B node i j hij⟩

/-- Packet identifiers and matrix values together have polynomial cardinality,
which supplies a word-sized message alphabet under the paper's encoding premise. -/
theorem payload_card_le {n d c : ℕ} {S : Type*} [Fintype S]
    (hn : 1 < n) (hd : d ≤ n) (halphabet : Fintype.card S ≤ n ^ c) :
    Fintype.card (Packet n d × S) ≤ n ^ (c + 5) := by
  have hp := packet_card_le (show 0 < n by omega) hd
  have hn2 : 4 ≤ n ^ 2 := by nlinarith
  calc
    _ = Fintype.card (Packet n d) * Fintype.card S := Fintype.card_prod _ _
    _ ≤ (4 * n ^ 3) * n ^ c := Nat.mul_le_mul hp halphabet
    _ ≤ (n ^ 2 * n ^ 3) * n ^ c :=
      Nat.mul_le_mul_right (n ^ c) (Nat.mul_le_mul_right (n ^ 3) hn2)
    _ = n ^ (c + 5) := by
      simp only [← pow_add]
      congr 1
      omega

theorem rounds_le_nat_sqrt {n d κ : ℕ} (hn : 0 < n) :
    rounds n d κ ≤ (4 * (2 * κ + 8)) * d * Nat.sqrt n := by
  have h := Nat.mul_le_mul_left (2 * (2 * κ + 8) * d) (side_le_twice_sqrt hn)
  dsimp [rounds]
  nlinarith only [h]

theorem rounds_le_real_sqrt {n d κ : ℕ} (hn : 0 < n) :
    (rounds n d κ : ℝ) ≤ ((4 * (2 * κ + 8) : ℕ) : ℝ) *
      (d : ℝ) * Real.sqrt (n : ℝ) := by
  have hsquare : (Nat.sqrt n : ℝ) ^ 2 ≤ (n : ℝ) := by
    exact_mod_cast (show (Nat.sqrt n) ^ 2 ≤ n by simpa [pow_two] using Nat.sqrt_le n)
  have hsqrt : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have h := Real.sqrt_le_sqrt hsquare
    simpa only [Real.sqrt_sq (Nat.cast_nonneg (Nat.sqrt n))] using h
  have hrounds : (rounds n d κ : ℝ) ≤ ((4 * (2 * κ + 8) : ℕ) : ℝ) *
      (d : ℝ) * (Nat.sqrt n : ℝ) := by exact_mod_cast rounds_le_nat_sqrt (d := d) (κ := κ) hn
  exact hrounds.trans (mul_le_mul_of_nonneg_left hsqrt (by positivity))

/-- The constructed number of rounds is O(d sqrt(n)) uniformly over every
dimension family. This bound is derived from the actual construction's formula. -/
theorem rounds_isBigO (d : ℕ → ℕ) (κ : ℕ) :
    Asymptotics.IsBigO atTop (fun n : ℕ => (rounds n (d n) κ : ℝ))
      (fun n => (d n : ℝ) * Real.sqrt (n : ℝ)) := by
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨((4 * (2 * κ + 8) : ℕ) : ℝ), ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  simpa only [mul_assoc] using rounds_le_real_sqrt (d := d n) (κ := κ) (by omega : 0 < n)

/-- The complete word-alphabet version: a single fixed program, a polynomial
payload alphabet, balanced block outputs, and the actual d sqrt(n) round bound.
The separate `initialView_locality` theorem certifies local initialization from
the original input entries, even though packet views contain local replicas. -/
theorem exists_word_program {n d κ c : ℕ} {S : Type*} [Semiring S] [Fintype S]
    (hn : 1 < n) (hd : d ≤ n) (halphabet : Fintype.card S ≤ n ^ c)
    (ownerA : Fin n → Fin d → Fin n) (ownerB : Fin d → Fin n → Fin n)
    (hA : ∀ node, (Finset.univ.filter
      (fun ik : Fin n × Fin d => ownerA ik.1 ik.2 = node)).card ≤ κ * d)
    (hB : ∀ node, (Finset.univ.filter
      (fun kj : Fin d × Fin n => ownerB kj.1 kj.2 = node)).card ≤ κ * d) :
    ∃ program : Network.Program (Fin n) (ScheduledProtocol.Lookup (Packet n d) S)
        (ScheduledProtocol.State (Packet n d) S) (Packet n d × S)
        (Matrix (Fin n) (Fin n) S) (rounds n d κ),
      Fintype.card (Packet n d × S) ≤ n ^ (c + 5) ∧
      (∀ node : Fin n, (Finset.univ.filter (fun ij : Fin n × Fin n =>
        outputOwner (show 0 < n by omega) ij.1 ij.2 = node)).card ≤ 16 * n) ∧
      (rounds n d κ : ℝ) ≤ ((4 * (2 * κ + 8) : ℕ) : ℝ) *
        (d : ℝ) * Real.sqrt (n : ℝ) ∧
      ∀ A : Matrix (Fin n) (Fin d) S, ∀ B : Matrix (Fin d) (Fin n) S,
        ∃ run : program.Execution (initialView ownerA ownerB A B),
          ∀ node i j, outputOwner (show 0 < n by omega) i j = node →
            run.output node i j = (A * B) i j := by
  obtain ⟨program, hprogram⟩ := exists_program (S := S)
    (show 0 < n by omega) ownerA ownerB hA hB
  exact ⟨program, payload_card_le hn hd halphabet,
    output_load (show 0 < n by omega), rounds_le_real_sqrt (show 0 < n by omega), hprogram⟩

end RectangularMM.NDNUpperBound
