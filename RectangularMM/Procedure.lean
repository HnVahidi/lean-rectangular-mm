module

public import RectangularMM.Sequential
public import RectangularMM.ProgramAdapters

@[expose] public section

/-! # Finite lists of distributed subroutines
A procedure packages a concrete local program and its state type. A chain records
actual executions whose successive initial views are local preceding outputs.
Compiling a chain proves legal execution and exact addition of round counts.
-/

universe uN uStore uP uState

namespace RectangularMM.Network

structure Procedure (Node : Type uN) (Store : Type uStore) (Payload : Type uP) where
  State : Type (max uStore uState)
  rounds : ℕ
  program : Program Node Store State Payload Store rounds

namespace Procedure

variable {Node : Type uN} {Store : Type uStore} {Payload : Type uP}

/-- Package a program after a harmless universe lift of its local state. -/
def ofProgram {State : Type uState} {rounds : ℕ}
    (program : Program Node Store State Payload Store rounds) :
    Procedure.{uN,uStore,uP,uState} Node Store Payload where
  State := ULift.{uStore} State
  rounds := rounds
  program := program.liftState

/-- The empty sequence performs only the identity local computation. -/
def identity : Procedure.{uN,uStore,uP,uState} Node Store Payload where
  State := ULift.{uState} Store
  rounds := 0
  program := (Program.pure (fun _ value => value)).liftState

/-- Sequential composition never changes a value's physical owner for free. -/
def seq (first second : Procedure.{uN,uStore,uP,uState} Node Store Payload) :
    Procedure.{uN,uStore,uP,uState} Node Store Payload where
  State := first.State × second.State
  rounds := first.rounds + second.rounds
  program := first.program.seq second.program

/-- A public finite list of procedures determines one program before inputs
are supplied. All private data pass through local state and legal messages. -/
def iterate : List (Procedure.{uN,uStore,uP,uState} Node Store Payload) →
    Procedure.{uN,uStore,uP,uState} Node Store Payload
  | [] => identity
  | first :: rest => first.seq (iterate rest)

@[simp] theorem iterate_rounds
    (programs : List (Procedure.{uN,uStore,uP,uState} Node Store Payload)) :
    (iterate programs).rounds = (programs.map (fun p => p.rounds)).sum := by
  induction programs with
  | nil => rfl
  | cons p ps ih => simp [iterate, seq, ih]

theorem iterate_rounds_const
    (programs : List (Procedure.{uN,uStore,uP,uState} Node Store Payload)) (R : ℕ)
    (h : ∀ p ∈ programs, p.rounds = R) :
    (iterate programs).rounds = programs.length * R := by
  induction programs with
  | nil => simp [iterate, identity]
  | cons p ps ih =>
    have hp := h p (by simp)
    have hr := ih (fun q hq => h q (by simp [hq]))
    change p.rounds + (iterate ps).rounds = (ps.length + 1) * R
    rw [hp, hr]
    simp [Nat.add_mul, Nat.add_comm]

abbrev Execution (program : Procedure.{uN,uStore,uP,uState} Node Store Payload)
    (views : Node → Store) := program.program.Execution views

namespace Execution

/-- Packaging a program preserves its actual execution and output. -/
def ofProgram {State : Type uState} {rounds : ℕ}
    {program : Program Node Store State Payload Store rounds} {views : Node → Store}
    (execution : program.Execution views) : (Procedure.ofProgram program).Execution views :=
  execution.liftState

@[simp] theorem ofProgram_output {State : Type uState} {rounds : ℕ}
    {program : Program Node Store State Payload Store rounds} {views : Node → Store}
    (execution : program.Execution views) (node : Node) :
    (Execution.ofProgram execution).output node = execution.output node := rfl

def identity (views : Node → Store) :
    (Procedure.identity : Procedure.{uN,uStore,uP,uState} Node Store Payload).Execution views :=
  (Program.Execution.pure (fun _ value => value) views).liftState

@[simp] theorem identity_output (views : Node → Store) (node : Node) :
    (Execution.identity (Payload := Payload) views).output node = views node := rfl

end Execution

/-- The intermediate arrays are outputs already available at their own nodes;
this relation asserts no free global reshuffling at procedure boundaries. -/
inductive Chain : List (Procedure.{uN,uStore,uP,uState} Node Store Payload) →
    (Node → Store) → (Node → Store) → Type (max uN (uStore + 1) uP (uState + 1)) where
  | nil (views : Node → Store) : Chain [] views views
  | cons {first : Procedure.{uN,uStore,uP,uState} Node Store Payload}
      {rest : List (Procedure.{uN,uStore,uP,uState} Node Store Payload)}
      {views output : Node → Store}
      (execution : first.Execution views)
      (tail : Chain rest execution.output output) : Chain (first :: rest) views output

namespace Chain

/-- Compile the phase executions into one ordinary low-bandwidth execution. -/
def execution {programs : List (Procedure.{uN,uStore,uP,uState} Node Store Payload)}
    {views output : Node → Store} (chain : Chain programs views output) :
    (iterate programs).Execution views :=
  match chain with
  | .nil initial => Execution.identity initial
  | .cons first tail => Program.Execution.seq first tail.execution

/-- The compiled program returns exactly the final phase outputs. -/
theorem execution_output
    {programs : List (Procedure.{uN,uStore,uP,uState} Node Store Payload)}
    {views output : Node → Store} (chain : Chain programs views output) :
    chain.execution.output = output := by
  induction chain with
  | nil views => rfl
  | cons first tail ih =>
    funext node
    change (Program.Execution.seq first tail.execution).output node = _
    exact (Program.Execution.seq_output first tail.execution node).trans (congrFun ih node)

end Chain
end Procedure
end RectangularMM.Network
