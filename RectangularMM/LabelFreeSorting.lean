module
public import RectangularMM.SortingProtocol
public import RectangularMM.LabelFreeRouting

@[expose] public section

/-!
# Simple sorting without transmitting wire labels

This compiler reuses the pure comparator semantics and proved gate-host loads.
Each public wire-transfer stage is executed by LabelFreeRouting, so a network
message contains only the input Word, independently of the number of wires or
the batch size b. All stages are actual local programs and legal executions.

No polynomial bound on b is required. A pure key-sorting network and its depth
remain the explicitly cited prerequisite; its distributed simulation is proved.
-/

namespace RectangularMM.LabelFreeSorting

open SortingProtocol


section Stages

variable {n b : ℕ} {Word Key : Type*} [LinearOrder Key]

abbrev Store (n b : ℕ) (Word : Type*) := ScheduledProtocol.Lookup (Fin (n * b)) Word
abbrev RoundCount (b : ℕ) := 2 * (2 * b)

/-- A fixed route selected from public wire layouts and their proved loads. -/
noncomputable def routeSlot
    (source destination : Fin (n * b) → Fin n)
    (hout : ∀ node, (Finset.univ.filter (fun i => source i = node)).card ≤ 2 * b)
    (hin : ∀ node, (Finset.univ.filter (fun i => destination i = node)).card ≤ 2 * b) :
    Fin (n * b) → Fin (RoundCount b) :=
  Classical.choose (StaticRouting.exists_schedule source destination (2 * b) hout hin)

theorem routeSlot_legal
    (source destination : Fin (n * b) → Fin n)
    (hout : ∀ node, (Finset.univ.filter (fun i => source i = node)).card ≤ 2 * b)
    (hin : ∀ node, (Finset.univ.filter (fun i => destination i = node)).card ≤ 2 * b) :
    StaticRouting.LegalOn Finset.univ source destination (routeSlot source destination hout hin) :=
  Classical.choose_spec (StaticRouting.exists_schedule source destination (2 * b) hout hin)

noncomputable def routeProgram
    (source destination : Fin (n * b) → Fin n)
    (hout : ∀ node, (Finset.univ.filter (fun i => source i = node)).card ≤ 2 * b)
    (hin : ∀ node, (Finset.univ.filter (fun i => destination i = node)).card ≤ 2 * b) :
    Network.Program (Fin n) (Store n b Word)
      (ScheduledProtocol.State (Fin (n * b)) Word) Word
      (Store n b Word) (RoundCount b) :=
  LabelFreeRouting.program source destination (routeSlot source destination hout hin)

noncomputable def routeExecution
    (source destination : Fin (n * b) → Fin n)
    (hout : ∀ node, (Finset.univ.filter (fun i => source i = node)).card ≤ 2 * b)
    (hin : ∀ node, (Finset.univ.filter (fun i => destination i = node)).card ≤ 2 * b)
    (input : Fin (n * b) → Word) :
    (routeProgram source destination hout hin).Execution
      (ScheduledProtocol.sourceView source input) :=
  LabelFreeRouting.execution source destination (routeSlot source destination hout hin)
    (routeSlot_legal source destination hout hin) input

theorem routeExecution_output
    (source destination : Fin (n * b) → Fin n)
    (hout : ∀ node, (Finset.univ.filter (fun i => source i = node)).card ≤ 2 * b)
    (hin : ∀ node, (Finset.univ.filter (fun i => destination i = node)).card ≤ 2 * b)
    (input : Fin (n * b) → Word) (node : Fin n) :
    (routeExecution source destination hout hin input).output node =
      ScheduledProtocol.sourceView destination input node := by
  funext i
  exact LabelFreeRouting.output_exact source destination (routeSlot source destination hout hin)
    (routeSlot_legal source destination hout hin) input node i

/-- The host compares the two received wire values locally. Missing values
produce no output, making this a total function even on malformed local views. -/
noncomputable def compareLookup (hb : 0 < b) (layer : Layer (n * b))
    (key : Word → Key) (node : Fin n) (lookup : Store n b Word) : Store n b Word :=
  fun i => if gateOwner hb layer i = node then
    (lookup i).bind (fun own => (lookup (layer.partner i)).map
      (fun other => layer.compareValues key i own other))
  else none

theorem compareLookup_sourceView (hb : 0 < b) (layer : Layer (n * b))
    (key : Word → Key) (input : Fin (n * b) → Word) (node : Fin n) :
    compareLookup hb layer key node (ScheduledProtocol.sourceView (gateOwner hb layer) input node) =
      ScheduledProtocol.sourceView (gateOwner hb layer) (layer.evaluate key input) node := by
  funext i
  by_cases h : gateOwner hb layer i = node
  · simp [compareLookup, ScheduledProtocol.sourceView, h, gateOwner_partner,
      Layer.evaluate_eq_compareValues]
  · simp [compareLookup, ScheduledProtocol.sourceView, h]

/-- A comparator stage routes its two input wires to the same public host,
then applies a local comparison as its output computation. -/
noncomputable def layerProgram (hb : 0 < b)
    (source : Fin (n * b) → Fin n)
    (hsource : ∀ node, (Finset.univ.filter (fun i => source i = node)).card ≤ 2 * b)
    (layer : Layer (n * b)) (key : Word → Key) :
    Network.Program (Fin n) (Store n b Word)
      (ScheduledProtocol.State (Fin (n * b)) Word) Word
      (Store n b Word) (RoundCount b) :=
  (routeProgram source (gateOwner hb layer) hsource (gateOwner_load hb layer)).mapOutput
    (compareLookup hb layer key)

noncomputable def layerExecution (hb : 0 < b)
    (source : Fin (n * b) → Fin n)
    (hsource : ∀ node, (Finset.univ.filter (fun i => source i = node)).card ≤ 2 * b)
    (layer : Layer (n * b)) (key : Word → Key) (input : Fin (n * b) → Word) :
    (layerProgram hb source hsource layer key).Execution
      (ScheduledProtocol.sourceView source input) :=
  (routeExecution source (gateOwner hb layer) hsource (gateOwner_load hb layer) input).mapOutput
    (compareLookup hb layer key)

theorem layerExecution_output (hb : 0 < b)
    (source : Fin (n * b) → Fin n)
    (hsource : ∀ node, (Finset.univ.filter (fun i => source i = node)).card ≤ 2 * b)
    (layer : Layer (n * b)) (key : Word → Key) (input : Fin (n * b) → Word) (node : Fin n) :
    (layerExecution hb source hsource layer key input).output node =
      ScheduledProtocol.sourceView (gateOwner hb layer) (layer.evaluate key input) node := by
  change compareLookup hb layer key node
      ((routeExecution source (gateOwner hb layer) hsource (gateOwner_load hb layer) input).output node) = _
  rw [routeExecution_output]
  exact compareLookup_sourceView hb layer key input node

end Stages

universe u v

section Compiler

variable {n b : ℕ} {Word : Type u} {Key : Type v} [LinearOrder Key]

abbrev SortingProcedure (n b : ℕ) (Word : Type u) :=
  Network.Procedure.{0,u,u,u} (Fin n) (Store n b Word) Word

theorem blockOwner_load_twice (hb : 0 < b) (node : Fin n) :
    (Finset.univ.filter (fun i : Fin (n * b) => OnlineRouting.blockOwner hb i = node)).card ≤ 2 * b := by
  have h := blockOwner_load hb node
  omega

/-- The public procedure list contains a routed/local comparator stage for
each network layer and one final redistribution to contiguous blocks. -/
noncomputable def procedures (hb : 0 < b) (key : Word → Key) :
    (source : Fin (n * b) → Fin n) →
    (∀ node, (Finset.univ.filter (fun i => source i = node)).card ≤ 2 * b) →
    List (Layer (n * b)) → List (SortingProcedure n b Word)
  | source, hsource, [] =>
      [Network.Procedure.ofProgram
        (routeProgram source (OnlineRouting.blockOwner hb) hsource (blockOwner_load_twice hb))]
  | source, hsource, layer :: rest =>
      Network.Procedure.ofProgram (layerProgram hb source hsource layer key) ::
        procedures hb key (gateOwner hb layer) (gateOwner_load hb layer) rest

theorem procedures_length (hb : 0 < b) (key : Word → Key)
    (source : Fin (n * b) → Fin n)
    (hsource : ∀ node, (Finset.univ.filter (fun i => source i = node)).card ≤ 2 * b)
    (layers : List (Layer (n * b))) :
    (procedures hb key source hsource layers).length = layers.length + 1 := by
  induction layers generalizing source with
  | nil => rfl
  | cons layer rest ih =>
      simp only [procedures, List.length_cons, ih]

theorem procedures_rounds (hb : 0 < b) (key : Word → Key)
    (source : Fin (n * b) → Fin n)
    (hsource : ∀ node, (Finset.univ.filter (fun i => source i = node)).card ≤ 2 * b)
    (layers : List (Layer (n * b))) :
    ∀ p ∈ procedures hb key source hsource layers, p.rounds = RoundCount b := by
  induction layers generalizing source with
  | nil =>
      intro p hp
      simp only [procedures, List.mem_singleton] at hp
      subst p
      rfl
  | cons layer rest ih =>
      intro p hp
      simp only [procedures, List.mem_cons] at hp
      rcases hp with rfl | hp
      · rfl
      · exact ih (gateOwner hb layer) (gateOwner_load hb layer) p hp

/-- Actual phase executions connect through outputs at the same processor.
No free inter-processor permutation is performed at a stage boundary. -/
noncomputable def executionChain (hb : 0 < b) (key : Word → Key)
    (source : Fin (n * b) → Fin n)
    (hsource : ∀ node, (Finset.univ.filter (fun i => source i = node)).card ≤ 2 * b)
    (layers : List (Layer (n * b))) (input : Fin (n * b) → Word) :
    Network.Procedure.Chain (procedures hb key source hsource layers)
      (ScheduledProtocol.sourceView source input)
      (ScheduledProtocol.sourceView (OnlineRouting.blockOwner hb) (evaluate key layers input)) := by
  induction layers generalizing source input with
  | nil =>
      let run := Network.Procedure.Execution.ofProgram
        (routeExecution source (OnlineRouting.blockOwner hb) hsource (blockOwner_load_twice hb) input)
      have hout : run.output = ScheduledProtocol.sourceView (OnlineRouting.blockOwner hb) input := by
        funext node
        exact routeExecution_output source (OnlineRouting.blockOwner hb)
          hsource (blockOwner_load_twice hb) input node
      change Network.Procedure.Chain [_] _ _
      refine Network.Procedure.Chain.cons run ?_
      rw [hout]
      exact Network.Procedure.Chain.nil _
  | cons layer rest ih =>
      let run := Network.Procedure.Execution.ofProgram (layerExecution hb source hsource layer key input)
      have hout : run.output =
          ScheduledProtocol.sourceView (gateOwner hb layer) (layer.evaluate key input) := by
        funext node
        exact layerExecution_output hb source hsource layer key input node
      change Network.Procedure.Chain (_ :: _) _ _
      refine Network.Procedure.Chain.cons run ?_
      rw [hout]
      exact ih (gateOwner hb layer) (gateOwner_load hb layer) (layer.evaluate key input)

/-- One program, selected before any input values, implements the fixed network. -/
noncomputable def compiled (hb : 0 < b) (key : Word → Key) (layers : List (Layer (n * b))) :
    SortingProcedure n b Word :=
  Network.Procedure.iterate
    (procedures hb key (OnlineRouting.blockOwner hb) (blockOwner_load_twice hb) layers)

theorem compiled_rounds (hb : 0 < b) (key : Word → Key) (layers : List (Layer (n * b))) :
    (compiled hb key layers).rounds = (layers.length + 1) * (4 * b) := by
  unfold compiled
  rw [Network.Procedure.iterate_rounds_const _ (RoundCount b)
    (procedures_rounds hb key (OnlineRouting.blockOwner hb) (blockOwner_load_twice hb) layers)]
  rw [procedures_length]
  congr 1
  change 2 * (2 * b) = 4 * b
  omega

noncomputable def execution (hb : 0 < b) (key : Word → Key)
    (layers : List (Layer (n * b))) (input : Fin (n * b) → Word) :
    (compiled hb key layers).Execution
      (ScheduledProtocol.sourceView (OnlineRouting.blockOwner hb) input) :=
  (executionChain hb key (OnlineRouting.blockOwner hb) (blockOwner_load_twice hb) layers input).execution

theorem execution_output (hb : 0 < b) (key : Word → Key)
    (layers : List (Layer (n * b))) (input : Fin (n * b) → Word) (node : Fin n) :
    (execution hb key layers input).output node =
      ScheduledProtocol.sourceView (OnlineRouting.blockOwner hb) (evaluate key layers input) node := by
  exact congrFun (executionChain hb key (OnlineRouting.blockOwner hb)
    (blockOwner_load_twice hb) layers input).execution_output node

/-- Assuming only correctness of the fixed comparator network, the constructed
global program returns a sorted permutation of the complete original words,
in contiguous blocks, after exactly the proved number of rounds. -/
theorem execution_sorted (hb : 0 < b) (key : Word → Key)
    (layers : List (Layer (n * b))) (hsorts : Sorts key layers)
    (input : Fin (n * b) → Word) :
    ∃ perm : Equiv.Perm (Fin (n * b)),
      (∀ node i, (execution hb key layers input).output node i =
        if OnlineRouting.blockOwner hb i = node then some (input (perm i)) else none) ∧
      Monotone (fun i => key (input (perm i))) := by
  obtain ⟨perm, hperm⟩ := evaluate_permutation key layers input
  refine ⟨perm, ?_, ?_⟩
  · intro node i
    rw [execution_output, hperm]
    rfl
  · simpa only [hperm, Function.comp_apply] using hsorts input

end Compiler

/-- Full finite simple-sorting interface for arbitrary positive batch size.
The payload alphabet is exactly the input word alphabet; local wire addresses
are recovered from the public schedules and are never transmitted. The code is
chosen before the input words. The only sorting premise concerns pure keys. -/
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
  refine ⟨(compiled hb key layers).rounds, (compiled hb key layers).State,
    (compiled hb key layers).program, compiled_rounds hb key layers, hword, ?_⟩
  intro input
  refine ⟨execution hb key layers input, ?_⟩
  obtain ⟨perm, hout, hsort⟩ := execution_sorted hb key layers
    (SortingProtocol.sorts_of_sorts_keys key layers hkeys) input
  exact ⟨perm, hsort, hout⟩

end RectangularMM.LabelFreeSorting
