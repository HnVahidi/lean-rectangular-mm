module
public import RectangularMM.ScheduledProtocol
public import RectangularMM.OnlineProtocol
public import Mathlib.Data.Fintype.Perm
public import RectangularMM.Procedure

@[expose] public section

/-!
# Simulating fixed comparator networks

Only the existence, sorting correctness, and depth of the external comparator
network are prerequisites. Gate hosting, packet loads, legal routing, local
comparison, and protocol costs are constructed here. Routing addresses depend
on public wire positions, not on the private comparison outcomes.
-/

namespace RectangularMM.SortingProtocol

/-- A layer consists of disjoint pairs; a fixed point is an idle wire. -/
structure Layer (m : ℕ) where
  partner : Equiv.Perm (Fin m)
  involutive : Function.Involutive partner

namespace Layer

variable {m : ℕ}

@[simp] theorem partner_partner (layer : Layer m) (i : Fin m) :
    layer.partner (layer.partner i) = i := layer.involutive i

def low (layer : Layer m) (i : Fin m) := min i (layer.partner i)
def high (layer : Layer m) (i : Fin m) := max i (layer.partner i)

@[simp] theorem low_partner (layer : Layer m) (i : Fin m) :
    layer.low (layer.partner i) = layer.low i := by
  simp only [low, partner_partner, min_comm]

@[simp] theorem high_partner (layer : Layer m) (i : Fin m) :
    layer.high (layer.partner i) = layer.high i := by
  simp only [high, partner_partner, max_comm]

def swapAt {Word Key : Type*} [LinearOrder Key]
    (layer : Layer m) (key : Word → Key) (input : Fin m → Word) (i : Fin m) : Prop :=
  key (input (layer.high i)) < key (input (layer.low i))

instance {Word Key : Type*} [LinearOrder Key]
    (layer : Layer m) (key : Word → Key) (input : Fin m → Word) (i : Fin m) :
    Decidable (layer.swapAt key input i) :=
  inferInstanceAs (Decidable (key (input (layer.high i)) < key (input (layer.low i))))

@[simp] theorem swapAt_partner {Word Key : Type*} [LinearOrder Key]
    (layer : Layer m) (key : Word → Key) (input : Fin m → Word) (i : Fin m) :
    layer.swapAt key input (layer.partner i) ↔ layer.swapAt key input i := by
  simp only [swapAt, high_partner, low_partner]

def exchange {Word Key : Type*} [LinearOrder Key]
    (layer : Layer m) (key : Word → Key) (input : Fin m → Word) (i : Fin m) : Fin m :=
  if layer.swapAt key input i then layer.partner i else i

theorem exchange_involutive {Word Key : Type*} [LinearOrder Key]
    (layer : Layer m) (key : Word → Key) (input : Fin m → Word) :
    Function.Involutive (layer.exchange key input) := by
  intro i
  by_cases h : layer.swapAt key input i
  · simp only [exchange, h, ite_true, swapAt_partner, partner_partner]
  · simp only [exchange, h, ite_false]

/-- Each comparator layer permutes entire words, rather than replacing them by
their keys. The permutation is only a mathematical description of its effect. -/
def permutation {Word Key : Type*} [LinearOrder Key]
    (layer : Layer m) (key : Word → Key) (input : Fin m → Word) : Equiv.Perm (Fin m) where
  toFun := layer.exchange key input
  invFun := layer.exchange key input
  left_inv := layer.exchange_involutive key input
  right_inv := layer.exchange_involutive key input

def evaluate {Word Key : Type*} [LinearOrder Key]
    (layer : Layer m) (key : Word → Key) (input : Fin m → Word) (i : Fin m) : Word :=
  input (layer.exchange key input i)

theorem evaluate_permutation {Word Key : Type*} [LinearOrder Key]
    (layer : Layer m) (key : Word → Key) (input : Fin m → Word) :
    layer.evaluate key input = input ∘ layer.permutation key input := rfl

/-- The local gate operation reads only the two values on its two wires.
Ties leave both words in place. -/
def compareValues {Word Key : Type*} [LinearOrder Key]
    (layer : Layer m) (key : Word → Key) (i : Fin m) (own other : Word) : Word :=
  if i ≤ layer.partner i then
    if key other < key own then other else own
  else
    if key own < key other then other else own

theorem evaluate_eq_compareValues {Word Key : Type*} [LinearOrder Key]
    (layer : Layer m) (key : Word → Key) (input : Fin m → Word) (i : Fin m) :
    layer.evaluate key input i =
      layer.compareValues key i (input i) (input (layer.partner i)) := by
  by_cases h : i ≤ layer.partner i
  · by_cases hk : key (input (layer.partner i)) < key (input i)
    <;> simp [evaluate, exchange, swapAt, low, high, compareValues, h, hk]
  · have h' := le_of_not_ge h
    by_cases hk : key (input i) < key (input (layer.partner i))
    <;> simp [evaluate, exchange, swapAt, low, high, compareValues, h, h', hk]

end Layer

/-- Pure evaluation of the fixed network. The network itself contains no
private values and no communication choices. -/
def evaluate {m : ℕ} {Word Key : Type*} [LinearOrder Key]
    (key : Word → Key) : List (Layer m) → (Fin m → Word) → (Fin m → Word)
  | [], input => input
  | layer :: rest, input => evaluate key rest (layer.evaluate key input)

/-- Record preservation follows from the implemented comparator semantics;
it is not included as a separate external assumption. -/
theorem evaluate_permutation {m : ℕ} {Word Key : Type*} [LinearOrder Key]
    (key : Word → Key) (layers : List (Layer m)) (input : Fin m → Word) :
    ∃ perm : Equiv.Perm (Fin m), evaluate key layers input = input ∘ perm := by
  induction layers generalizing input with
  | nil => exact ⟨Equiv.refl _, rfl⟩
  | cons layer rest ih =>
      obtain ⟨p, hp⟩ := ih (layer.evaluate key input)
      refine ⟨p.trans (layer.permutation key input), ?_⟩
      funext i
      have h := (congrFun hp i).trans (congrFun (layer.evaluate_permutation key input) (p i))
      simpa only [evaluate, Function.comp_apply, Equiv.trans_apply] using h

/-- The visible external sorting-network correctness condition. It concerns
only a fixed list of comparator layers, not any distributed sorting protocol.
An AKS prerequisite additionally supplies a logarithmic bound on its length. -/
def Sorts {m : ℕ} {Word Key : Type*} [LinearOrder Key]
    (key : Word → Key) (layers : List (Layer m)) : Prop :=
  ∀ input : Fin m → Word, Monotone (fun i => key (evaluate key layers input i))

/-- A whole comparator is hosted at the owner of its smaller wire index. -/
def gateOwner {n b : ℕ} (hb : 0 < b) (layer : Layer (n * b)) (i : Fin (n * b)) : Fin n :=
  OnlineRouting.blockOwner hb (layer.low i)

@[simp] theorem gateOwner_partner {n b : ℕ} (hb : 0 < b)
    (layer : Layer (n * b)) (i : Fin (n * b)) :
    gateOwner hb layer (layer.partner i) = gateOwner hb layer i := by
  simp only [gateOwner, Layer.low_partner]

/-- A fixed contiguous source block contains at most `b` wire values. -/
theorem blockOwner_load {n b : ℕ} (hb : 0 < b) (node : Fin n) :
    (Finset.univ.filter (fun r : Fin (n * b) => OnlineRouting.blockOwner hb r = node)).card ≤ b := by
  classical
  let fiber := Finset.univ.filter (fun r : Fin (n * b) => OnlineRouting.blockOwner hb r = node)
  let embed : ↥fiber → Fin b := fun r => OnlineRouting.deliveryTime hb r.val
  have hinj : Function.Injective embed := by
    intro r s heq
    apply Subtype.ext
    apply Fin.ext
    have hr := (Finset.mem_filter.mp r.property).2
    have hs := (Finset.mem_filter.mp s.property).2
    have hdiv : r.val.val / b = s.val.val / b :=
      congrArg Fin.val (hr.trans hs.symm)
    have hmod : r.val.val % b = s.val.val % b := congrArg Fin.val heq
    have h₁ := Nat.mod_add_div r.val.val b
    have h₂ := Nat.mod_add_div s.val.val b
    rw [hdiv, hmod] at h₁
    omega
  have hcard := Fintype.card_le_of_injective embed hinj
  simpa only [Fintype.card_fin, Fintype.card_coe] using hcard

/-- Gate hosts receive at most twice the contiguous block capacity. A wire
belongs either to its own host block or to its partner's host block. -/
theorem gateOwner_load {n b : ℕ} (hb : 0 < b)
    (layer : Layer (n * b)) (node : Fin n) :
    (Finset.univ.filter (fun i => gateOwner hb layer i = node)).card ≤ 2 * b := by
  classical
  let own := Finset.univ.filter (fun i : Fin (n * b) => OnlineRouting.blockOwner hb i = node)
  let other := Finset.univ.filter (fun i : Fin (n * b) => OnlineRouting.blockOwner hb (layer.partner i) = node)
  have hsub : (Finset.univ.filter (fun i => gateOwner hb layer i = node)) ⊆ own ∪ other := by
    intro i hi
    have hg := (Finset.mem_filter.mp hi).2
    by_cases h : i ≤ layer.partner i
    · apply Finset.mem_union_left
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, by simpa only [gateOwner, Layer.low, min_eq_left h] using hg⟩
    · apply Finset.mem_union_right
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, by simpa only [gateOwner, Layer.low, min_eq_right (le_of_not_ge h)] using hg⟩
  have hown : own.card ≤ b := blockOwner_load hb node
  have hother : other.card = own.card :=
    OnlineRouting.reindexed_fiber_card (OnlineRouting.blockOwner hb) layer.partner node
  have hu := Finset.card_union_le own other
  have hc := Finset.card_le_card hsub
  omega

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
      (ScheduledProtocol.State (Fin (n * b)) Word) (Fin (n * b) × Word)
      (Store n b Word) (RoundCount b) :=
  ScheduledProtocol.program source destination (routeSlot source destination hout hin)

noncomputable def routeExecution
    (source destination : Fin (n * b) → Fin n)
    (hout : ∀ node, (Finset.univ.filter (fun i => source i = node)).card ≤ 2 * b)
    (hin : ∀ node, (Finset.univ.filter (fun i => destination i = node)).card ≤ 2 * b)
    (input : Fin (n * b) → Word) :
    (routeProgram source destination hout hin).Execution
      (ScheduledProtocol.sourceView source input) :=
  ScheduledProtocol.execution source destination (routeSlot source destination hout hin)
    (routeSlot_legal source destination hout hin) input

theorem routeExecution_output
    (source destination : Fin (n * b) → Fin n)
    (hout : ∀ node, (Finset.univ.filter (fun i => source i = node)).card ≤ 2 * b)
    (hin : ∀ node, (Finset.univ.filter (fun i => destination i = node)).card ≤ 2 * b)
    (input : Fin (n * b) → Word) (node : Fin n) :
    (routeExecution source destination hout hin input).output node =
      ScheduledProtocol.sourceView destination input node := by
  funext i
  exact ScheduledProtocol.output_exact source destination (routeSlot source destination hout hin)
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
      (ScheduledProtocol.State (Fin (n * b)) Word) (Fin (n * b) × Word)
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
  Network.Procedure.{0,u,u,u} (Fin n) (Store n b Word) (Fin (n * b) × Word)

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

/-- Wire labels incur only a polynomial word-alphabet overhead. -/
theorem payload_card_le {n b : ℕ} {Word : Type*} [Fintype Word]
    (k c : ℕ) (hb : b ≤ n ^ k) (hword : Fintype.card Word ≤ n ^ c) :
    Fintype.card (Fin (n * b) × Word) ≤ n ^ (1 + k + c) := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  calc
    n * b * Fintype.card Word ≤ n * n ^ k * n ^ c :=
      Nat.mul_le_mul (Nat.mul_le_mul_left n hb) hword
    _ = n ^ (1 + k + c) := by simp only [pow_add, pow_one]


namespace Layer

/-- Comparator outcomes depend only on keys, even when distinct payloads
have equal keys. Mapping to keys commutes with one concrete layer. -/
theorem evaluate_key_commutes {m : ℕ} {Word Key : Type*} [LinearOrder Key]
    (layer : Layer m) (key : Word → Key) (input : Fin m → Word) :
    key ∘ layer.evaluate key input = layer.evaluate (id : Key → Key) (key ∘ input) := by
  rfl

end Layer

/-- A fixed network has the same key trajectory for every payload type.
This allows a key-only sorting certificate to be reused uniformly. -/
theorem evaluate_key_commutes {m : ℕ} {Word Key : Type*} [LinearOrder Key]
    (key : Word → Key) (layers : List (Layer m)) (input : Fin m → Word) :
    key ∘ evaluate key layers input = evaluate (id : Key → Key) layers (key ∘ input) := by
  induction layers generalizing input with
  | nil => rfl
  | cons layer rest ih =>
      calc
        _ = key ∘ evaluate key rest (layer.evaluate key input) := rfl
        _ = evaluate (id : Key → Key) rest (key ∘ layer.evaluate key input) :=
          ih (layer.evaluate key input)
        _ = evaluate (id : Key → Key) rest (layer.evaluate (id : Key → Key) (key ∘ input)) :=
          congrArg (evaluate (id : Key → Key) rest) (layer.evaluate_key_commutes key input)
        _ = _ := rfl

/-- External network correctness need only quantify over keys. The same
public layers then correctly sort arbitrary words carrying those keys. -/
theorem sorts_of_sorts_keys {m : ℕ} {Word Key : Type*} [LinearOrder Key]
    (key : Word → Key) (layers : List (Layer m))
    (hkeys : Sorts (id : Key → Key) layers) : Sorts key layers := by
  intro input
  change Monotone (key ∘ evaluate key layers input)
  rw [evaluate_key_commutes]
  exact hkeys (key ∘ input)

end RectangularMM.SortingProtocol
