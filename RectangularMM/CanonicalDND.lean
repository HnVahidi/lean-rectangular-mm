module

public import Mathlib.Data.Matrix.Mul

@[expose] public section

/-!
# Canonical DND inputs and processor relabeling

A processor indexed by the contracted matrix coordinate initially holds that
column of the left operand and that row of the right operand. Permuting this
coordinate in both operands leaves their product unchanged. The resulting
virtual input at `k` is exactly the existing physical input at `p k`.

`LegalRound` records all outgoing and incoming messages, including their endpoint
names, with exact delivery. Its two optional functions enforce one send and one
receive per processor. Conjugating both functions by a processor permutation
preserves this legality and renames incoming sender identities.

These finite lemmas justify the input, round, and output symmetries used by a
canonical-input oracle call. They do not construct a complete adaptive protocol,
schedule several calls, or assert an output balance or asymptotic running time.
-/

namespace RectangularMM.CanonicalDND

section MatrixInputs

variable {I K J S : Type*}

/-- The complete canonical local input: one column and the matching row. -/
def canonicalView (A : Matrix I K S) (B : Matrix K J S) (k : K) :
    (I → S) × (J → S) :=
  (fun i => A i k, fun j => B k j)

/-- The virtual left operand under the physical placement `k ↦ p k`. -/
def reindexLeft (p : K ≃ K) (A : Matrix I K S) : Matrix I K S :=
  fun i k => A i (p k)

/-- The virtual right operand under the same physical placement. -/
def reindexRight (p : K ≃ K) (B : Matrix K J S) : Matrix K J S :=
  fun k j => B (p k) j

/-- The virtual processor can read its entire canonical input where it runs;
this equality requires no transfer of matrix entries. -/
theorem canonicalView_reindex (p : K ≃ K) (A : Matrix I K S)
    (B : Matrix K J S) (k : K) :
    canonicalView (reindexLeft p A) (reindexRight p B) k =
      canonicalView A B (p k) := rfl

/-- The two changes of contracted coordinate cancel in the matrix product. -/
theorem inner_permutation_mul [Fintype K] [Semiring S]
    (A : Matrix I K S) (B : Matrix K J S) (p : K ≃ K) :
    reindexLeft p A * reindexRight p B = A * B := by
  ext i j
  exact Equiv.sum_comp p (fun k => A i k * B k j)

end MatrixInputs

section Rounds

variable {Node Payload : Type*}

/-- Rename the other endpoint of a message, preserving its payload and silence. -/
def mapMessage (p : Node ≃ Node) : Option (Node × Payload) → Option (Node × Payload) :=
  Option.map (fun message => (p message.1, message.2))

@[simp] theorem mapMessage_none (p : Node ≃ Node) :
    mapMessage (Payload := Payload) p none = none := rfl

@[simp] theorem mapMessage_some (p : Node ≃ Node) (k : Node) (v : Payload) :
    mapMessage p (some (k, v)) = some (p k, v) := rfl

theorem mapMessage_eq_some_iff (p : Node ≃ Node) (message : Option (Node × Payload))
    (k : Node) (v : Payload) :
    mapMessage p message = some (k, v) ↔ message = some (p.symm k, v) := by
  cases message with
  | none => simp
  | some message =>
    rcases message with ⟨sender, payload⟩
    simp [Equiv.apply_eq_iff_eq_symm_apply]

/-- A complete synchronous communication round. Outgoing pairs contain a
destination; incoming pairs contain a sender. Each optional function permits
at most one message, and `delivered` equates the two records exactly. -/
structure LegalRound (Node Payload : Type*) where
  outgoing : Node → Option (Node × Payload)
  incoming : Node → Option (Node × Payload)
  delivered : ∀ sender receiver payload,
    outgoing sender = some (receiver, payload) ↔
      incoming receiver = some (sender, payload)

namespace LegalRound

/-- The outgoing representation gives a unique destination and payload. -/
theorem outgoing_unique (round : LegalRound Node Payload)
    {sender receiver₁ receiver₂ : Node} {payload₁ payload₂ : Payload}
    (h₁ : round.outgoing sender = some (receiver₁, payload₁))
    (h₂ : round.outgoing sender = some (receiver₂, payload₂)) :
    receiver₁ = receiver₂ ∧ payload₁ = payload₂ := by
  exact Prod.mk.inj (Option.some.inj (h₁.symm.trans h₂))

/-- Exact delivery and the incoming representation forbid two distinct sends
to the same receiver in a round. -/
theorem incoming_unique (round : LegalRound Node Payload)
    {sender₁ sender₂ receiver : Node} {payload₁ payload₂ : Payload}
    (h₁ : round.outgoing sender₁ = some (receiver, payload₁))
    (h₂ : round.outgoing sender₂ = some (receiver, payload₂)) :
    sender₁ = sender₂ ∧ payload₁ = payload₂ := by
  have h₁' := (round.delivered sender₁ receiver payload₁).mp h₁
  have h₂' := (round.delivered sender₂ receiver payload₂).mp h₂
  exact Prod.mk.inj (Option.some.inj (h₁'.symm.trans h₂'))

/-- Run virtual processor `k` at physical processor `p k`. Both message
directions are conjugated, so sender names in observations change as well. -/
def relabel (round : LegalRound Node Payload) (p : Node ≃ Node) :
    LegalRound Node Payload where
  outgoing physical := mapMessage p (round.outgoing (p.symm physical))
  incoming physical := mapMessage p (round.incoming (p.symm physical))
  delivered sender receiver payload := by
    simp only [mapMessage_eq_some_iff]
    exact round.delivered (p.symm sender) (p.symm receiver) payload

@[simp] theorem relabel_outgoing (round : LegalRound Node Payload)
    (p : Node ≃ Node) (k : Node) :
    (round.relabel p).outgoing (p k) = mapMessage p (round.outgoing k) := by
  simp [relabel]

/-- The physical incoming observation has precisely the renamed virtual sender. -/
@[simp] theorem relabel_incoming (round : LegalRound Node Payload)
    (p : Node ≃ Node) (k : Node) :
    (round.relabel p).incoming (p k) = mapMessage p (round.incoming k) := by
  simp [relabel]

/-- In particular, processor relabeling neither creates nor erases silence. -/
theorem relabel_silence (round : LegalRound Node Payload)
    (p : Node ≃ Node) (k : Node) :
    (round.relabel p).incoming (p k) = none ↔ round.incoming k = none := by
  simp [relabel, mapMessage]

/-- Every concrete delivered message has the claimed physical endpoints. -/
theorem relabel_delivery (round : LegalRound Node Payload)
    (p : Node ≃ Node) (sender receiver : Node) (payload : Payload)
    (h : round.outgoing sender = some (receiver, payload)) :
    (round.relabel p).outgoing (p sender) = some (p receiver, payload) ∧
      (round.relabel p).incoming (p receiver) = some (p sender, payload) := by
  rw [relabel_outgoing, relabel_incoming, h,
    (round.delivered sender receiver payload).mp h]
  exact ⟨rfl, rfl⟩

/-- If self-messages are excluded by the network convention, relabeling also
preserves that additional restriction. -/
theorem relabel_no_self_send (round : LegalRound Node Payload)
    (p : Node ≃ Node)
    (h : ∀ k payload, round.outgoing k ≠ some (k, payload)) :
    ∀ k payload, (round.relabel p).outgoing k ≠ some (k, payload) := by
  intro k payload hk
  exact h (p.symm k) payload
    ((mapMessage_eq_some_iff p _ k payload).mp hk)

/-- For any fixed number of legal virtual rounds, the complete physical
transcript is the pointwise renamed virtual transcript. -/
theorem relabel_transcript {rounds : Nat}
    (trace : Fin rounds → LegalRound Node Payload) (p : Node ≃ Node) (k : Node) :
    (fun t => ((trace t).relabel p).incoming (p k)) =
      (fun t => mapMessage p ((trace t).incoming k)) := by
  funext t
  exact (trace t).relabel_incoming p k

end LegalRound

end Rounds

section OutputComposition

variable {I K J S : Type*}

/-- Node relabeling changes the owner, without changing matrix coordinates. -/
def physicalOwner (p : K ≃ K) (owner : I → J → K) : I → J → K :=
  fun i j => p (owner i j)

/-- Every ownership fiber is exactly transported to the permuted node. This
identifies the new load profile without assuming that the old one is balanced. -/
theorem physicalOwner_eq_iff (p : K ≃ K) (owner : I → J → K)
    (i : I) (j : J) (k : K) :
    physicalOwner p owner i j = p k ↔ owner i j = k := by
  exact p.injective.eq_iff

/-- The physical copy of a virtual result is stored where that virtual node runs. -/
def physicalResult (p : K ≃ K) (result : K → Matrix I J S) : K → Matrix I J S :=
  fun physical => result (p.symm physical)

/-- Correctness of one oracle execution transfers to the original product and
the permuted physical owner. No balance premise or conclusion is built in. -/
theorem reindexed_call_correct [Fintype K] [Semiring S]
    (p : K ≃ K) (owner : I → J → K) (A : Matrix I K S) (B : Matrix K J S)
    (result : K → Matrix I J S)
    (correct : ∀ i j, result (owner i j) i j =
      (reindexLeft p A * reindexRight p B) i j) :
    ∀ i j, physicalResult p result (physicalOwner p owner i j) i j = (A * B) i j := by
  intro i j
  simpa [physicalResult, physicalOwner, inner_permutation_mul] using correct i j

/-- A fixed-owner oracle correct for every input supplies the preceding
execution premise on the actual reindexed operands. -/
theorem canonical_oracle_call_correct [Fintype K] [Semiring S]
    (owner : I → J → K)
    (oracle : Matrix I K S → Matrix K J S → K → Matrix I J S)
    (correct : ∀ A B i j, oracle A B (owner i j) i j = (A * B) i j)
    (p : K ≃ K) (A : Matrix I K S) (B : Matrix K J S) :
    ∀ i j,
      physicalResult p (oracle (reindexLeft p A) (reindexRight p B))
        (physicalOwner p owner i j) i j = (A * B) i j := by
  exact reindexed_call_correct p owner A B _
    (correct (reindexLeft p A) (reindexRight p B))

end OutputComposition

end RectangularMM.CanonicalDND
