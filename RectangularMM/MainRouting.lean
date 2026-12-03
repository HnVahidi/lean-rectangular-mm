module

public import RectangularMM.PaperRouting

@[expose] public section

/-! # Compact operational online-redistribution statement
Private records contain destinations and values only. The concrete protocol
generates occurrence labels locally; its internal state and tagged payload
representation are existentially packaged with the proved word budget.
-/

universe u

namespace RectangularMM.MainRouting

/-- Paper Lemma 15 with all protocol conclusions visible and the implementation
types hidden. Only a pure, fixed key-sorting network is a cited prerequisite.
One code is chosen before every possible private input distribution. -/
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
  obtain ⟨State, code, hrounds, hword, hcorrect⟩ :=
    PaperRouting.exists_routing_program hn hb hbpoly hvalues layers hkeys
  exact ⟨PaperRouting.rounds (Value := Value) hb layers, State, PaperRouting.Payload n b Value,
    inferInstance, code, hrounds, hword, hcorrect⟩

end RectangularMM.MainRouting
