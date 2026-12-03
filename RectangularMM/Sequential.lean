module

public import RectangularMM.Network

@[expose] public section

/-! # Sequential composition of actual distributed programs
The next phase receives only the preceding output at the same processor.
There is no free transfer between processors at a phase boundary.
-/

namespace RectangularMM.Network.Program

variable {Node View State₁ State₂ Payload Output₁ Output₂ : Type*} {r s : ℕ}

namespace Execution

/-- Extend a finite state trajectory by retaining its final state. -/
def atTime {program : Program Node View State₁ Payload Output₁ r}
    {views : Node → View} (execution : program.Execution views) (time : ℕ) (node : Node) :
    State₁ := execution.state ⟨min time r, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ node

@[simp] theorem atTime_zero {program : Program Node View State₁ Payload Output₁ r}
    {views : Node → View} (execution : program.Execution views) (node : Node) :
    execution.atTime 0 node = program.init node (views node) := by
  simpa [atTime] using execution.initial node

theorem atTime_fin {program : Program Node View State₁ Payload Output₁ r}
    {views : Node → View} (execution : program.Execution views)
    (time : Fin (r + 1)) (node : Node) :
    execution.atTime time.val node = execution.state time node := by
  simp only [atTime, Nat.min_eq_left (by omega : time.val ≤ r)]

theorem atTime_ge {program : Program Node View State₁ Payload Output₁ r}
    {views : Node → View} (execution : program.Execution views)
    (time : ℕ) (h : r ≤ time) (node : Node) :
    execution.atTime time node = execution.state (Fin.last r) node := by
  simp only [atTime, Nat.min_eq_right h]
  exact congrArg (fun i => execution.state i node) (Fin.ext rfl)

theorem atTime_step {program : Program Node View State₁ Payload Output₁ r}
    {views : Node → View} (execution : program.Execution views)
    (time : Fin r) (node : Node) :
    execution.atTime (time.val + 1) node =
      program.step time node (execution.atTime time.val node)
        ((execution.traffic time).incoming node) := by
  simpa only [← execution.atTime_fin time.succ node,
    ← execution.atTime_fin time.castSucc node, Fin.val_succ, Fin.val_castSucc]
    using execution.transition time node

@[simp] theorem finish_atTime {program : Program Node View State₁ Payload Output₁ r}
    {views : Node → View} (execution : program.Execution views) (node : Node) :
    program.finish node (execution.atTime r node) = execution.output node := by
  rw [execution.atTime_ge r le_rfl]
  rfl

end Execution

/-- Execute the first program, initialize the second from each processor's own
first output, then execute the second. The public phase clock costs no messages. -/
def seq (first : Program Node View State₁ Payload Output₁ r)
    (second : Program Node Output₁ State₂ Payload Output₂ s) :
    Program Node View (State₁ × State₂) Payload Output₂ (r + s) where
  init node view :=
    let initial := first.init node view
    (initial, second.init node (first.finish node initial))
  send time node state :=
    if h : time.val < r then first.send ⟨time.val, h⟩ node state.1
    else second.send ⟨time.val - r, by omega⟩ node state.2
  step time node state incoming :=
    if h : time.val < r then
      let next := first.step ⟨time.val, h⟩ node state.1 incoming
      (next, if time.val + 1 = r then second.init node (first.finish node next) else state.2)
    else (state.1, second.step ⟨time.val - r, by omega⟩ node state.2 incoming)
  finish node state := second.finish node state.2

namespace Execution

variable {first : Program Node View State₁ Payload Output₁ r}
    {second : Program Node Output₁ State₂ Payload Output₂ s} {views : Node → View}

/-- The concrete combined state; the second phase is initialized locally at
its boundary, including the case of a zero-round first phase. -/
def seqState (firstRun : first.Execution views)
    (secondRun : second.Execution firstRun.output) (time : ℕ) (node : Node) :
    State₁ × State₂ :=
  (firstRun.atTime time node,
    if time < r then second.init node (first.finish node (first.init node (views node)))
    else secondRun.atTime (time - r) node)

def seqTraffic (firstRun : first.Execution views)
    (secondRun : second.Execution firstRun.output) (time : Fin (r + s)) :
    CanonicalDND.LegalRound Node Payload :=
  if h : time.val < r then firstRun.traffic ⟨time.val, h⟩
  else secondRun.traffic ⟨time.val - r, by omega⟩

theorem seqState_initial (firstRun : first.Execution views)
    (secondRun : second.Execution firstRun.output) (node : Node) :
    firstRun.seqState secondRun 0 node = (first.seq second).init node (views node) := by
  by_cases hr : 0 < r
  · simp [seqState, seq, hr]
  · have hz : r = 0 := by omega
    have hout : firstRun.output node = first.finish node (first.init node (views node)) := by
      simpa [hz] using (firstRun.finish_atTime node).symm
    simp [seqState, seq, hz, hout]

theorem seqState_outgoing (firstRun : first.Execution views)
    (secondRun : second.Execution firstRun.output) (time : Fin (r + s)) (node : Node) :
    (firstRun.seqTraffic secondRun time).outgoing node =
      (first.seq second).send time node (firstRun.seqState secondRun time.val node) := by
  by_cases h : time.val < r
  · simpa [seqTraffic, seqState, seq, h, atTime, Nat.min_eq_left (Nat.le_of_lt h)]
      using firstRun.outgoing ⟨time.val, h⟩ node
  · have ht : time.val - r < s := by omega
    simpa [seqTraffic, seqState, seq, h, atTime, Nat.min_eq_left (Nat.le_of_lt ht)]
      using secondRun.outgoing ⟨time.val - r, ht⟩ node

theorem seqState_step (firstRun : first.Execution views)
    (secondRun : second.Execution firstRun.output) (time : Fin (r + s)) (node : Node) :
    firstRun.seqState secondRun (time.val + 1) node =
      (first.seq second).step time node (firstRun.seqState secondRun time.val node)
        ((firstRun.seqTraffic secondRun time).incoming node) := by
  by_cases h : time.val < r
  · have hstep := firstRun.atTime_step ⟨time.val, h⟩ node
    by_cases boundary : time.val + 1 = r
    · have hout := firstRun.finish_atTime node
      simp only [seqState, seq, seqTraffic, h, dite_true, ite_true]
      rw [hstep]
      simp [boundary, ← hstep, hout]
    · have hnext : time.val + 1 < r := by omega
      simp [seqState, seq, seqTraffic, h, hnext, boundary, hstep]
  · have ht : time.val - r < s := by omega
    have hnext : ¬ time.val + 1 < r := by omega
    have hsub : time.val + 1 - r = (time.val - r) + 1 := by omega
    have hstep := secondRun.atTime_step ⟨time.val - r, ht⟩ node
    simp [seqState, seq, seqTraffic, h, hnext, hsub,
      firstRun.atTime_ge time.val (by omega),
      firstRun.atTime_ge (time.val + 1) (by omega), hstep]

/-- Compose two legal executions with exactly the sum of their round counts. -/
def seq (firstRun : first.Execution views)
    (secondRun : second.Execution firstRun.output) : (first.seq second).Execution views where
  state time := firstRun.seqState secondRun time.val
  traffic := firstRun.seqTraffic secondRun
  initial := firstRun.seqState_initial secondRun
  outgoing time node := firstRun.seqState_outgoing secondRun time node
  noSelfSend time node payload := by
    by_cases h : time.val < r
    · simpa [seqTraffic, h] using firstRun.noSelfSend ⟨time.val, h⟩ node payload
    · simpa [seqTraffic, h] using secondRun.noSelfSend ⟨time.val - r, by omega⟩ node payload
  transition time node := firstRun.seqState_step secondRun time node

@[simp] theorem seq_output (firstRun : first.Execution views)
    (secondRun : second.Execution firstRun.output) (node : Node) :
    (firstRun.seq secondRun).output node = secondRun.output node := by
  change second.finish node ((firstRun.seqState secondRun (r + s) node).2) = _
  simp [seqState, secondRun.finish_atTime]

end Execution
end RectangularMM.Network.Program
