module
public import RectangularMM.StaticRouting
public import RectangularMM.CanonicalDND
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Data.Nat.Basic

/-!
# Online redistribution after sorting

A destination-sorted array is stored in consecutive blocks of size `b`.
Position `r` is sent in round `r % b`. The source bound follows from
quotient/remainder uniqueness; the receiver bound follows from monotonicity
and the actual destination-fiber cardinality bound.

The last destination key represents padding. Real occurrences retain their
own labels even when payload values coincide. These are finite scheduling
and delivery results, not a sorting-network existence theorem or an
asymptotic global-protocol theorem.
-/

@[expose] public section

namespace RectangularMM.OnlineRouting

/-- A sorted position is physically stored in its consecutive block. -/
def blockOwner {n b : ℕ} (hb : 0 < b) (r : Fin (n * b)) : Fin n :=
  ⟨r.val / b, (Nat.div_lt_iff_lt_mul hb).mpr r.isLt⟩

/-- Each source sends the value at the same local position in this round. -/
def deliveryTime {n b : ℕ} (hb : 0 < b) (r : Fin (n * b)) : Fin b :=
  ⟨r.val % b, Nat.mod_lt _ hb⟩

/-- Two distinct, ordered positions with the same remainder are at least
one whole block apart. -/
theorem add_block_le_of_same_remainder {i j b : ℕ}
    (hij : i < j) (hmod : i % b = j % b) : i + b ≤ j := by
  have hi := Nat.mod_add_div i b
  have hj := Nat.mod_add_div j b
  have hquot : i / b ≤ j / b := Nat.div_le_div_right (Nat.le_of_lt hij)
  by_cases heq : i / b = j / b
  · rw [heq, hmod] at hi
    omega
  · have hstep : i / b + 1 ≤ j / b := by omega
    have hmul := Nat.mul_le_mul_left b hstep
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega

/-- If equal keys in a sorted array are separated by at least a whole
block, their destination fiber contains at least `b+1` positions. -/
theorem block_succ_le_fiber_card {m b : ℕ} {Key : Type*} [LinearOrder Key]
    (key : Fin m → Key) (hmono : Monotone key)
    {i j : Fin m} (hkey : key i = key j) (hgap : i.val + b ≤ j.val) :
    b + 1 ≤ (Finset.univ.filter (fun r => key r = key i)).card := by
  classical
  let position (k : Fin (b + 1)) : Fin m :=
    ⟨i.val + k.val, by have := k.isLt; have := j.isLt; omega⟩
  have hsame (k : Fin (b + 1)) : key (position k) = key i := by
    have hlo : i ≤ position k := by change i.val ≤ i.val + k.val; omega
    have hhi : position k ≤ j := by
      change i.val + k.val ≤ j.val
      have := k.isLt
      omega
    exact le_antisymm ((hmono hhi).trans_eq hkey.symm) (hmono hlo)
  let embed : Fin (b + 1) →
      ↥(Finset.univ.filter (fun r => key r = key i)) :=
    fun k => ⟨position k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsame k⟩⟩
  have hinjective : Function.Injective embed := by
    intro k l h
    apply Fin.ext
    have heq := congrArg (fun p => p.val.val) h
    change i.val + k.val = i.val + l.val at heq
    omega
  have hcard := Fintype.card_le_of_injective embed hinjective
  simpa only [Fintype.card_fin, Fintype.card_coe] using hcard

/-- Equal destination keys with a bounded fiber cannot collide in one
remainder round. Sortedness, rather than a schedule-legality premise,
supplies the receiver-side argument. -/
theorem eq_of_same_key_same_remainder {m b : ℕ} {Key : Type*}
    [LinearOrder Key] (key : Fin m → Key) (hmono : Monotone key)
    {i j : Fin m} (hkey : key i = key j)
    (hcard : (Finset.univ.filter (fun r => key r = key i)).card ≤ b)
    (hmod : i.val % b = j.val % b) : i = j := by
  classical
  by_cases heq : i = j
  · exact heq
  rcases lt_or_gt_of_ne heq with hij | hji
  · have hgap := add_block_le_of_same_remainder hij hmod
    have hlarge := block_succ_le_fiber_card key hmono hkey hgap
    omega
  · have hgap := add_block_le_of_same_remainder hji hmod.symm
    have hlarge := block_succ_le_fiber_card key hmono hkey.symm hgap
    have hcard' : (Finset.univ.filter (fun r => key r = key j)).card ≤ b := by
      simpa only [hkey] using hcard
    omega

/-- Padding has key `n`; real destinations have keys strictly below it. -/
abbrev RealPosition {n b : ℕ} (key : Fin (n * b) → Fin (n + 1)) :=
  {r : Fin (n * b) // (key r).val < n}

/-- The genuine physical destination of a real sorted occurrence. -/
def destination {n b : ℕ} (key : Fin (n * b) → Fin (n + 1))
    (p : RealPosition key) : Fin n :=
  ⟨(key p.val).val, p.property⟩

/-- The remainder schedule is legal on all real positions. Dummy positions
are not packets. Local copies may subsequently be removed from traffic. -/
theorem sorted_schedule_legal {n b : ℕ} (hb : 0 < b)
    (key : Fin (n * b) → Fin (n + 1)) (hmono : Monotone key)
    (hload : ∀ v : Fin n,
      (Finset.univ.filter (fun r => key r = v.castSucc)).card ≤ b) :
    StaticRouting.LegalOn Finset.univ
      (fun p : RealPosition key => blockOwner hb p.val)
      (destination key) (fun p : RealPosition key => deliveryTime hb p.val) := by
  classical
  intro p _hp q _hq htime hconflict
  have hmod : p.val.val % b = q.val.val % b := congrArg Fin.val htime
  apply Subtype.ext
  rcases hconflict with hsource | hdest
  · apply Fin.ext
    have hdiv : p.val.val / b = q.val.val / b := congrArg Fin.val hsource
    have hp := Nat.mod_add_div p.val.val b
    have hq := Nat.mod_add_div q.val.val b
    rw [hdiv, hmod] at hp
    omega
  · have hkey : key p.val = key q.val := by
      apply Fin.ext
      exact congrArg (fun v : Fin n => v.val) hdest
    have hreal : key p.val = (destination key p).castSucc := by
      apply Fin.ext
      rfl
    have hcard : (Finset.univ.filter (fun r => key r = key p.val)).card ≤ b := by
      simpa only [hreal] using hload (destination key p)
    exact eq_of_same_key_same_remainder key hmono hkey hcard hmod

section Delivery

variable {Packet Node Payload : Type*} [Fintype Packet]

/-- Choose the unique occurrence satisfying a finite routing predicate,
or return silence if there is none. Uniqueness is proved at each use. -/
noncomputable def selectPacket (pred : Packet → Prop) : Option Packet := by
  classical
  exact if h : ∃ p, pred p then some (Classical.choose h) else none

theorem selectPacket_eq_some_iff (pred : Packet → Prop)
    (hunique : ∀ p q, pred p → pred q → p = q) (p : Packet) :
    selectPacket pred = some p ↔ pred p := by
  classical
  unfold selectPacket
  split_ifs with hex
  · constructor
    · intro h
      have heq := Option.some.inj h
      simpa only [heq] using Classical.choose_spec hex
    · intro hp
      exact congrArg some (hunique _ _ (Classical.choose_spec hex) hp)
  · constructor
    · intro h
      cases h
    · intro hp
      exact False.elim (hex ⟨p, hp⟩)

theorem selectPacket_map_eq_some_iff {Value : Type*}
    (pred : Packet → Prop) (hunique : ∀ p q, pred p → pred q → p = q)
    (f : Packet → Value) (v : Value) :
    (selectPacket pred).map f = some v ↔ ∃ p, pred p ∧ f p = v := by
  rw [Option.map_eq_some_iff]
  simp_rw [selectPacket_eq_some_iff pred hunique]

def outgoingPred {rounds : ℕ}
    (source destination : Packet → Node) (time : Packet → Fin rounds)
    (t : Fin rounds) (node : Node) (p : Packet) : Prop :=
  time p = t ∧ source p = node ∧ source p ≠ destination p

def incomingPred {rounds : ℕ}
    (source destination : Packet → Node) (time : Packet → Fin rounds)
    (t : Fin rounds) (node : Node) (p : Packet) : Prop :=
  time p = t ∧ destination p = node ∧ source p ≠ destination p

theorem outgoingPred_unique {rounds : ℕ}
    (source destination : Packet → Node) (time : Packet → Fin rounds)
    (hlegal : StaticRouting.LegalOn Finset.univ source destination time)
    (t : Fin rounds) (node : Node) :
    ∀ p q, outgoingPred source destination time t node p →
      outgoingPred source destination time t node q → p = q := by
  intro p q hp hq
  exact hlegal p (Finset.mem_univ _) q (Finset.mem_univ _)
    (hp.1.trans hq.1.symm) (Or.inl (hp.2.1.trans hq.2.1.symm))

theorem incomingPred_unique {rounds : ℕ}
    (source destination : Packet → Node) (time : Packet → Fin rounds)
    (hlegal : StaticRouting.LegalOn Finset.univ source destination time)
    (t : Fin rounds) (node : Node) :
    ∀ p q, incomingPred source destination time t node p →
      incomingPred source destination time t node q → p = q := by
  intro p q hp hq
  exact hlegal p (Finset.mem_univ _) q (Finset.mem_univ _)
    (hp.1.trans hq.1.symm) (Or.inr (hp.2.1.trans hq.2.1.symm))

noncomputable def scheduleOutgoing {rounds : ℕ}
    (source destination : Packet → Node) (time : Packet → Fin rounds)
    (value : Packet → Payload) (t : Fin rounds) (node : Node) :
    Option (Node × (Packet × Payload)) :=
  (selectPacket (outgoingPred source destination time t node)).map
    (fun p => (destination p, (p, value p)))

noncomputable def scheduleIncoming {rounds : ℕ}
    (source destination : Packet → Node) (time : Packet → Fin rounds)
    (value : Packet → Payload) (t : Fin rounds) (node : Node) :
    Option (Node × (Packet × Payload)) :=
  (selectPacket (incomingPred source destination time t node)).map
    (fun p => (source p, (p, value p)))

theorem scheduleOutgoing_eq_some_iff {rounds : ℕ}
    (source destination : Packet → Node) (time : Packet → Fin rounds)
    (hlegal : StaticRouting.LegalOn Finset.univ source destination time)
    (value : Packet → Payload) (t : Fin rounds) (sender receiver : Node)
    (p : Packet) (v : Payload) :
    scheduleOutgoing source destination time value t sender = some (receiver, (p, v)) ↔
      time p = t ∧ source p = sender ∧ destination p = receiver ∧
        source p ≠ destination p ∧ value p = v := by
  unfold scheduleOutgoing
  rw [selectPacket_map_eq_some_iff _ (outgoingPred_unique source destination time hlegal t sender)]
  constructor
  · rintro ⟨q, hq, heq⟩
    have hlabel := congrArg (fun x : Node × (Packet × Payload) => x.2.1) heq
    change q = p at hlabel
    subst q
    have hreceiver := congrArg Prod.fst heq
    have hvalue := congrArg (fun x : Node × (Packet × Payload) => x.2.2) heq
    exact ⟨hq.1, hq.2.1, hreceiver, hq.2.2, hvalue⟩
  · rintro ⟨ht, hs, hd, hr, hv⟩
    exact ⟨p, ⟨ht, hs, hr⟩, by simp only [hd, hv]⟩

theorem scheduleIncoming_eq_some_iff {rounds : ℕ}
    (source destination : Packet → Node) (time : Packet → Fin rounds)
    (hlegal : StaticRouting.LegalOn Finset.univ source destination time)
    (value : Packet → Payload) (t : Fin rounds) (sender receiver : Node)
    (p : Packet) (v : Payload) :
    scheduleIncoming source destination time value t receiver = some (sender, (p, v)) ↔
      time p = t ∧ destination p = receiver ∧ source p = sender ∧
        source p ≠ destination p ∧ value p = v := by
  unfold scheduleIncoming
  rw [selectPacket_map_eq_some_iff _ (incomingPred_unique source destination time hlegal t receiver)]
  constructor
  · rintro ⟨q, hq, heq⟩
    have hlabel := congrArg (fun x : Node × (Packet × Payload) => x.2.1) heq
    change q = p at hlabel
    subst q
    have hsender := congrArg Prod.fst heq
    have hvalue := congrArg (fun x : Node × (Packet × Payload) => x.2.2) heq
    exact ⟨hq.1, hq.2.1, hsender, hq.2.2, hvalue⟩
  · rintro ⟨ht, hd, hs, hr, hv⟩
    exact ⟨p, ⟨ht, hd, hr⟩, by simp only [hs, hv]⟩

/-- This adapter turns an already verified schedule into complete
message records. The public sorted-array construction derives that schedule
from sortedness and destination loads. -/
noncomputable def roundsFromSchedule {rounds : ℕ}
    (source destination : Packet → Node) (time : Packet → Fin rounds)
    (hlegal : StaticRouting.LegalOn Finset.univ source destination time)
    (value : Packet → Payload) (t : Fin rounds) :
    CanonicalDND.LegalRound Node (Packet × Payload) where
  outgoing := scheduleOutgoing source destination time value t
  incoming := scheduleIncoming source destination time value t
  delivered sender receiver message := by
    rcases message with ⟨p, v⟩
    rw [scheduleOutgoing_eq_some_iff source destination time hlegal,
      scheduleIncoming_eq_some_iff source destination time hlegal]
    constructor
    · rintro ⟨ht, hs, hd, hr, hv⟩
      exact ⟨ht, hd, hs, hr, hv⟩
    · rintro ⟨ht, hd, hs, hr, hv⟩
      exact ⟨ht, hs, hd, hr, hv⟩

end Delivery

/-- Actual network messages in the remainder round. Labels distinguish equal
values. A position already at its destination is retained locally and is not
sent to the same machine. -/
noncomputable def sortedDeliveryRound {n b : ℕ} {Payload : Type*}
    (hb : 0 < b) (key : Fin (n * b) → Fin (n + 1))
    (hmono : Monotone key)
    (hload : ∀ v : Fin n,
      (Finset.univ.filter (fun r => key r = v.castSucc)).card ≤ b)
    (value : RealPosition key → Payload) (t : Fin b) :
    CanonicalDND.LegalRound (Fin n) (RealPosition key × Payload) :=
  roundsFromSchedule
    (fun p => blockOwner hb p.val) (destination key)
    (fun p => deliveryTime hb p.val)
    (sorted_schedule_legal hb key hmono hload) value t

/-- An outgoing message records exactly its occurrence label, unchanged value,
proper destination, and unique scheduled time. Local copies are excluded. -/
theorem sorted_outgoing_iff {n b : ℕ} {Payload : Type*}
    (hb : 0 < b) (key : Fin (n * b) → Fin (n + 1))
    (hmono : Monotone key)
    (hload : ∀ v : Fin n,
      (Finset.univ.filter (fun r => key r = v.castSucc)).card ≤ b)
    (value : RealPosition key → Payload) (t : Fin b)
    (sender receiver : Fin n) (p : RealPosition key) (v : Payload) :
    (sortedDeliveryRound hb key hmono hload value t).outgoing sender =
        some (receiver, (p, v)) ↔
      deliveryTime hb p.val = t ∧ blockOwner hb p.val = sender ∧
        destination key p = receiver ∧
        blockOwner hb p.val ≠ destination key p ∧ value p = v := by
  exact scheduleOutgoing_eq_some_iff _ _ _
    (sorted_schedule_legal hb key hmono hload) _ _ _ _ _ _

/-- Incoming messages preserve both the actual sending machine and the
original value of the labelled occurrence. The equivalence excludes
fabricated messages as well as dropped scheduled packets. -/
theorem sorted_incoming_iff {n b : ℕ} {Payload : Type*}
    (hb : 0 < b) (key : Fin (n * b) → Fin (n + 1))
    (hmono : Monotone key)
    (hload : ∀ v : Fin n,
      (Finset.univ.filter (fun r => key r = v.castSucc)).card ≤ b)
    (value : RealPosition key → Payload) (t : Fin b)
    (sender receiver : Fin n) (p : RealPosition key) (v : Payload) :
    (sortedDeliveryRound hb key hmono hload value t).incoming receiver =
        some (sender, (p, v)) ↔
      deliveryTime hb p.val = t ∧ destination key p = receiver ∧
        blockOwner hb p.val = sender ∧
        blockOwner hb p.val ≠ destination key p ∧ value p = v := by
  exact scheduleIncoming_eq_some_iff _ _ _
    (sorted_schedule_legal hb key hmono hload) _ _ _ _ _ _

/-- Every nonlocal real occurrence is received exactly once, carrying its
unchanged value. -/
theorem sorted_remote_delivered_once {n b : ℕ} {Payload : Type*}
    (hb : 0 < b) (key : Fin (n * b) → Fin (n + 1))
    (hmono : Monotone key)
    (hload : ∀ v : Fin n,
      (Finset.univ.filter (fun r => key r = v.castSucc)).card ≤ b)
    (value : RealPosition key → Payload) (p : RealPosition key)
    (hremote : blockOwner hb p.val ≠ destination key p) :
    ∃! t : Fin b,
      (sortedDeliveryRound hb key hmono hload value t).incoming (destination key p) =
        some (blockOwner hb p.val, (p, value p)) := by
  refine ⟨deliveryTime hb p.val, ?_, ?_⟩
  · exact (sorted_incoming_iff hb key hmono hload value _ _ _ p _).mpr
      ⟨rfl, rfl, rfl, hremote, rfl⟩
  · intro t ht
    exact ((sorted_incoming_iff hb key hmono hload value _ _ _ p _).mp ht).1.symm

/-- The constructed network never uses a forbidden self-send. -/
theorem sorted_no_self_send {n b : ℕ} {Payload : Type*}
    (hb : 0 < b) (key : Fin (n * b) → Fin (n + 1))
    (hmono : Monotone key)
    (hload : ∀ v : Fin n,
      (Finset.univ.filter (fun r => key r = v.castSucc)).card ≤ b)
    (value : RealPosition key → Payload) (t : Fin b) :
    ∀ node message,
      (sortedDeliveryRound hb key hmono hload value t).outgoing node ≠
        some (node, message) := by
  rintro node ⟨p, v⟩ h
  have hs := (sorted_outgoing_iff hb key hmono hload value t node node p v).mp h
  exact hs.2.2.2.1 (hs.2.1.trans hs.2.2.1.symm)

/-- Values whose current block is already their destination are available as
local copies; no network transmission is required. -/
def localCopy {n b : ℕ} {Payload : Type*} (hb : 0 < b)
    (key : Fin (n * b) → Fin (n + 1)) (value : RealPosition key → Payload)
    (node : Fin n) (p : RealPosition key) : Option Payload :=
  if blockOwner hb p.val = node ∧ destination key p = node then some (value p) else none

theorem localCopy_at_destination {n b : ℕ} {Payload : Type*}
    (hb : 0 < b) (key : Fin (n * b) → Fin (n + 1))
    (value : RealPosition key → Payload) (p : RealPosition key)
    (hlocal : blockOwner hb p.val = destination key p) :
    localCopy hb key value (destination key p) p = some (value p) := by
  simp [localCopy, hlocal]

/-- Padding cannot designate a real packet. -/
theorem dummy_not_real {n b : ℕ}
    (key : Fin (n * b) → Fin (n + 1)) (r : Fin (n * b))
    (hdummy : key r = Fin.last n) : ¬ (key r).val < n := by
  simp only [hdummy, Fin.val_last, lt_self_iff_false, not_false_eq_true]

/-- The local-copy action occurs in the same assigned round as an ordinary
send, but does not use a network port. -/
def localDelivery {n b : ℕ} {Payload : Type*} (hb : 0 < b)
    (key : Fin (n * b) → Fin (n + 1)) (value : RealPosition key → Payload)
    (t : Fin b) (node : Fin n) (p : RealPosition key) : Option Payload :=
  if deliveryTime hb p.val = t ∧ blockOwner hb p.val = node ∧ destination key p = node
  then some (value p) else none

theorem localDelivery_iff {n b : ℕ} {Payload : Type*} (hb : 0 < b)
    (key : Fin (n * b) → Fin (n + 1)) (value : RealPosition key → Payload)
    (t : Fin b) (node : Fin n) (p : RealPosition key) (v : Payload) :
    localDelivery hb key value t node p = some v ↔
      deliveryTime hb p.val = t ∧ blockOwner hb p.val = node ∧
        destination key p = node ∧ value p = v := by
  unfold localDelivery
  split_ifs with h
  · simp only [Option.some.injEq]
    constructor
    · intro hv
      exact ⟨h.1, h.2.1, h.2.2, hv⟩
    · rintro ⟨_, _, _, hv⟩
      exact hv
  · constructor
    · intro hbad
      cases hbad
    · rintro ⟨ht, hs, hd, _⟩
      exact False.elim (h ⟨ht, hs, hd⟩)

/-- A labelled occurrence is delivered either by the actual incoming message
or by the scheduled local-copy action. -/
def deliveryEvent {n b : ℕ} {Payload : Type*}
    (hb : 0 < b) (key : Fin (n * b) → Fin (n + 1))
    (hmono : Monotone key)
    (hload : ∀ v : Fin n,
      (Finset.univ.filter (fun r => key r = v.castSucc)).card ≤ b)
    (value : RealPosition key → Payload) (t : Fin b)
    (node : Fin n) (p : RealPosition key) (v : Payload) : Prop :=
  (sortedDeliveryRound hb key hmono hload value t).incoming node =
      some (blockOwner hb p.val, (p, v)) ∨
    localDelivery hb key value t node p = some v

/-- Full finite delivery specification, including local copies. It proves
the destination, value, and time of every delivery, in both directions. -/
theorem deliveryEvent_iff {n b : ℕ} {Payload : Type*}
    (hb : 0 < b) (key : Fin (n * b) → Fin (n + 1))
    (hmono : Monotone key)
    (hload : ∀ v : Fin n,
      (Finset.univ.filter (fun r => key r = v.castSucc)).card ≤ b)
    (value : RealPosition key → Payload) (t : Fin b)
    (node : Fin n) (p : RealPosition key) (v : Payload) :
    deliveryEvent hb key hmono hload value t node p v ↔
      deliveryTime hb p.val = t ∧ destination key p = node ∧ value p = v := by
  constructor
  · intro h
    rcases h with hnetwork | hlocal
    · have hs := (sorted_incoming_iff hb key hmono hload value t _ node p v).mp hnetwork
      exact ⟨hs.1, hs.2.1, hs.2.2.2.2⟩
    · have hs := (localDelivery_iff hb key value t node p v).mp hlocal
      exact ⟨hs.1, hs.2.2.1, hs.2.2.2⟩
  · rintro ⟨ht, hd, hv⟩
    by_cases hlocal : blockOwner hb p.val = destination key p
    · exact Or.inr ((localDelivery_iff hb key value t node p v).mpr
        ⟨ht, hlocal.trans hd, hd, hv⟩)
    · exact Or.inl ((sorted_incoming_iff hb key hmono hload value t _ node p v).mpr
        ⟨ht, hd, rfl, hlocal, hv⟩)

/-- Every real occurrence, whether remote or local, is delivered exactly once
with its original value. -/
theorem sorted_delivered_once {n b : ℕ} {Payload : Type*}
    (hb : 0 < b) (key : Fin (n * b) → Fin (n + 1))
    (hmono : Monotone key)
    (hload : ∀ v : Fin n,
      (Finset.univ.filter (fun r => key r = v.castSucc)).card ≤ b)
    (value : RealPosition key → Payload) (p : RealPosition key) :
    ∃! t : Fin b,
      deliveryEvent hb key hmono hload value t (destination key p) p (value p) := by
  refine ⟨deliveryTime hb p.val, ?_, ?_⟩
  · exact (deliveryEvent_iff hb key hmono hload value _ _ _ _).mpr ⟨rfl, rfl, rfl⟩
  · intro t ht
    exact ((deliveryEvent_iff hb key hmono hload value _ _ _ _).mp ht).1.symm

section Permutation

/-- A sorting permutation preserves the number of occurrences of each key,
including the padding key. -/
theorem reindexed_fiber_card {m : ℕ} {Key : Type*} [DecidableEq Key]
    (key : Fin m → Key) (perm : Equiv.Perm (Fin m)) (v : Key) :
    (Finset.univ.filter (fun r => key (perm r) = v)).card =
      (Finset.univ.filter (fun r => key r = v)).card := by
  classical
  let e : ↥(Finset.univ.filter (fun r => key (perm r) = v)) ≃
      ↥(Finset.univ.filter (fun r => key r = v)) :=
    { toFun := fun p => ⟨perm p.val,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp p.property).2⟩⟩
      invFun := fun p => ⟨perm.symm p.val,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa only [Equiv.apply_symm_apply] using (Finset.mem_filter.mp p.property).2⟩⟩
      left_inv := fun p => Subtype.ext (perm.symm_apply_apply p.val)
      right_inv := fun p => Subtype.ext (perm.apply_symm_apply p.val) }
  simpa only [Fintype.card_coe] using Fintype.card_congr e

/-- Sorting transports real occurrences bijectively; padding is not turned
into a real occurrence and equal-valued occurrences keep distinct labels. -/
def realPositionEquiv {n b : ℕ}
    (key : Fin (n * b) → Fin (n + 1)) (perm : Equiv.Perm (Fin (n * b))) :
    RealPosition (fun r => key (perm r)) ≃ RealPosition key where
  toFun p := ⟨perm p.val, p.property⟩
  invFun p := ⟨perm.symm p.val, by
    simpa only [Equiv.apply_symm_apply] using p.property⟩
  left_inv p := Subtype.ext (perm.symm_apply_apply p.val)
  right_inv p := Subtype.ext (perm.apply_symm_apply p.val)

/-- An explicit sorting permutation suffices to derive the complete
remainder schedule for the original occurrence labels. The load bound is on
the original input, not a separate assumption about the sorted output. -/
theorem permutation_schedule_legal {n b : ℕ}
    (hb : 0 < b) (key : Fin (n * b) → Fin (n + 1))
    (perm : Equiv.Perm (Fin (n * b)))
    (hsorted : Monotone (fun r => key (perm r)))
    (hload : ∀ v : Fin n,
      (Finset.univ.filter (fun r => key r = v.castSucc)).card ≤ b) :
    StaticRouting.LegalOn Finset.univ
      (fun p : RealPosition key => blockOwner hb (perm.symm p.val))
      (destination key)
      (fun p : RealPosition key => deliveryTime hb (perm.symm p.val)) := by
  classical
  have hload' (v : Fin n) :
      (Finset.univ.filter (fun r => key (perm r) = v.castSucc)).card ≤ b := by
    rw [reindexed_fiber_card]
    exact hload v
  have hs := sorted_schedule_legal hb (fun r => key (perm r)) hsorted hload'
  let e := realPositionEquiv key perm
  have hdest (p : RealPosition key) :
      destination (fun r => key (perm r)) (e.symm p) = destination key p := by
    apply Fin.ext
    change (key (perm (perm.symm p.val))).val = (key p.val).val
    rw [perm.apply_symm_apply]
  intro p _hp q _hq ht hc
  apply e.symm.injective
  apply hs (e.symm p) (Finset.mem_univ _) (e.symm q) (Finset.mem_univ _)
  · exact ht
  · rcases hc with hsource | hdestination
    · exact Or.inl hsource
    · exact Or.inr ((hdest p).trans (hdestination.trans (hdest q).symm))

/-- Execute the delivery part after the supplied sorting permutation.
The sorting primitive is an explicit parameter with a sortedness proof;
no external sorting theorem is asserted or axiomatized here. -/
noncomputable def afterSortingRound {n b : ℕ} {Payload : Type*}
    (hb : 0 < b) (key : Fin (n * b) → Fin (n + 1))
    (perm : Equiv.Perm (Fin (n * b)))
    (hsorted : Monotone (fun r => key (perm r)))
    (hload : ∀ v : Fin n,
      (Finset.univ.filter (fun r => key r = v.castSucc)).card ≤ b)
    (value : RealPosition key → Payload) (t : Fin b) :
    CanonicalDND.LegalRound (Fin n) (RealPosition key × Payload) :=
  roundsFromSchedule (fun p => blockOwner hb (perm.symm p.val))
    (destination key) (fun p => deliveryTime hb (perm.symm p.val))
    (permutation_schedule_legal hb key perm hsorted hload) value t

/-- Exact sender, receiver, occurrence-label, and payload specification after
sorting. Local copies are not network messages. -/
theorem afterSorting_incoming_iff {n b : ℕ} {Payload : Type*}
    (hb : 0 < b) (key : Fin (n * b) → Fin (n + 1))
    (perm : Equiv.Perm (Fin (n * b)))
    (hsorted : Monotone (fun r => key (perm r)))
    (hload : ∀ v : Fin n,
      (Finset.univ.filter (fun r => key r = v.castSucc)).card ≤ b)
    (value : RealPosition key → Payload) (t : Fin b)
    (sender receiver : Fin n) (p : RealPosition key) (v : Payload) :
    (afterSortingRound hb key perm hsorted hload value t).incoming receiver =
        some (sender, (p, v)) ↔
      deliveryTime hb (perm.symm p.val) = t ∧ destination key p = receiver ∧
        blockOwner hb (perm.symm p.val) = sender ∧
        blockOwner hb (perm.symm p.val) ≠ destination key p ∧ value p = v := by
  exact scheduleIncoming_eq_some_iff _ _ _
    (permutation_schedule_legal hb key perm hsorted hload) _ _ _ _ _ _

theorem afterSorting_outgoing_iff {n b : ℕ} {Payload : Type*}
    (hb : 0 < b) (key : Fin (n * b) → Fin (n + 1))
    (perm : Equiv.Perm (Fin (n * b)))
    (hsorted : Monotone (fun r => key (perm r)))
    (hload : ∀ v : Fin n,
      (Finset.univ.filter (fun r => key r = v.castSucc)).card ≤ b)
    (value : RealPosition key → Payload) (t : Fin b)
    (sender receiver : Fin n) (p : RealPosition key) (v : Payload) :
    (afterSortingRound hb key perm hsorted hload value t).outgoing sender =
        some (receiver, (p, v)) ↔
      deliveryTime hb (perm.symm p.val) = t ∧
        blockOwner hb (perm.symm p.val) = sender ∧ destination key p = receiver ∧
        blockOwner hb (perm.symm p.val) ≠ destination key p ∧ value p = v := by
  exact scheduleOutgoing_eq_some_iff _ _ _
    (permutation_schedule_legal hb key perm hsorted hload) _ _ _ _ _ _

/-- Every original nonlocal packet is received once with its original value,
even when many payloads are equal. -/
theorem afterSorting_remote_delivered_once {n b : ℕ} {Payload : Type*}
    (hb : 0 < b) (key : Fin (n * b) → Fin (n + 1))
    (perm : Equiv.Perm (Fin (n * b)))
    (hsorted : Monotone (fun r => key (perm r)))
    (hload : ∀ v : Fin n,
      (Finset.univ.filter (fun r => key r = v.castSucc)).card ≤ b)
    (value : RealPosition key → Payload) (p : RealPosition key)
    (hremote : blockOwner hb (perm.symm p.val) ≠ destination key p) :
    ∃! t : Fin b,
      (afterSortingRound hb key perm hsorted hload value t).incoming (destination key p) =
        some (blockOwner hb (perm.symm p.val), (p, value p)) := by
  refine ⟨deliveryTime hb (perm.symm p.val), ?_, ?_⟩
  · exact (afterSorting_incoming_iff hb key perm hsorted hload value _ _ _ _ _).mpr
      ⟨rfl, rfl, rfl, hremote, rfl⟩
  · intro t ht
    exact ((afterSorting_incoming_iff hb key perm hsorted hload value _ _ _ _ _).mp ht).1.symm

/-- Local copies after sorting are made from the original labelled value,
at that occurrence's newly assigned local slot. -/
def afterSortingLocalDelivery {n b : ℕ} {Payload : Type*} (hb : 0 < b)
    (key : Fin (n * b) → Fin (n + 1)) (perm : Equiv.Perm (Fin (n * b)))
    (value : RealPosition key → Payload)
    (t : Fin b) (node : Fin n) (p : RealPosition key) : Option Payload :=
  if deliveryTime hb (perm.symm p.val) = t ∧
      blockOwner hb (perm.symm p.val) = node ∧ destination key p = node
  then some (value p) else none

theorem afterSortingLocalDelivery_iff {n b : ℕ} {Payload : Type*} (hb : 0 < b)
    (key : Fin (n * b) → Fin (n + 1)) (perm : Equiv.Perm (Fin (n * b)))
    (value : RealPosition key → Payload)
    (t : Fin b) (node : Fin n) (p : RealPosition key) (v : Payload) :
    afterSortingLocalDelivery hb key perm value t node p = some v ↔
      deliveryTime hb (perm.symm p.val) = t ∧
        blockOwner hb (perm.symm p.val) = node ∧
        destination key p = node ∧ value p = v := by
  unfold afterSortingLocalDelivery
  split_ifs with h
  · simp only [Option.some.injEq]
    constructor
    · intro hv
      exact ⟨h.1, h.2.1, h.2.2, hv⟩
    · rintro ⟨_, _, _, hv⟩
      exact hv
  · constructor
    · intro hbad
      cases hbad
    · rintro ⟨ht, hs, hd, _⟩
      exact False.elim (h ⟨ht, hs, hd⟩)

/-- Delivery of an original occurrence, by incoming network message or by its
scheduled local copy, after the sorting permutation. -/
def afterSortingEvent {n b : ℕ} {Payload : Type*}
    (hb : 0 < b) (key : Fin (n * b) → Fin (n + 1))
    (perm : Equiv.Perm (Fin (n * b)))
    (hsorted : Monotone (fun r => key (perm r)))
    (hload : ∀ v : Fin n,
      (Finset.univ.filter (fun r => key r = v.castSucc)).card ≤ b)
    (value : RealPosition key → Payload) (t : Fin b)
    (node : Fin n) (p : RealPosition key) (v : Payload) : Prop :=
  (afterSortingRound hb key perm hsorted hload value t).incoming node =
      some (blockOwner hb (perm.symm p.val), (p, v)) ∨
    afterSortingLocalDelivery hb key perm value t node p = some v

theorem afterSortingEvent_iff {n b : ℕ} {Payload : Type*}
    (hb : 0 < b) (key : Fin (n * b) → Fin (n + 1))
    (perm : Equiv.Perm (Fin (n * b)))
    (hsorted : Monotone (fun r => key (perm r)))
    (hload : ∀ v : Fin n,
      (Finset.univ.filter (fun r => key r = v.castSucc)).card ≤ b)
    (value : RealPosition key → Payload) (t : Fin b)
    (node : Fin n) (p : RealPosition key) (v : Payload) :
    afterSortingEvent hb key perm hsorted hload value t node p v ↔
      deliveryTime hb (perm.symm p.val) = t ∧ destination key p = node ∧ value p = v := by
  constructor
  · intro h
    rcases h with hnetwork | hlocal
    · have hs := (afterSorting_incoming_iff hb key perm hsorted hload value t _ node p v).mp hnetwork
      exact ⟨hs.1, hs.2.1, hs.2.2.2.2⟩
    · have hs := (afterSortingLocalDelivery_iff hb key perm value t node p v).mp hlocal
      exact ⟨hs.1, hs.2.2.1, hs.2.2.2⟩
  · rintro ⟨ht, hd, hv⟩
    by_cases hlocal : blockOwner hb (perm.symm p.val) = destination key p
    · exact Or.inr ((afterSortingLocalDelivery_iff hb key perm value t node p v).mpr
        ⟨ht, hlocal.trans hd, hd, hv⟩)
    · exact Or.inl ((afterSorting_incoming_iff hb key perm hsorted hload value t _ node p v).mpr
        ⟨ht, hd, rfl, hlocal, hv⟩)

/-- Complete sorting-permutation composition: every original real occurrence
is delivered exactly once, at its prescribed destination, with its original
value. Padding is excluded by the occurrence type. -/
theorem afterSorting_delivered_once {n b : ℕ} {Payload : Type*}
    (hb : 0 < b) (key : Fin (n * b) → Fin (n + 1))
    (perm : Equiv.Perm (Fin (n * b)))
    (hsorted : Monotone (fun r => key (perm r)))
    (hload : ∀ v : Fin n,
      (Finset.univ.filter (fun r => key r = v.castSucc)).card ≤ b)
    (value : RealPosition key → Payload) (p : RealPosition key) :
    ∃! t : Fin b,
      afterSortingEvent hb key perm hsorted hload value t (destination key p) p (value p) := by
  refine ⟨deliveryTime hb (perm.symm p.val), ?_, ?_⟩
  · exact (afterSortingEvent_iff hb key perm hsorted hload value _ _ _ _).mpr
      ⟨rfl, rfl, rfl⟩
  · intro t ht
    exact ((afterSortingEvent_iff hb key perm hsorted hload value _ _ _ _).mp ht).1.symm

theorem afterSorting_no_self_send {n b : ℕ} {Payload : Type*}
    (hb : 0 < b) (key : Fin (n * b) → Fin (n + 1))
    (perm : Equiv.Perm (Fin (n * b)))
    (hsorted : Monotone (fun r => key (perm r)))
    (hload : ∀ v : Fin n,
      (Finset.univ.filter (fun r => key r = v.castSucc)).card ≤ b)
    (value : RealPosition key → Payload) (t : Fin b) :
    ∀ node message,
      (afterSortingRound hb key perm hsorted hload value t).outgoing node ≠
        some (node, message) := by
  rintro node ⟨p, v⟩ h
  have hs := (afterSorting_outgoing_iff hb key perm hsorted hload value t node node p v).mp h
  exact hs.2.2.2.1 (hs.2.1.trans hs.2.2.1.symm)

end Permutation

end RectangularMM.OnlineRouting
