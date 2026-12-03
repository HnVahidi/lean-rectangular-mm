module

public import RectangularMM.DNDReductionOracle
public import RectangularMM.ScheduledProtocol
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-! # One-time input caching for all DND block calls

Every real square-input entry appears in exactly one cache slot. Padding slots
contain public zeros and have the same source and destination, so they are
created locally. Cache ownership is the oracle's actual fixed input ownership;
no canonical placement or per-call redistribution is assumed.
-/

open scoped BigOperators

namespace RectangularMM.DNDReduction.Cache

open BlockPadding

abbrev Packet (n d : ℕ) :=
  (Fin (blockCount n d) × (Fin d × Fin n)) ⊕
    (Fin (blockCount n d) × (Fin n × Fin d))

abbrev Original (n : ℕ) := (Fin n × Fin n) ⊕ (Fin n × Fin n)

def isReal {n d : ℕ} : Packet n d → Prop
  | .inl (block, (i, _)) => block.val * d + i.val < n
  | .inr (block, (_, j)) => block.val * d + j.val < n

def original {n d : ℕ} : {p : Packet n d // isReal p} → Original n
  | ⟨.inl (block, (i, k)), h⟩ => .inl (⟨block.val * d + i.val, h⟩, k)
  | ⟨.inr (block, (k, j)), h⟩ => .inr (k, ⟨block.val * d + j.val, h⟩)

theorem linear_index_injective {r d : ℕ} {block block' : Fin r} {i i' : Fin d}
    (h : block.val * d + i.val = block'.val * d + i'.val) :
    block = block' ∧ i = i' := by
  have he : finProdFinEquiv (block, i) = finProdFinEquiv (block', i') := by
    apply Fin.ext
    change i.val + d * block.val = i'.val + d * block'.val
    nlinarith only [h]
  exact Prod.mk.inj (finProdFinEquiv.injective he)

theorem original_injective (n d : ℕ) : Function.Injective (@original n d) := by
  intro x y hxy
  apply Subtype.ext
  rcases x with ⟨x, hx⟩
  rcases y with ⟨y, hy⟩
  rcases x with ⟨block, ⟨i, k⟩⟩ | ⟨block, ⟨k, j⟩⟩ <;>
    rcases y with ⟨block', ⟨i', k'⟩⟩ | ⟨block', ⟨k', j'⟩⟩
  · rcases Prod.mk.inj (Sum.inl.inj hxy) with ⟨hrow, hk⟩
    rcases linear_index_injective (congrArg Fin.val hrow) with ⟨hb, hi⟩
    subst block'
    subst i'
    subst k'
    rfl
  · cases hxy
  · cases hxy
  · rcases Prod.mk.inj (Sum.inr.inj hxy) with ⟨hk, hcol⟩
    rcases linear_index_injective (congrArg Fin.val hcol) with ⟨hb, hj⟩
    subst block'
    subst j'
    subst k'
    rfl

def originalOwner {n : ℕ} (squareA squareB : Fin n → Fin n → Fin n) : Original n → Fin n
  | .inl (i, k) => squareA i k
  | .inr (k, j) => squareB k j

def destination {n d : ℕ} (ownerA : Fin d → Fin n → Fin n)
    (ownerB : Fin n → Fin d → Fin n) : Packet n d → Fin n
  | .inl (_, (i, k)) => ownerA i k
  | .inr (_, (k, j)) => ownerB k j

def source {n d : ℕ} (squareA squareB : Fin n → Fin n → Fin n)
    (ownerA : Fin d → Fin n → Fin n) (ownerB : Fin n → Fin d → Fin n) :
    Packet n d → Fin n
  | .inl (block, (i, k)) =>
      if h : block.val * d + i.val < n then squareA ⟨_, h⟩ k else ownerA i k
  | .inr (block, (k, j)) =>
      if h : block.val * d + j.val < n then squareB k ⟨_, h⟩ else ownerB k j

theorem source_real {n d : ℕ} (squareA squareB : Fin n → Fin n → Fin n)
    (ownerA : Fin d → Fin n → Fin n) (ownerB : Fin n → Fin d → Fin n)
    (p : {p : Packet n d // isReal p}) :
    source squareA squareB ownerA ownerB p.val = originalOwner squareA squareB (original p) := by
  rcases p with ⟨p, hp⟩
  rcases p with ⟨block, ⟨i, k⟩⟩ | ⟨block, ⟨k, j⟩⟩ <;>
    simp only [isReal] at hp <;>
    simp only [source, dite_eq_left hp, original, originalOwner]

theorem source_padding {n d : ℕ} (squareA squareB : Fin n → Fin n → Fin n)
    (ownerA : Fin d → Fin n → Fin n) (ownerB : Fin n → Fin d → Fin n)
    (p : Packet n d) (hp : ¬isReal p) :
    source squareA squareB ownerA ownerB p = destination ownerA ownerB p := by
  rcases p with ⟨block, ⟨i, k⟩⟩ | ⟨block, ⟨k, j⟩⟩ <;>
    simp only [isReal] at hp <;>
    simp only [source, dite_eq_right hp, destination]

theorem width_le {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n) :
    blockCount n d * d ≤ 2 * n := by
  have h := (cover_and_size n d hn hd).2
  omega

theorem destination_load {n d κ : ℕ} (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n)
    (ownerA : Fin d → Fin n → Fin n) (ownerB : Fin n → Fin d → Fin n)
    (hA : ∀ node, (knownA ownerA node).card ≤ κ * d)
    (hB : ∀ node, (knownB ownerB node).card ≤ κ * d) (node : Fin n) :
    (Finset.univ.filter (fun p : Packet n d => destination ownerA ownerB p = node)).card ≤
      4 * κ * n := by
  classical
  have hcount :
      (Finset.univ.filter (fun p : Packet n d => destination ownerA ownerB p = node)).card =
      blockCount n d * (knownA ownerA node).card + blockCount n d * (knownB ownerB node).card := by
    calc
      _ = ∑ p : Packet n d, if destination ownerA ownerB p = node then (1 : ℕ) else 0 := by simp
      _ = (∑ _block : Fin (blockCount n d), ∑ ik : Fin d × Fin n,
          if ownerA ik.1 ik.2 = node then (1 : ℕ) else 0) +
          ∑ _block : Fin (blockCount n d), ∑ kj : Fin n × Fin d,
          if ownerB kj.1 kj.2 = node then (1 : ℕ) else 0 := by
        simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, destination]
        rfl
      _ = _ := by simp [knownA, knownB]
  have ha := Nat.mul_le_mul_left (blockCount n d) (hA node)
  have hb := Nat.mul_le_mul_left (blockCount n d) (hB node)
  have hw := Nat.mul_le_mul_left (2 * κ) (width_le hn hd hdn)
  nlinarith only [hcount, ha, hb, hw]

theorem original_load {n κ : ℕ} (squareA squareB : Fin n → Fin n → Fin n)
    (hA : ∀ node, (Finset.univ.filter
      (fun ik : Fin n × Fin n => squareA ik.1 ik.2 = node)).card ≤ κ * n)
    (hB : ∀ node, (Finset.univ.filter
      (fun kj : Fin n × Fin n => squareB kj.1 kj.2 = node)).card ≤ κ * n)
    (node : Fin n) :
    (Finset.univ.filter (fun p : Original n => originalOwner squareA squareB p = node)).card ≤
      2 * κ * n := by
  classical
  have hcount :
      (Finset.univ.filter (fun p : Original n => originalOwner squareA squareB p = node)).card =
      (Finset.univ.filter (fun ik : Fin n × Fin n => squareA ik.1 ik.2 = node)).card +
      (Finset.univ.filter (fun kj : Fin n × Fin n => squareB kj.1 kj.2 = node)).card := by
    calc
      _ = ∑ p : Original n, if originalOwner squareA squareB p = node then (1 : ℕ) else 0 := by simp
      _ = (∑ ik : Fin n × Fin n, if squareA ik.1 ik.2 = node then (1 : ℕ) else 0) +
          ∑ kj : Fin n × Fin n, if squareB kj.1 kj.2 = node then (1 : ℕ) else 0 := by
        simp only [Fintype.sum_sum_type, originalOwner]
        rfl
      _ = _ := by simp
  have ha := hA node
  have hb := hB node
  nlinarith only [hcount, ha, hb]

theorem source_load {n d κsquare κoracle : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n)
    (squareA squareB : Fin n → Fin n → Fin n)
    (ownerA : Fin d → Fin n → Fin n) (ownerB : Fin n → Fin d → Fin n)
    (hSquareA : ∀ node, (Finset.univ.filter
      (fun ik : Fin n × Fin n => squareA ik.1 ik.2 = node)).card ≤ κsquare * n)
    (hSquareB : ∀ node, (Finset.univ.filter
      (fun kj : Fin n × Fin n => squareB kj.1 kj.2 = node)).card ≤ κsquare * n)
    (hA : ∀ node, (knownA ownerA node).card ≤ κoracle * d)
    (hB : ∀ node, (knownB ownerB node).card ≤ κoracle * d) (node : Fin n) :
    (Finset.univ.filter (fun p : Packet n d =>
      source squareA squareB ownerA ownerB p = node)).card ≤
        (2 * κsquare + 4 * κoracle) * n := by
  classical
  let all := Finset.univ.filter (fun p : Packet n d =>
    source squareA squareB ownerA ownerB p = node)
  let real := all.filter isReal
  let padding := all.filter (fun p => ¬isReal p)
  let originalOwned := Finset.univ.filter
    (fun p : Original n => originalOwner squareA squareB p = node)
  let inject : real → originalOwned := fun p => by
    have hp := Finset.mem_filter.mp p.property
    refine ⟨original ⟨p.val, hp.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [← source_real squareA squareB ownerA ownerB ⟨p.val, hp.2⟩]
    exact (Finset.mem_filter.mp hp.1).2
  have hinj : Function.Injective inject := by
    intro x y hxy
    apply Subtype.ext
    have he := congrArg Subtype.val hxy
    have h := original_injective n d he
    exact congrArg (fun p : {p : Packet n d // isReal p} => p.val) h
  have hreal : real.card ≤ 2 * κsquare * n := by
    have hc : real.card ≤ originalOwned.card := by
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective inject hinj
    exact hc.trans (original_load squareA squareB hSquareA hSquareB node)
  have hpadding : padding.card ≤ 4 * κoracle * n := by
    apply (Finset.card_le_card (show padding ⊆ Finset.univ.filter
      (fun p : Packet n d => destination ownerA ownerB p = node) from ?_)).trans
      (destination_load hn hd hdn ownerA ownerB hA hB node)
    intro p hp
    have h := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (source_padding squareA squareB ownerA ownerB p h.2).symm.trans
        (Finset.mem_filter.mp h.1).2⟩
  have hpartition : real.card + padding.card = all.card :=
    Finset.card_filter_add_card_filter_not (s := all) isReal
  change all.card ≤ (2 * κsquare + 4 * κoracle) * n
  nlinarith only [hreal, hpadding, hpartition]

def packetValue {n d : ℕ} {S : Type*} [Zero S]
    (A B : Matrix (Fin n) (Fin n) S) : Packet n d → S
  | .inl (block, (i, k)) => leftBlock A block i k
  | .inr (block, (k, j)) => rightBlock B block k j

def initialView {n d : ℕ} {S : Type*} [Zero S]
    (squareA squareB : Fin n → Fin n → Fin n)
    (ownerA : Fin d → Fin n → Fin n) (ownerB : Fin n → Fin d → Fin n)
    (A B : Matrix (Fin n) (Fin n) S) :=
  ScheduledProtocol.sourceView (source squareA squareB ownerA ownerB) (packetValue A B)

theorem initialView_locality {n d : ℕ} {S : Type*} [Zero S]
    (squareA squareB : Fin n → Fin n → Fin n)
    (ownerA : Fin d → Fin n → Fin n) (ownerB : Fin n → Fin d → Fin n)
    (A A' B B' : Matrix (Fin n) (Fin n) S) (node : Fin n)
    (hA : ∀ i k, squareA i k = node → A i k = A' i k)
    (hB : ∀ k j, squareB k j = node → B k j = B' k j) :
    initialView squareA squareB ownerA ownerB A B node =
      initialView squareA squareB ownerA ownerB A' B' node := by
  apply ScheduledProtocol.sourceView_locality
  intro p hp
  rcases p with ⟨block, ⟨i, k⟩⟩ | ⟨block, ⟨k, j⟩⟩
  · by_cases h : block.val * d + i.val < n
    · have ho : squareA ⟨_, h⟩ k = node := by simpa only [source, dite_eq_left h] using hp
      simpa only [packetValue, leftBlock, Matrix.of_apply, dite_eq_left h] using hA _ k ho
    · simp only [packetValue, leftBlock, Matrix.of_apply, dite_eq_right h]
  · by_cases h : block.val * d + j.val < n
    · have ho : squareB k ⟨_, h⟩ = node := by simpa only [source, dite_eq_left h] using hp
      simpa only [packetValue, rightBlock, Matrix.of_apply, dite_eq_left h] using hB k _ ho
    · simp only [packetValue, rightBlock, Matrix.of_apply, dite_eq_right h]

def callView {n d : ℕ} {S : Type*}
    (cache : ScheduledProtocol.Lookup (Packet n d) S)
    (row column : Fin (blockCount n d)) : RawView n d S :=
  (fun ik => cache (.inl (row, ik)), fun kj => cache (.inr (column, kj)))

/-- Cached slots give exactly the oracle's prescribed local input for every
block pair, including local zero padding. -/
theorem callView_correct {n d time : ℕ} {S : Type*} [Zero S]
    (squareA squareB : Fin n → Fin n → Fin n)
    (ownerA : Fin d → Fin n → Fin n) (ownerB : Fin n → Fin d → Fin n)
    (slot : Packet n d → Fin time)
    (hlegal : StaticRouting.LegalOn Finset.univ
      (source squareA squareB ownerA ownerB) (destination ownerA ownerB) slot)
    (A B : Matrix (Fin n) (Fin n) S) (node : Fin n)
    (row column : Fin (blockCount n d)) :
    callView ((ScheduledProtocol.execution (source squareA squareB ownerA ownerB)
      (destination ownerA ownerB) slot hlegal (packetValue A B)).output node) row column =
      rawView ownerA ownerB (leftBlock A row) (rightBlock B column) node := by
  apply Prod.ext
  · funext ik
    exact ScheduledProtocol.output_exact (source squareA squareB ownerA ownerB)
      (destination ownerA ownerB) slot hlegal (packetValue A B) node (Sum.inl (row, ik))
  · funext kj
    exact ScheduledProtocol.output_exact (source squareA squareB ownerA ownerB)
      (destination ownerA ownerB) slot hlegal (packetValue A B) node (Sum.inr (column, kj))

theorem exists_cache_schedule {n d κsquare κoracle : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n)
    (squareA squareB : Fin n → Fin n → Fin n)
    (ownerA : Fin d → Fin n → Fin n) (ownerB : Fin n → Fin d → Fin n)
    (hSquareA : ∀ node, (Finset.univ.filter
      (fun ik : Fin n × Fin n => squareA ik.1 ik.2 = node)).card ≤ κsquare * n)
    (hSquareB : ∀ node, (Finset.univ.filter
      (fun kj : Fin n × Fin n => squareB kj.1 kj.2 = node)).card ≤ κsquare * n)
    (hA : ∀ node, (knownA ownerA node).card ≤ κoracle * d)
    (hB : ∀ node, (knownB ownerB node).card ≤ κoracle * d) :
    ∃ slot : Packet n d → Fin (2 * ((2 * κsquare + 4 * κoracle) * n)),
      StaticRouting.LegalOn Finset.univ (source squareA squareB ownerA ownerB)
        (destination ownerA ownerB) slot := by
  apply StaticRouting.exists_schedule
  · exact source_load hn hd hdn squareA squareB ownerA ownerB hSquareA hSquareB hA hB
  · intro node
    apply (destination_load hn hd hdn ownerA ownerB hA hB node).trans
    nlinarith only [Nat.zero_le (2 * κsquare * n)]

theorem packet_card_le {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n) :
    Fintype.card (Packet n d) ≤ 4 * n ^ 2 := by
  have h := Nat.mul_le_mul_left (2 * n) (width_le hn hd hdn)
  simp only [Packet, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  nlinarith only [h]

end RectangularMM.DNDReduction.Cache
