module
public import RectangularMM.ConditionalFamilies
public import RectangularMM.ConditionalNDNAlgebra
public import RectangularMM.NDNCompression
public import RectangularMM.SquareResizing

@[expose] public section

/-!
# Operational conditional NDN consequences

The finite witnesses below invoke the constructed rounded NDN reduction.
The pure key-sorting certificate and its depth are the explicitly cited
prerequisites. The resulting square dimension is K, and its algebra is the
original S. No identification of different algebra-family members is made.
-/

universe u

namespace RectangularMM.ConditionalBounds

def SquareProgram.ofMatrixAlgorithm {N w κinput κoutput : ℕ} {S : Type u} [Semiring S]
    {ownerA ownerB : Fin N → Fin N → Fin N}
    (algorithm : MatrixAlgorithm.{u,u,u,u} N N N N S ownerA ownerB)
    (hA : BalancedOwner N κinput ownerA) (hB : BalancedOwner N κinput ownerB)
    (hOut : algorithm.OutputBound (κoutput * N)) (hword : algorithm.WordBound w) :
    SquareProgram N S w κinput κoutput where
  View := algorithm.View
  State := algorithm.State
  Payload := algorithm.Payload
  payloadFinite := algorithm.payloadFinite
  time := algorithm.rounds
  ownerA := ownerA
  ownerB := ownerB
  ownerC := algorithm.ownerOut
  inputA_bound := hA
  inputB_bound := hB
  output_bound := hOut
  view := algorithm.initialView
  locality node A A' B B' heA heB := algorithm.locality A A' B B' node heA heB
  program := algorithm.program
  word_bound := hword
  correct A B := ⟨algorithm.execute A B, algorithm.correct A B⟩

noncomputable def SquareProgram.toMatrixAlgorithm {N w κinput κoutput : ℕ}
    {S : Type u} [Semiring S] (code : SquareProgram N S w κinput κoutput) :
    MatrixAlgorithm.{u,u,u,u} N N N N S code.ownerA code.ownerB where
  View := code.View
  State := code.State
  Payload := code.Payload
  payloadFinite := code.payloadFinite
  rounds := code.time
  ownerOut := code.ownerC
  initialView := code.view
  locality A A' B B' node heA heB := code.locality node A A' B B' heA heB
  program := code.program
  execute A B := Classical.choose (code.correct A B)
  correct A B := Classical.choose_spec (code.correct A B)

theorem SquareProgram.toMatrixAlgorithm_word {N w κinput κoutput : ℕ}
    {S : Type u} [Semiring S] (code : SquareProgram N S w κinput κoutput) :
    code.toMatrixAlgorithm.WordBound w := code.word_bound

theorem SquareProgram.toMatrixAlgorithm_output {N w κinput κoutput : ℕ}
    {S : Type u} [Semiring S] (code : SquareProgram N S w κinput κoutput) :
    code.toMatrixAlgorithm.OutputBound (κoutput * N) := code.output_bound

/-- Natural model assumptions of the original NDN oracle, with the explicit
finite reduced-dimension condition needed for word-alphabet conversion. -/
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

noncomputable def ndnCoefficient (κsquare κ κoutput a b C D : ℕ) : ℝ :=
  2 * (NDNCompression.compressionConstant κsquare κ κoutput a b C : ℝ) * (D : ℝ)

noncomputable abbrev ndnProfile (n d : ℕ) (p : ℝ) : ℝ :=
  (n : ℝ) ^ ((p - (2 : ℕ)) / (3 : ℕ)) * (d : ℝ) ^ ((2 : ℕ) * (p + 1) / (3 : ℕ))

/-- The square program is genuinely produced by the rounded compression.
Its code and owners are selected before matrix values. -/
theorem ndn_square_witness
    {n d time κ a b C e : ℕ} {S State Payload : Type u}
    [Semiring S] [Fintype S] [Fintype Payload]
    (inst : NDNInstance n d time κ a b C e S State Payload)
    (κsquare κoutput : ℕ) (hκsquare : 1 ≤ κsquare) (hκoutput : 1 ≤ κoutput)
    (ha : 0 < a) (hb : 0 < b)
    (layers : List (SortingProtocol.Layer (CubeRounding.side n d * CubeRounding.slots n d)))
    (hkeys : SortingProtocol.Sorts
      (id : Fin (CubeRounding.side n d + 1) → Fin (CubeRounding.side n d + 1)) layers) :
    ∃ code : SquareProgram (CubeRounding.side n d) S (ndnWordExponent e C) κsquare κoutput,
      code.time ≤ NDNCompression.compressionConstant κsquare κ κoutput a b C *
        CubeRounding.slots n d * time * (layers.length + 1) := by
  obtain ⟨algorithm, _howner, hout, hword, htime⟩ :=
    NDNCompression.rounded_algorithm_exists inst.oracle inst.n_gt_one inst.d_pos inst.d_le_n
      inst.large inst.side_ge_two κsquare κoutput a b C e ha hb
      inst.alphabet_lower inst.alphabet_upper inst.observation_bound layers hkeys
      (fun i _ => i) (fun i _ => i) (fun i _ => i)
      (rowOwner_balanced _ κsquare hκsquare) (rowOwner_balanced _ κsquare hκsquare)
      (rowOwner_balanced _ κoutput hκoutput)
  exact ⟨SquareProgram.ofMatrixAlgorithm algorithm
    (rowOwner_balanced _ κsquare hκsquare) (rowOwner_balanced _ κsquare hκsquare) hout hword, htime⟩

/-- A depth certificate for the fixed comparator network yields a concrete
real-valued cost estimate for the constructed square program. -/
theorem ndn_square_cost
    {n d time κ a b C e : ℕ} {S State Payload : Type u}
    [Semiring S] [Fintype S] [Fintype Payload]
    (inst : NDNInstance n d time κ a b C e S State Payload)
    (κsquare κoutput : ℕ) (hκsquare : 1 ≤ κsquare) (hκoutput : 1 ≤ κoutput)
    (ha : 0 < a) (hb : 0 < b)
    (layers : List (SortingProtocol.Layer (CubeRounding.side n d * CubeRounding.slots n d)))
    (hkeys : SortingProtocol.Sorts
      (id : Fin (CubeRounding.side n d + 1) → Fin (CubeRounding.side n d + 1)) layers)
    (D : ℕ) (hdepth : (layers.length + 1 : ℝ) ≤ (D : ℝ) * Real.log (n : ℝ)) :
    ∃ code : SquareProgram (CubeRounding.side n d) S (ndnWordExponent e C) κsquare κoutput,
      (code.time : ℝ) ≤ ndnCoefficient κsquare κ κoutput a b C D *
        ((n : ℝ) / (CubeRounding.side n d : ℝ)) * (time : ℝ) * Real.log (n : ℝ) := by
  obtain ⟨code, htime⟩ := ndn_square_witness inst κsquare κoutput hκsquare hκoutput ha hb layers hkeys
  have hK : (0 : ℝ) < CubeRounding.side n d := by
    exact_mod_cast CubeRounding.side_pos inst.d_pos inst.d_le_n
  have hvolume : (CubeRounding.slots n d : ℝ) * (CubeRounding.side n d : ℝ) ≤ 2 * (n : ℝ) := by
    have h := CubeRounding.wire_volume inst.d_pos inst.d_le_n
    rw [Nat.mul_comm] at h
    exact_mod_cast h
  have hslots : (CubeRounding.slots n d : ℝ) ≤ 2 * (n : ℝ) / (CubeRounding.side n d : ℝ) :=
    (le_div_iff₀ hK).mpr hvolume
  have htimeR : (code.time : ℝ) ≤
      (NDNCompression.compressionConstant κsquare κ κoutput a b C : ℝ) *
        (CubeRounding.slots n d : ℝ) * (time : ℝ) * (layers.length + 1 : ℝ) := by
    exact_mod_cast htime
  refine ⟨code, htimeR.trans ?_⟩
  calc
    _ ≤ (NDNCompression.compressionConstant κsquare κ κoutput a b C : ℝ) *
        (2 * (n : ℝ) / (CubeRounding.side n d : ℝ)) * (time : ℝ) * (layers.length + 1 : ℝ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hslots (by positivity)) (by positivity))
        (by positivity)
    _ ≤ (NDNCompression.compressionConstant κsquare κ κoutput a b C : ℝ) *
        (2 * (n : ℝ) / (CubeRounding.side n d : ℝ)) * (time : ℝ) *
        ((D : ℝ) * Real.log (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hdepth (by positivity)
    _ = _ := by unfold ndnCoefficient; ring

/-- Operational forward saving at the actual reduced dimension K. -/
theorem ndn_saving_witness
    {n d time κ a b C e : ℕ} {S State Payload : Type u}
    [Semiring S] [Fintype S] [Fintype Payload]
    (inst : NDNInstance n d time κ a b C e S State Payload)
    (κsquare κoutput : ℕ) (hκsquare : 1 ≤ κsquare) (hκoutput : 1 ≤ κoutput)
    (ha : 0 < a) (hb : 0 < b)
    (layers : List (SortingProtocol.Layer (CubeRounding.side n d * CubeRounding.slots n d)))
    (hkeys : SortingProtocol.Sorts
      (id : Fin (CubeRounding.side n d + 1) → Fin (CubeRounding.side n d + 1)) layers)
    (D : ℕ) (hdepth : (layers.length + 1 : ℝ) ≤ (D : ℝ) * Real.log (n : ℝ))
    (A p ε : ℝ) (hA : 0 ≤ A) (hp : 1 ≤ p) (hp' : p ≤ 2) (hε : 0 < ε)
    (hfast : (time : ℝ) ≤ A * ndnProfile n d p * (n : ℝ) ^ (-ε)) :
    ∃ code : SquareProgram (CubeRounding.side n d) S (ndnWordExponent e C) κsquare κoutput,
      (code.time : ℝ) ≤ (96 * ndnCoefficient κsquare κ κoutput a b C D * A / ε) *
        (CubeRounding.side n d : ℝ) ^ (p - ε / 2) := by
  obtain ⟨code, htime⟩ := ndn_square_cost inst κsquare κoutput hκsquare hκoutput ha hb layers hkeys D hdepth
  refine ⟨code, ?_⟩
  exact ndn_scalar_saving_bound n d _ time code.time inst.side_ge_two
    (CubeRounding.side_le_n inst.d_pos inst.d_le_n) inst.d_pos
    (CubeRounding.processor_scale inst.d_pos inst.d_le_n) (CubeRounding.cube_scale inst.d_pos inst.d_le_n).le
    _ A p ε (by unfold ndnCoefficient; positivity) hA (by linarith) hp' hε htime hfast

/-- Literal square hardness at (K,S) gives the logarithmic-loss NDN lower
profile. It does not silently substitute an unrelated algebra at size K. -/
theorem ndn_power_hardness
    {n d time κ a b C e : ℕ} {S State Payload : Type u}
    [Semiring S] [Fintype S] [Fintype Payload]
    (inst : NDNInstance n d time κ a b C e S State Payload)
    (κsquare κoutput : ℕ) (hκsquare : 1 ≤ κsquare) (hκoutput : 1 ≤ κoutput)
    (ha : 0 < a) (hb : 0 < b)
    (layers : List (SortingProtocol.Layer (CubeRounding.side n d * CubeRounding.slots n d)))
    (hkeys : SortingProtocol.Sorts
      (id : Fin (CubeRounding.side n d + 1) → Fin (CubeRounding.side n d + 1)) layers)
    (D : ℕ) (hdepth : (layers.length + 1 : ℝ) ≤ (D : ℝ) * Real.log (n : ℝ))
    (c p : ℝ) (hc : 0 ≤ c) (hp : 1 ≤ p) (hp' : p ≤ 2)
    (hhard : SquareHardness (CubeRounding.side n d) S (ndnWordExponent e C) κsquare κoutput
      (c * (CubeRounding.side n d : ℝ) ^ p)) :
    c * (ndnProfile n d p / Real.log (n : ℝ)) ≤
      8 * ndnCoefficient κsquare κ κoutput a b C D * (time : ℝ) := by
  obtain ⟨code, htime⟩ := ndn_square_cost inst κsquare κoutput hκsquare hκoutput ha hb layers hkeys D hdepth
  exact ndn_scalar_lower_bound n d _ time inst.side_ge_two
    (CubeRounding.side_le_n inst.d_pos inst.d_le_n) inst.d_pos
    (CubeRounding.cube_scale inst.d_pos inst.d_le_n).le c _ p hc (by linarith) hp'
    ((code.hardness _ hhard).trans htime)

end RectangularMM.ConditionalBounds
