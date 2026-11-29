import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.CantorSet

/-! Source occurrences `ch-conditionnement.tex:claim-669-127` and
`claim-669-128`, lines 669–712.

This file turns the canonical countable membership sequence into a real-valued
observation. It proves measurability, identifies the literal source 0/1
Marczewski series with half of the standard 0/2 Cantor code, recovers every
generator from a measurable bit cylinder, and proves equality of the generated
sigma algebra with the raw sigma algebra of that observation.
-/

namespace ProSto.Conditioning
open MeasureTheory

/-- The bit sequence records membership in each canonical generator. -/
noncomputable def source_countableGenerator_membershipSequence
    (Ω : Type*) [MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω] :
    Ω → ℕ → Bool := by
  classical
  exact fun ω n => decide (ω ∈ MeasurableSpace.natGeneratingSequence Ω n)

/-- Encode the membership pattern of the canonical countable generating
sequence as a point of the ternary Cantor set. -/
noncomputable def source_countableGenerator_cantorCode
    (Ω : Type*) [MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω]
    (ω : Ω) : {x : ℝ // x ∈ cantorSet} := by
  classical
  exact cantorSetHomeomorphNatToBool.symm
    (source_countableGenerator_membershipSequence Ω ω)

/-- The membership-sequence map into Cantor space is measurable. -/
theorem source_countableGenerator_membershipSequence_measurable
    (Ω : Type*) [MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω] :
    Measurable (source_countableGenerator_membershipSequence Ω) := by
  classical
  apply measurable_pi_iff.mpr
  intro n
  have hset : MeasurableSet (MeasurableSpace.natGeneratingSequence Ω n) :=
    MeasurableSpace.measurableSet_natGeneratingSequence n
  have ht : Measurable (fun ω =>
      if ω ∈ MeasurableSpace.natGeneratingSequence Ω n then true else false) :=
    Measurable.ite hset measurable_const measurable_const
  simpa [source_countableGenerator_membershipSequence] using ht

/-- The Cantor-valued code is measurable for every countably generated
measurable space. -/
theorem source_countableGenerator_cantorCode_measurable
    (Ω : Type*) [MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω] :
    Measurable (source_countableGenerator_cantorCode Ω) := by
  exact (cantorSetHomeomorphNatToBool.symm.continuous.measurable.comp
    (source_countableGenerator_membershipSequence_measurable Ω))

/-- Coercing the Cantor-valued code to the real line remains measurable. -/
noncomputable def source_countableGenerator_realCode
    (Ω : Type*) [MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω] : Ω → ℝ :=
  fun ω => (source_countableGenerator_cantorCode Ω ω : ℝ)

/-- The source's Marczewski series, with the first generator indexed by one. -/
noncomputable def source_marczewskiRealCode
    (Ω : Type*) [MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω] : Ω → ℝ :=
  by
    classical
    exact fun ω => ∑' n : ℕ,
      if ω ∈ MeasurableSpace.natGeneratingSequence Ω n then
        ((3 : ℝ) ^ (n + 1))⁻¹
      else 0

/-- The ternary Cantor code uses digits `0` and `2`; it is exactly twice the
source's Marczewski series with digits `0` and `1`. -/
theorem source_countableGenerator_realCode_eq_two_mul_marczewski
    (Ω : Type*) [MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω]
    (ω : Ω) :
    source_countableGenerator_realCode Ω ω = 2 * source_marczewskiRealCode Ω ω := by
  classical
  let digits : ℕ → Fin 3 := fun n =>
    if ω ∈ MeasurableSpace.natGeneratingSequence Ω n then 2 else 0
  have hcode : source_countableGenerator_realCode Ω ω = Real.ofDigits digits := by
    change (cantorSetEquivNatToBool.symm
      (source_countableGenerator_membershipSequence Ω ω) : ℝ) = Real.ofDigits digits
    simp [source_countableGenerator_membershipSequence, cantorSetEquivNatToBool, digits]
  rw [hcode, Real.ofDigits]
  calc
    (∑' n : ℕ, Real.ofDigitsTerm digits n) =
        ∑' n : ℕ, 2 * (if ω ∈ MeasurableSpace.natGeneratingSequence Ω n then
          ((3 : ℝ) ^ (n + 1))⁻¹ else 0) := by
      congr 1
      funext n
      by_cases h : ω ∈ MeasurableSpace.natGeneratingSequence Ω n
      · simp [Real.ofDigitsTerm, digits, h]
      · simp [Real.ofDigitsTerm, digits, h]
    _ = 2 * source_marczewskiRealCode Ω ω := tsum_mul_left

/-- The source's 0/1 Marczewski series is measurable. -/
theorem source_marczewskiRealCode_measurable
    (Ω : Type*) [MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω] :
    Measurable (source_marczewskiRealCode Ω) := by
  have hcode : source_marczewskiRealCode Ω =
      fun ω => source_countableGenerator_realCode Ω ω / 2 := by
    funext ω
    have h := source_countableGenerator_realCode_eq_two_mul_marczewski Ω ω
    linarith
  rw [hcode]
  exact (measurable_id.div_const 2).comp
    (measurable_subtype_coe.comp
      (source_countableGenerator_cantorCode_measurable Ω))

/-- Coercing the Cantor-valued code to the real line remains measurable. -/
theorem source_countableGenerator_realCode_measurable
    (Ω : Type*) [MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω] :
    Measurable (source_countableGenerator_realCode Ω) := by
  exact measurable_subtype_coe.comp
    (source_countableGenerator_cantorCode_measurable Ω)

/-- The subset of the Cantor set whose recovered `n`th bit is one. -/
noncomputable def source_cantorBitOneSet (n : ℕ) :
    Set {x : ℝ // x ∈ cantorSet} :=
  {z | cantorSetHomeomorphNatToBool z n = true}

/-- The real numbers in the Cantor set whose recovered `n`th bit is one. -/
noncomputable def source_cantorRealBitOneSet (n : ℕ) : Set ℝ :=
  Subtype.val '' source_cantorBitOneSet n

/-- Each bit cylinder is closed in Cantor space. -/
theorem source_cantorBitOneSet_isClosed (n : ℕ) :
    IsClosed (source_cantorBitOneSet n) := by
  unfold source_cantorBitOneSet
  exact isClosed_singleton.preimage
    ((continuous_apply n).comp cantorSetHomeomorphNatToBool.continuous)

/-- Each real bit cylinder is compact, hence Borel measurable. -/
theorem source_cantorRealBitOneSet_measurable (n : ℕ) :
    MeasurableSet (source_cantorRealBitOneSet n) := by
  letI : CompactSpace {x : ℝ // x ∈ cantorSet} :=
    (isCompact_iff_compactSpace).mp isCompact_cantorSet
  have hcompact : IsCompact (source_cantorBitOneSet n) :=
    isCompact_univ.of_isClosed_subset (source_cantorBitOneSet_isClosed n) (by intro z hz; trivial)
  have himage : IsCompact (source_cantorRealBitOneSet n) := by
    unfold source_cantorRealBitOneSet
    exact hcompact.image continuous_subtype_val
  exact himage.isClosed.measurableSet

/-- The `n`th source generator is recovered exactly by the `n`th ternary bit
of the real code. -/
theorem source_countableGenerator_realCode_bit_recovery
    (Ω : Type*) [MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω]
    (ω : Ω) (n : ℕ) :
    (source_countableGenerator_realCode Ω ω ∈ source_cantorRealBitOneSet n) ↔
      ω ∈ MeasurableSpace.natGeneratingSequence Ω n := by
  classical
  unfold source_countableGenerator_realCode source_cantorRealBitOneSet
  rw [Set.mem_image]
  constructor
  · rintro ⟨z, hz, hval⟩
    have hz' : z = source_countableGenerator_cantorCode Ω ω := Subtype.ext hval
    subst z
    simpa [source_cantorBitOneSet, source_countableGenerator_cantorCode,
      source_countableGenerator_membershipSequence] using hz
  · intro hω
    refine ⟨source_countableGenerator_cantorCode Ω ω, ?_, rfl⟩
    simpa [source_cantorBitOneSet, source_countableGenerator_cantorCode,
      source_countableGenerator_membershipSequence] using hω

/-- A countably generated measurable space is the raw sigma algebra generated
by the source's real-valued ternary code. -/
theorem source_countablyGenerated_eq_comap_realCode
    (Ω : Type*) [MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω] :
    MeasurableSpace.comap (source_countableGenerator_realCode Ω) (borel ℝ) = ‹MeasurableSpace Ω› := by
  apply le_antisymm
  · exact (source_countableGenerator_realCode_measurable Ω).comap_le
  · calc
      ‹MeasurableSpace Ω› =
          MeasurableSpace.generateFrom (Set.range (MeasurableSpace.natGeneratingSequence Ω)) :=
        (MeasurableSpace.generateFrom_natGeneratingSequence Ω).symm
      _ ≤ MeasurableSpace.comap (source_countableGenerator_realCode Ω) (borel ℝ) := by
        apply MeasurableSpace.generateFrom_le
        rintro _ ⟨n, rfl⟩
        rw [MeasurableSpace.measurableSet_comap]
        refine ⟨source_cantorRealBitOneSet n,
          source_cantorRealBitOneSet_measurable n, ?_⟩
        ext ω
        exact (source_countableGenerator_realCode_bit_recovery Ω ω n)

/-- The source's 0/1 Marczewski series itself generates the entire
countably generated measurable space; the factor two used to realize the
standard Cantor set does not change the generated sigma algebra. -/
theorem source_countablyGenerated_eq_comap_marczewskiRealCode
    (Ω : Type*) [MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω] :
    MeasurableSpace.comap (source_marczewskiRealCode Ω) (borel ℝ) =
      ‹MeasurableSpace Ω› := by
  apply le_antisymm
  · exact (source_marczewskiRealCode_measurable Ω).comap_le
  · calc
      ‹MeasurableSpace Ω› =
          MeasurableSpace.generateFrom (Set.range (MeasurableSpace.natGeneratingSequence Ω)) :=
        (MeasurableSpace.generateFrom_natGeneratingSequence Ω).symm
      _ ≤ MeasurableSpace.comap (source_marczewskiRealCode Ω) (borel ℝ) := by
        apply MeasurableSpace.generateFrom_le
        rintro _ ⟨n, rfl⟩
        rw [MeasurableSpace.measurableSet_comap]
        let twice : ℝ → ℝ := fun x => 2 * x
        have htwice : Measurable twice := by fun_prop
        refine ⟨twice ⁻¹' source_cantorRealBitOneSet n,
          (source_cantorRealBitOneSet_measurable n).preimage htwice, ?_⟩
        ext ω
        change (2 * source_marczewskiRealCode Ω ω ∈
          source_cantorRealBitOneSet n) ↔ _
        rw [← source_countableGenerator_realCode_eq_two_mul_marczewski]
        exact source_countableGenerator_realCode_bit_recovery Ω ω n

end ProSto.Conditioning
