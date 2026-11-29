import ProSto.Markov.ConstructCmFirstReturnCylinderPartition
import ProSto.Markov.ConstructCmFiniteSuffixCylinder

/-!
# Finite suffix cylinders on a first-return fiber

Source: `ch-markov.tex:634–649`. For one fixed finite return time and one
finite cylinder of the shifted path, this module partitions the event by the
finite first-return histories, applies the already proved prefix/suffix
cylinder formula to each history, and sums the disjoint masses. The extension
to an arbitrary event in the stopped sigma-algebra and to an arbitrary Borel
event of the whole suffix remains separate.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace ProSto.Markov

/-- On a fixed finite first-return fiber, the probability of a finite suffix
cylinder is the suffix transition weight times the total mass of the
first-return histories at that time. -/
theorem constructCmPathLaw_firstReturnSuffix_cylinder_mass
    {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]
    (ν : E → ℝ≥0∞) (hν : ∑' x, ν x = 1)
    (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1)
    (default x : E) (T : (ℕ → E) → Option ℕ)
    (hFirst : ∀ᵐ ω ∂(ProSto.Poisson.nonExplosionConstructCmPathLaw
      ν hν K hK default),
      FirstReturnTimeAt (fun n ω => ω n) x T ω)
    (t m : ℕ) (b : Fin (m + 1) → E)
    (hb : b 0 = x) :
    (ProSto.Poisson.nonExplosionConstructCmPathLaw ν hν K hK default)
      {ω | T ω = some t ∧ constructCmPathSuffixSegment t m ω = b} =
      (∑' a : FirstReturnPrefixSlice x t,
        constructCmEFinitePathWeight ν K t a.val) *
        (∏ j : Fin m, K (b ⟨j.val, by omega⟩) (b ⟨j.val + 1, by omega⟩)) := by
  classical
  let μ := ProSto.Poisson.nonExplosionConstructCmPathLaw ν hν K hK default
  let histories := FirstReturnPrefixSlice x t
  let tailWeight := ∏ j : Fin m,
    K (b ⟨j.val, by omega⟩) (b ⟨j.val + 1, by omega⟩)
  let suffixEvent := {ω : ℕ → E |
    constructCmPathSuffixSegment t m ω = b}
  let historyCylinder (a : histories) :=
    {ω : ℕ → E | ProSto.Poisson.nonExplosionPathPrefixE t ω = a.val}
  let jointCylinder (a : histories) :=
    {ω : ℕ → E | ProSto.Poisson.nonExplosionPathPrefixE t ω = a.val ∧
      constructCmPathSuffixSegment t m ω = b}
  let indexType := histories
  letI : Countable indexType := Subtype.val_injective.countable
  have hFiber := firstReturnFiber_ae_eq_historyCylinderUnion μ
    (fun n ω => ω n) x T hFirst t
  have hJoint : {ω | T ω = some t ∧
      constructCmPathSuffixSegment t m ω = b} =ᵐ[μ]
      ⋃ a : indexType, jointCylinder a := by
    filter_upwards [hFiber] with ω hω
    change (T ω = some t) = (ω ∈ ⋃ a : histories,
      {ω | ∀ i : Fin (t + 1), ω i.val = a.val i}) at hω
    have hiff : (T ω = some t) ↔
        ω ∈ ⋃ a : histories, {ω | ∀ i : Fin (t + 1), ω i.val = a.val i} := by
      constructor
      · intro hT
        exact hω ▸ hT
      · intro hUnion
        exact hω.symm ▸ hUnion
    apply propext
    constructor
    · rintro ⟨hT, hSuffix⟩
      have hUnion := hiff.mp hT
      obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hUnion
      refine Set.mem_iUnion.mpr ⟨a, ?_⟩
      constructor
      · funext i
        exact ha i
      · exact hSuffix
    · intro hUnion
      obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hUnion
      change ProSto.Poisson.nonExplosionPathPrefixE t ω = a.val ∧
        constructCmPathSuffixSegment t m ω = b at ha
      have hPrefix : ω ∈ {ω | ∀ i : Fin (t + 1), ω i.val = a.val i} := by
        intro i
        simpa [ProSto.Poisson.nonExplosionPathPrefixE] using congrFun ha.1 i
      exact ⟨hiff.mpr (Set.mem_iUnion.mpr ⟨a, by
        exact hPrefix⟩), ha.2⟩
  have hDisj : Pairwise (Function.onFun Disjoint jointCylinder) := by
    intro a₁ a₂ hne
    change Disjoint (jointCylinder a₁) (jointCylinder a₂)
    rw [Set.disjoint_left]
    intro ω hω₁ hω₂
    apply hne
    apply Subtype.ext
    funext i
    exact (congrFun hω₁.1 i).symm.trans (congrFun hω₂.1 i)
  have hMeas (a : indexType) : MeasurableSet (jointCylinder a) := by
    apply MeasurableSet.inter
    · change MeasurableSet
        ((ProSto.Poisson.nonExplosionPathPrefixE t) ⁻¹' {a.val})
      exact (measurableSet_singleton a.val).preimage
        (ProSto.Poisson.measurable_nonExplosionPathPrefixE (E := E) t)
    · change MeasurableSet
        ((constructCmPathSuffixSegment t m) ⁻¹' {b})
      have hMeasSuffix : Measurable
          (constructCmPathSuffixSegment (E := E) t m) := by
        apply measurable_pi_lambda
        intro j
        exact measurable_pi_apply (t + j.val)
      exact (measurableSet_singleton b).preimage hMeasSuffix
  rw [measure_congr hJoint, measure_iUnion hDisj hMeas]
  calc
    (∑' a : indexType, μ (jointCylinder a)) =
        ∑' a : indexType,
          constructCmEFinitePathWeight ν K t a.val * tailWeight := by
      apply tsum_congr
      intro a
      have hEnd : a.val (Fin.last t) = b 0 := by
        exact a.property.2.2.1.trans hb.symm
      change μ {ω | ProSto.Poisson.nonExplosionPathPrefixE t ω = a.val ∧
        constructCmPathSuffixSegment t m ω = b} = _
      exact constructCmPathLaw_prefix_suffix_cylinder ν hν K hK default
        t m a.val b hEnd
    _ = (∑' a : indexType, constructCmEFinitePathWeight ν K t a.val) *
        tailWeight := by
      rw [ENNReal.tsum_mul_right]

end ProSto.Markov
