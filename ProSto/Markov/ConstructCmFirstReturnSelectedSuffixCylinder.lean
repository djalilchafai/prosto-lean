import ProSto.Markov.ConstructCmFirstReturnSuffixCylinder

/-!
# First-return suffix formula restricted to a set of finite histories

Source: `ch-markov.tex:634–649`. At a fixed return time, an event from the
finite past selects a subfamily of the first-return histories. This module
proves the suffix-cylinder factorization for that selected family. The
identification of every event in the stopped sigma-algebra with such
finite-history selections, and the extension to arbitrary suffix events,
remain separate.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace ProSto.Markov

/-- For a fixed time `t`, finite-past condition `C` on the whole prefix, and
finite suffix cylinder starting at `x`, the selected return histories have
the same suffix factor as each individual history. -/
theorem constructCmPathLaw_selectedFirstReturnSuffix_cylinder_mass
    {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]
    (ν : E → ℝ≥0∞) (hν : ∑' x, ν x = 1)
    (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1)
    (default x : E) (T : (ℕ → E) → Option ℕ)
    (hFirst : ∀ᵐ ω ∂(ProSto.Poisson.nonExplosionConstructCmPathLaw
      ν hν K hK default),
      FirstReturnTimeAt (fun n ω => ω n) x T ω)
    (t m : ℕ) (C : Set (Fin (t + 1) → E))
    (b : Fin (m + 1) → E) (hb : b 0 = x) :
    (ProSto.Poisson.nonExplosionConstructCmPathLaw ν hν K hK default)
      {ω | T ω = some t ∧
        ProSto.Poisson.nonExplosionPathPrefixE t ω ∈ C ∧
        constructCmPathSuffixSegment t m ω = b} =
      (∑' a : {a : FirstReturnPrefixSlice x t // a.val ∈ C},
        constructCmEFinitePathWeight ν K t a.val.val) *
        (∏ j : Fin m, K (b ⟨j.val, by omega⟩) (b ⟨j.val + 1, by omega⟩)) := by
  classical
  let μ := ProSto.Poisson.nonExplosionConstructCmPathLaw ν hν K hK default
  let histories := FirstReturnPrefixSlice x t
  let selected := {a : histories // a.val ∈ C}
  let jointCylinder (a : selected) :=
    {ω : ℕ → E | ProSto.Poisson.nonExplosionPathPrefixE t ω = a.val.val ∧
      constructCmPathSuffixSegment t m ω = b}
  let tailWeight := ∏ j : Fin m,
    K (b ⟨j.val, by omega⟩) (b ⟨j.val + 1, by omega⟩)
  letI : Countable histories := Subtype.val_injective.countable
  letI : Countable selected := Subtype.val_injective.countable
  have hFiber := firstReturnFiber_ae_eq_historyCylinderUnion μ
    (fun n ω => ω n) x T hFirst t
  have hJoint : {ω | T ω = some t ∧
      ProSto.Poisson.nonExplosionPathPrefixE t ω ∈ C ∧
      constructCmPathSuffixSegment t m ω = b} =ᵐ[μ]
      ⋃ a : selected, jointCylinder a := by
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
    · rintro ⟨hT, hC, hSuffix⟩
      obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (hiff.mp hT)
      let a' : selected := ⟨a, by
        have hPrefix : ProSto.Poisson.nonExplosionPathPrefixE t ω = a.val := by
          funext i
          simpa [ProSto.Poisson.nonExplosionPathPrefixE] using ha i
        exact hPrefix.symm ▸ hC⟩
      refine Set.mem_iUnion.mpr ⟨a', ?_⟩
      exact ⟨by
        funext i
        exact ha i, hSuffix⟩
    · intro hUnion
      obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hUnion
      change ProSto.Poisson.nonExplosionPathPrefixE t ω = a.val.val ∧
        constructCmPathSuffixSegment t m ω = b at ha
      have hPrefix : ω ∈ {ω | ∀ i : Fin (t + 1), ω i.val = a.val.val i} := by
        intro i
        simpa [ProSto.Poisson.nonExplosionPathPrefixE] using congrFun ha.1 i
      have hT := hiff.mpr (Set.mem_iUnion.mpr ⟨a.val, hPrefix⟩)
      exact ⟨hT, ha.1.symm ▸ a.property, ha.2⟩
  have hDisj : Pairwise (Function.onFun Disjoint jointCylinder) := by
    intro a₁ a₂ hne
    change Disjoint (jointCylinder a₁) (jointCylinder a₂)
    rw [Set.disjoint_left]
    intro ω hω₁ hω₂
    apply hne
    apply Subtype.ext
    apply Subtype.ext
    funext i
    exact (congrFun hω₁.1 i).symm.trans (congrFun hω₂.1 i)
  have hMeas (a : selected) : MeasurableSet (jointCylinder a) := by
    apply MeasurableSet.inter
    · change MeasurableSet
        ((ProSto.Poisson.nonExplosionPathPrefixE t) ⁻¹' {a.val.val})
      exact (measurableSet_singleton a.val.val).preimage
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
    (∑' a : selected, μ (jointCylinder a)) =
        ∑' a : selected,
          constructCmEFinitePathWeight ν K t a.val.val * tailWeight := by
      apply tsum_congr
      intro a
      have hEnd : a.val.val (Fin.last t) = b 0 :=
        a.val.property.2.2.1.trans hb.symm
      change μ {ω | ProSto.Poisson.nonExplosionPathPrefixE t ω = a.val.val ∧
        constructCmPathSuffixSegment t m ω = b} = _
      exact constructCmPathLaw_prefix_suffix_cylinder ν hν K hK default
        t m a.val.val b hEnd
    _ = (∑' a : selected, constructCmEFinitePathWeight ν K t a.val.val) *
        tailWeight := ENNReal.tsum_mul_right

end ProSto.Markov
