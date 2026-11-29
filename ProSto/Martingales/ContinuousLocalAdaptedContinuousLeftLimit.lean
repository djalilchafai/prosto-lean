import ProSto.Martingales.ContinuousLocalAdaptedLeftLimitData

/-! The actual original-filtration liminf candidate has AE continuous paths,
derived from the common compact subsequence. No continuity or adapted-version
contract is added to the primitive bounded-martingale inputs. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

lemma continuousLocal_continuous_of_compact_cover (R : ℝ≥0 → ℝ)
    (Z : ∀ T : ℕ, C(Icc (0 : ℝ≥0) (T : ℝ≥0),ℝ))
    (he : ∀ T : ℕ, ∀ t : Icc (0 : ℝ≥0) (T : ℝ≥0), R t=Z T t) : Continuous R := by
  apply continuous_iff_continuousAt.2
  intro s
  obtain ⟨T,hT⟩ := exists_nat_gt (s : ℝ)
  have hsT : s < (T : ℝ≥0) := by exact_mod_cast hT
  let clip : ℝ≥0 → Icc (0 : ℝ≥0) (T : ℝ≥0) := fun t => ⟨min t (T : ℝ≥0),⟨bot_le,min_le_right _ _⟩⟩
  have hclip : Continuous clip := Continuous.subtype_mk (continuous_id.min continuous_const) _
  have hf : Continuous (fun t => Z T (clip t)) := (Z T).continuous.comp hclip
  have hlocal : R =ᶠ[𝓝 s] (fun t => Z T (clip t)) := by
    filter_upwards [eventually_lt_nhds hsT] with t ht
    have hc : clip t=⟨t,⟨bot_le,ht.le⟩⟩ := Subtype.ext (min_eq_left ht.le)
    rw [hc]
    exact he T ⟨t,⟨bot_le,ht.le⟩⟩
  exact hf.continuousAt.congr_of_eventuallyEq hlocal

/-- Actual raw adaptation and AE continuity are both derived on the original
probability space. Generic bracket existence and QV identification remain
subsequent obligations; this endpoint constructs the left-sum limit process. -/
theorem continuousLocal_adapted_continuousLeft_limit {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M F P)
    (K : ℝ) (hK : 0 ≤ K) (hbM : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ K)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) :
    ∃ u : ℕ → ℕ, (∀ k, k ≤ u k) ∧ StronglyAdapted F (continuousLocal_dyadicLeftLiminf M u) ∧
      (∀ᵐ ω ∂P, Continuous (fun t => continuousLocal_dyadicLeftLiminf M u t ω)) ∧
      (∀ ω, continuousLocal_dyadicLeftLiminf M u 0 ω=0) ∧
      ∀ᵐ ω ∂P, ∀ T : ℕ, ∀ t : Icc (0 : ℝ≥0) (T : ℝ≥0),
        continuousLocal_dyadicLeftLiminf M u t ω=
          (continuousLocal_compactLeftLimit hM K hK hbM hc T : Ω → C(Icc (0 : ℝ≥0) (T : ℝ≥0),ℝ)) ω t ∧
        Tendsto (fun k => continuousLocal_globalDyadicLeft M (u k) t ω) atTop
          (𝓝 ((continuousLocal_compactLeftLimit hM K hK hbM hc T :
            Ω → C(Icc (0 : ℝ≥0) (T : ℝ≥0),ℝ)) ω t)) := by
  obtain ⟨u,hu,hadapt,hzero,hdata⟩ := continuousLocal_adaptedLeft_limit_data hM K hK hbM hc
  refine ⟨u,hu,hadapt,?_,hzero,hdata⟩
  filter_upwards [hdata] with ω hω
  exact continuousLocal_continuous_of_compact_cover (fun t => continuousLocal_dyadicLeftLiminf M u t ω)
    (fun T => (continuousLocal_compactLeftLimit hM K hK hbM hc T : Ω → C(Icc (0 : ℝ≥0) (T : ℝ≥0),ℝ)) ω)
    (fun T t => (hω T t).1)

end
end ProSto.Martingales
