import ProSto.Brownian.SourceConstructionIntroduction

/-! L² representatives of the Gaussian series need not give continuous paths,
French lines 1355–1357. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace ProSto.Brownian

private noncomputable def spikeTime (x : ℝ) : unitInterval :=
  ⟨(1+Real.exp x)⁻¹, (inv_pos.mpr (by positivity)).le,
    (inv_le_one₀ (by positivity)).mpr (by linarith [Real.exp_pos x])⟩

private theorem spikeTime_inj : Function.Injective spikeTime := by
  intro x y h
  have he := congrArg Subtype.val h
  change (1+Real.exp x)⁻¹ = (1+Real.exp y)⁻¹ at he
  exact Real.exp_injective (add_left_cancel (inv_inj.mp he))

/-- There are genuine Brownian L²-series representatives with the correct
finite-dimensional laws but with every path discontinuous on [0,1]. -/
theorem premb_source_discontinuous_representatives :
    let P := preBrownianNormalProduct
    let B := brownianSourceScalarModel
    let Z := preBrownianNormalLp P (fun n (ω : PreBrownianNormalSample) => ω n) preBrownianNormalProduct_law
    ∃ V : unitInterval → PreBrownianNormalSample → ℝ,
      (∀ u, Measurable (V u) ∧ V u =ᵐ[P] B (kolconUnitTime u)) ∧
      (∀ I : Finset unitInterval, IdentDistrib (fun ω => I.restrict (fun u => V u ω))
        (fun ω => I.restrict (fun u => B (kolconUnitTime u) ω)) P P) ∧
      (∀ u : unitInterval,
        let f := actualHilbertSequenceEmbedding ActualBrownianHilbert (brownianTimeVector (kolconUnitTime u))
        ∃ L : Lp ℝ 2 P, HasSum (fun n => inner ℝ f (preBrownianSequenceBasis n) • Z n) L ∧
          (L : PreBrownianNormalSample → ℝ) =ᵐ[P] V u) ∧
      ∀ ω, ¬ Continuous (fun u => V u ω) ∧ ∀ F : ℕ → unitInterval → ℝ,
        (∀ n, Continuous (F n)) → ¬ TendstoUniformly F (fun u => V u ω) atTop := by
  classical
  let S := fun (u : unitInterval) => {x : ℝ | spikeTime x = u}
  have hcnt (u : unitInterval) : (S u).Countable :=
    (show (S u).Subsingleton from fun _ hx _ hy => spikeTime_inj (hx.trans hy.symm)).countable
  let A := fun u => (fun ω : PreBrownianNormalSample => ω 0) ⁻¹' S u
  let V := fun u ω => brownianSourceScalarModel (kolconUnitTime u) ω +
    (A u).indicator (fun _ => (1 : ℝ)) ω
  have hm (u) : Measurable (V u) := (brownianSourceScalarModel_measurable _).add
    (measurable_const.indicator ((hcnt u).measurableSet.preimage (measurable_pi_apply 0)))
  have he (u) : V u =ᵐ[preBrownianNormalProduct] brownianSourceScalarModel (kolconUnitTime u) := by
    let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal (by norm_num)
    have hz : preBrownianNormalProduct (A u) = 0 := ((preBrownianNormalProduct_law 0).measure_eq
      (hcnt u).measurableSet).trans ((hcnt u).measure_zero _)
    have hne : ∀ᵐ ω ∂preBrownianNormalProduct, ω ∉ A u := ae_iff.mpr (by simpa using hz)
    exact hne.mono fun ω hw => by simp [V,indicator_of_notMem hw]
  refine ⟨V,fun u => ⟨hm u,he u⟩,?_,?_,?_⟩
  · intro I
    apply IdentDistrib.of_ae_eq ((Measurable.of_eval (fun i : I => hm i)).aemeasurable)
    filter_upwards [ae_all_iff.mpr (fun i : I => he i)] with ω hh
    exact funext hh
  · intro u
    obtain ⟨L,hL,hl⟩ := construction_intro_orthogonal_series.2.2.2.2.2 (kolconUnitTime u)
    exact ⟨L,hL,hl.trans (he u).symm⟩
  · intro ω
    let z := spikeTime (ω 0)
    have hpos : 0 < (z : ℝ) := inv_pos.mpr (by positivity)
    have hz : z ≠ 0 := fun h => hpos.ne' (congrArg Subtype.val h)
    let J := fun u => (A u).indicator (fun _ => (1 : ℝ)) ω
    have hj0 : J 0 = 0 := indicator_of_notMem (show ω ∉ A 0 from hz) _
    have hj1 : J z = 1 := indicator_of_mem (show ω ∈ A z from rfl) _
    have hnc : ¬ Continuous (fun u => V u ω) := by
      intro hv
      have hbase := (brownianSourceScalarModel_modification.continuous ω).comp
        (show Continuous kolconUnitTime from continuous_subtype_val.subtype_mk _)
      have hj : Continuous J := by
        have h := hv.sub hbase
        change Continuous (fun u => (brownianSourceScalarModel (kolconUnitTime u) ω + J u) - brownianSourceScalarModel (kolconUnitTime u) ω) at h
        simpa only [add_sub_cancel_left] using h
      obtain ⟨u,_,hu⟩ := intermediate_value_Icc (show (0 : unitInterval) ≤ z from bot_le)
        hj.continuousOn (show (1/2 : ℝ) ∈ Icc (J 0) (J z) by rw [hj0,hj1]; constructor <;> norm_num)
      by_cases hh : ω ∈ A u
      · rw [show J u = 1 from indicator_of_mem hh _] at hu
        norm_num at hu
      · rw [show J u = 0 from indicator_of_notMem hh _] at hu
        norm_num at hu
    exact ⟨hnc,fun F hc hu => hnc (hu.continuous (Eventually.of_forall hc).frequently)⟩

end ProSto.Brownian
