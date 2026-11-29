import ProSto.Brownian.BrownianSourceScalarHolder
import ProSto.Brownian.LLIArbitraryInitialValue

/-! The printed higher-even-moment and continuous-version argument, for
any scalar Brownian motion, and then for arbitrary initial values. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem bm_even_moment_modification {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0→Ω→ℝ)
    (hB : IsBrownianReal B P) (hm : ∀t,Measurable (B t)) (n : ℕ) (hn : 2 ≤ n) :
    ∃ Y : ℝ≥0 → Ω → ℝ,
      SourceKolmogorovModification P B Y
        (2*(n : ℝ)) ((n : ℝ)-1) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 1 ≤ 2*(n : ℝ) := by linarith
  have hp0 : 0 < 2*(n : ℝ) := by linarith
  have hε : 0 < (n : ℝ)-1 := by linarith
  have hc : 0 < brownianStandardAbsMoment (2*(n : ℝ))+1 := by
    linarith [brownianStandardAbsMoment_nonneg (2*(n : ℝ))]
  apply kolcon_full_source_theorem P B
    (2*(n : ℝ)) ((n : ℝ)-1) (brownianStandardAbsMoment (2*(n : ℝ))+1) hp hε hc
    hm
  intro s t
  obtain ⟨hint, heq⟩ := preBrownian_increment_absolute_moment hB.toIsPreBrownianReal
    (2*(n : ℝ)) hp0 s t
  refine ⟨hint, ?_⟩
  rw [heq]
  have hpEq : 2*(n : ℝ)/2 = n := by ring
  have hεEq : 1+((n : ℝ)-1) = n := by ring
  rw [hpEq, hεEq]
  gcongr
  linarith

theorem bm_all_subcritical_holder {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0→Ω→ℝ)
    (hB : IsBrownianReal B P) (hm : ∀t,Measurable (B t)) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∀ γ : ℝ, 0 < γ → γ < 1/2 →
      ∃ C : ℝ≥0, ∀ s t : ℝ≥0, s ≤ T → t ≤ T →
        edist (B s ω) (B t ω) ≤ C*edist s t^γ := by
  have hnAE (n : ℕ) : ∀ᵐ ω ∂P, 2 ≤ n →
      ∀ T : ℝ≥0, ∀ γ : ℝ, 0 < γ → γ < ((n : ℝ)-1)/(2*(n : ℝ)) →
        ∃ C : ℝ≥0, ∀ s t : ℝ≥0, s ≤ T → t ≤ T →
          edist (B s ω) (B t ω) ≤ C*edist s t^γ := by
    by_cases hn : 2 ≤ n
    · obtain ⟨Y, hY⟩ := bm_even_moment_modification P B hB hm n hn
      filter_upwards [kolcon_continuous_versions_indistinguishable P B Y hB.cont
          (Filter.Eventually.of_forall hY.continuous) (fun t=>(hY.ae_eq t).symm), hY.holder_paths] with ω heq hω
      intro _ T γ hγ hγlt
      obtain ⟨C, hC⟩ := hω T γ hγ hγlt
      exact ⟨C, fun s t hs ht => by simpa only [heq] using hC s t hs ht⟩
    · exact Filter.Eventually.of_forall (fun ω h => (hn h).elim)
  filter_upwards [ae_all_iff.mpr hnAE] with ω hω
  intro T γ hγ hγlt
  obtain ⟨n, hn, hcap⟩ := brownian_subcritical_exponent_even_order γ hγlt
  exact hω n hn T γ hγ hcap


theorem bm_arbitrary_initial_all_subcritical_holder {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0→Ω→ℝ)
    (hm : ∀t,Measurable (B t)) (hi : HasIndepIncrements B P)
    (hl : ∀s t : ℝ≥0,s≤t→HasLaw (fun ω=>B t ω-B s ω) (gaussianReal 0 (t-s)) P)
    (hc : ∀ᵐ ω ∂P,Continuous (fun t=>B t ω)) :
    ∀ᵐ ω ∂P,∀T:ℝ≥0,∀γ:ℝ,0<γ→γ<1/2→
      ∃C:ℝ≥0,∀s t:ℝ≥0,s≤T→t≤T→edist (B s ω) (B t ω)≤C*edist s t^γ := by
  have hC := lli_center_isBrownian hi hl hc
  filter_upwards [bm_all_subcritical_holder P _ hC (fun t=>(hm t).sub (hm 0))] with ω hω
  intro T γ hγ hγlt
  obtain ⟨C,hC⟩ := hω T γ hγ hγlt
  exact ⟨C,fun s t hs ht=>by simpa only [edist_sub_right] using hC s t hs ht⟩
end ProSto.Brownian
