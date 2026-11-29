import ProSto.Brownian.WienerIntegralPropertiesFullSourceTheorem
import ProSto.Brownian.SourceBrownianProgressiveRepresentative

/-! A version of the truncated Wiener integral which is both naturally
adapted and almost surely continuous on the original sample space. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))

theorem source_wiener_progressive_continuous_martingale (f : SourceWienerHilbert) :
    let F := sourceWienerIntegralFiltration B hm
    let X := fun t => sourceWienerVariable P B hB (sourceWienerPast t f)
    ∃ M : ℝ≥0 → Ω → ℝ, Martingale M F P ∧ IsStronglyProgressive F M ∧
      (∀ t, M t =ᵐ[P] X t) ∧ (∀ᵐ ω ∂P, Continuous (fun t => M t ω)) ∧
      ∃ Z : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (Z t)) ∧
        (∀ ω, Continuous (fun t => Z t ω)) ∧ (∀ᵐ ω ∂P, ∀ t, M t ω = Z t ω) := by
  let F := sourceWienerIntegralFiltration B hm
  let X := fun t => sourceWienerVariable P B hB (sourceWienerPast t f)
  let N := sourceWienerMartingale P B hB hm f
  have hN : Martingale N F P := sourceWienerMartingale_isMartingale P B hB hm f
  have hNX (t) : N t =ᵐ[P] X t := sourceWienerMartingale_ae P B hB hm f t
  obtain ⟨Z, hmZ, hcZ, heZ⟩ := sourceWiener_continuous_modification_exists P B hB hm f
  let M := sourceBrownianProgressiveRepresentative N
  have hM : IsStronglyProgressive F M := sourceBrownianProgressiveRepresentative_progressive F N
    (fun t => (hN.1 t).measurable)
  have hdyad (n k : ℕ) : N ((k : ℝ≥0)/2^n) =ᵐ[P] Z ((k : ℝ≥0)/2^n) :=
    (hNX _).trans (heZ _).symm
  have hpath : ∀ᵐ ω ∂P, ∀ t, M t ω = Z t ω := by
    filter_upwards [ae_all_iff.mpr (fun n => ae_all_iff.mpr (hdyad n))] with ω hω
    intro t
    have he (n : ℕ) : N (brownianDyadicLower n t) ω = Z (brownianDyadicLower n t) ω :=
      hω n (Nat.floor ((t:ℝ)*2^n))
    exact (((hcZ ω).continuousAt.tendsto.comp (brownianDyadicLower_tendsto t)).congr'
      (Eventually.of_forall fun n => (he n).symm)).limUnder_eq
  have hMN (t) : M t =ᵐ[P] N t := by
    have hMZ : M t =ᵐ[P] Z t := hpath.mono fun _ he => he t
    exact hMZ.trans ((heZ t).trans (hNX t).symm)
  refine ⟨M, ⟨hM.stronglyAdapted, ?_⟩, hM, fun t => (hMN t).trans (hNX t),
    hpath.mono (fun ω hω => (hcZ ω).congr (fun t => (hω t).symm)), Z, hmZ, hcZ, hpath⟩
  intro s t hst
  exact (condExp_congr_ae (hMN t)).trans ((hN.2 s t hst).trans (hMN s).symm)

/-- The original time section is the L² limit of the actual partial sums
with independent standard Gaussian coefficients. -/
theorem source_wiener_basis_expansion_with_iid (e : HilbertBasis ℕ ℝ SourceWienerHilbert) :
    let Y := fun n => sourceWienerVariable P B hB (e n)
    iIndepFun Y P ∧ (∀ n, HasLaw (Y n) (gaussianReal 0 1) P) ∧
    (∀ t : ℝ≥0, (sourceWienerBrownianLp P B hB t : Ω → ℝ) =ᵐ[P] B t ∧
      Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N,
        (∫ s in Ioc (0 : ℝ) t, (e i) s) • sourceWienerIntegral P B hB (e i))
        atTop (𝓝 (sourceWienerBrownianLp P B hB t))) :=
  ⟨(sourceWienerBasis_iid P B hB e).1, (sourceWienerBasis_iid P B hB e).2,
    fun t => ⟨sourceWienerBrownianLp_ae P B hB t, (sourceWienerBasis_Brownian_hasSum P B hB e t).tendsto_sum_nat⟩⟩

end ProSto.Brownian
