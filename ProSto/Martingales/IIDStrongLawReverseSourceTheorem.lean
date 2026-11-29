import ProSto.Martingales.IIDEmpiricalSourceReverseRepresentation
import ProSto.Martingales.IIDEmpiricalSourceTailLimit
import ProSto.Martingales.ReverseMartingaleSourceTheorem

/-! Original iid strong-law corollary, ch-martingales.tex:2599ff. The actual
empirical reverse martingale is derived from exchangeability and conditioning
enlargement; the reverse theorem supplies convergence. Removing finite prefixes
gives a genuine tail-measurable limit, and Kolmogorov tail self-independence
forces constancy. Conservation of expectation identifies that constant. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators
namespace ProSto.Martingales
noncomputable section

theorem iidSource_empirical_strongLaw
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Z : ℕ→Ω→ℝ) (hm : ∀ k, Measurable (Z k)) (hint : ∀ k, Integrable (Z k) μ)
    (hi : iIndepFun Z μ) (heq : ∀ i j, IdentDistrib (Z i) (Z j) μ μ) :
    (∀ᵐ ω ∂μ, Tendsto (fun n=>iidSourceMean Z n ω) atTop (𝓝 (∫ ω, Z 0 ω ∂μ))) ∧
      Tendsto (fun n=>eLpNorm (iidSourceMean Z n-fun _=>∫ ω,Z 0 ω ∂μ) 1 μ) atTop (𝓝 0) := by
  have hr := iidSource_empirical_reverseMartingale Z hm hint hi heq
  obtain ⟨_,_,L,hL,hAE,hL1,_⟩ := hr.source_convergence
  have hTailEq : iidSourceEmpiricalLimit Z=ᵐ[μ] L := by
    filter_upwards [hAE] with ω hω
    change (liminf (fun n=>(iidSourceMean Z n ω:EReal)) atTop).toReal=L ω
    rw [(EReal.tendsto_coe.mpr hω).liminf_eq]
    exact EReal.toReal_coe _
  have hTailInt : Integrable (iidSourceEmpiricalLimit Z) μ := hL.congr hTailEq.symm
  have hTailLe : iidSourceTailSigma Z ≤ mΩ :=
    limsup_le_iSup.trans (iSup_le fun k=>(hm k).comap_le)
  have hTailMeas := (iidSourceEmpiricalLimit_tail_measurable Z).stronglyMeasurable
  have hTailSelf : μ[iidSourceEmpiricalLimit Z|iidSourceTailSigma Z]=iidSourceEmpiricalLimit Z :=
    condExp_of_stronglyMeasurable hTailLe hTailMeas hTailInt
  have hTailConst := condExp_indep_eq hTailLe hTailLe hTailMeas
    (iidSourceTailSigma_independent_self Z hm hi)
  rw [hTailSelf] at hTailConst
  have hIntConv := tendsto_integral_of_L1' L
    (Filter.Eventually.of_forall (iidSourceMean_integrable Z hint)) hL1
  have hMeanInt (n : ℕ) : (∫ ω,iidSourceMean Z n ω ∂μ)=∫ ω,Z 0 ω ∂μ :=
    (integral_congr_ae (iidSource_empirical_condExp_representation Z hm hint hi heq n)).symm.trans
      (integral_condExp (iidSourceEmpiricalSigma_le Z hm n))
  have hInitial : (∫ ω,L ω ∂μ)=∫ ω,Z 0 ω ∂μ := by
    apply tendsto_nhds_unique hIntConv
    simpa only [hMeanInt] using (tendsto_const_nhds : Tendsto (fun _ : ℕ=>∫ ω,Z 0 ω ∂μ) atTop (𝓝 (∫ ω,Z 0 ω ∂μ)))
  have hTailMean : (∫ ω,iidSourceEmpiricalLimit Z ω ∂μ)=∫ ω,Z 0 ω ∂μ :=
    (integral_congr_ae hTailEq).trans hInitial
  rw [hTailMean] at hTailConst
  have hLConst : L=ᵐ[μ] fun _=>∫ ω,Z 0 ω ∂μ := hTailEq.symm.trans hTailConst
  constructor
  · filter_upwards [hAE,hLConst] with ω hω hEq
    rwa [hEq] at hω
  · apply hL1.congr'
    filter_upwards with n
    apply eLpNorm_congr_ae
    filter_upwards [hLConst] with ω hω
    simp only [Pi.sub_apply,hω]

/-- Exact source iid SLLN, indexed by Z₀,...,Z_(n-1). The initial zero
average is totalized by real division; it does not affect either limit. -/
theorem iidStrongLaw_reverse_source
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Z : ℕ→Ω→ℝ) (hm : ∀ k, Measurable (Z k)) (hi : iIndepFun Z μ)
    (heq : ∀ k, IdentDistrib (Z k) (Z 0) μ μ) (hInt : Integrable (Z 0) μ) :
    (∀ᵐ ω ∂μ, Tendsto (fun n=>(∑ k∈Finset.range n,Z k ω)/(n:ℝ)) atTop
      (𝓝 (∫ ω,Z 0 ω ∂μ))) ∧
    Tendsto (fun n=>eLpNorm ((fun ω=>(∑ k∈Finset.range n,Z k ω)/(n:ℝ))-
      fun _=>∫ ω,Z 0 ω ∂μ) 1 μ) atTop (𝓝 0) := by
  have hint (k : ℕ) : Integrable (Z k) μ := (heq k).integrable_iff.mpr hInt
  have heq' (i j : ℕ) : IdentDistrib (Z i) (Z j) μ μ := (heq i).trans (heq j).symm
  obtain ⟨hAE,hL1⟩ := iidSource_empirical_strongLaw Z hm hint hi heq'
  constructor
  · filter_upwards [hAE] with ω hω
    apply (tendsto_add_atTop_iff_nat 1).mp
    exact hω
  · apply (tendsto_add_atTop_iff_nat 1).mp
    exact hL1

end
end ProSto.Martingales
