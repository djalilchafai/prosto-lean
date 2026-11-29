import ProSto.Basics.SourceConvergenceConverses
import Mathlib.Probability.CentralLimitTheorem

/-! The weak, probability, and extracted almost sure limits in ch-rappels.tex
lines 561–564, using the source normalization from line 558. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ProbabilityTheory Real
noncomputable section
namespace ProSto.Basics

theorem source_iterated_logarithm_weak_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (X i))
    (h2 : MemLp (X 0) 2 P) (hi : iIndepFun X P)
    (hl : ∀ i, IdentDistrib (X i) (X 0) P P) (hv : 0<Var[X 0;P]) :
    let σ := Real.sqrt (Var[X 0;P])
    let Z := fun (n : ℕ) ω => Real.sqrt n / (σ * Real.sqrt (2*Real.log (Real.log n))) *
      ((∑ i ∈ Finset.range n, X i ω)/(n:ℝ) - ∫ z, X 0 z ∂P)
    TendstoInDistribution Z atTop (fun _ : Ω => (0:ℝ)) (fun _ => P) P ∧
      SourceProbabilityConverges P Z 0 ∧
      ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂P, Tendsto (fun n => Z (ns n) ω) atTop (𝓝 0) := by
  intro σ Z
  let μ := gaussianReal 0 Var[X 0;P].toNNReal
  let S := fun (n : ℕ) ω => (Real.sqrt n)⁻¹ * ((∑ i ∈ Finset.range n, X i ω)-(n:ℝ)*(∫ z, X 0 z ∂P))
  have law : HasLaw id μ μ := ⟨measurable_id.aemeasurable,Measure.map_id⟩
  have clt : TendstoInDistribution S atTop id (fun _ => P) μ :=
    tendstoInDistribution_inv_sqrt_mul_sum_sub law h2 hi hl
  let b := fun (n : ℕ) => 1/(σ*Real.sqrt (2*Real.log (Real.log n)))
  have hσ : 0<σ := Real.sqrt_pos.mpr hv
  have hb : Tendsto b atTop (𝓝 0) := by
    apply tendsto_const_nhds.div_atTop
    exact (Real.tendsto_sqrt_atTop.comp ((Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul_atTop (by norm_num : (0:ℝ)<2))).const_mul_atTop hσ
  have hbp : TendstoInMeasure P (fun n _ => b n) atTop (fun _ => (0:ℝ)) :=
    tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const) (ae_of_all _ fun _ => hb)
  have sl := clt.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g:=fun xy : ℝ × ℝ => xy.1*xy.2) (by fun_prop) hbp (fun _ => aemeasurable_const)
  have identity (n : ℕ) (ω : Ω) : S n ω * b n = Z n ω := by
    by_cases hz : n=0
    · simp [hz,S,b,Z]
    have hn : (n:ℝ) ≠ 0 := by exact_mod_cast hz
    have hs : Real.sqrt n≠0 := (Real.sqrt_pos.mpr (by positivity : (0:ℝ)<n)).ne'
    by_cases hlog : Real.sqrt (2*Real.log (Real.log n))=0
    · simp only [S,b,Z,hlog,mul_zero,div_zero,zero_mul]
    dsimp only [S,b,Z]
    field_simp [hn,hs,hlog,hσ.ne']
    rw [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)]
  have weak : TendstoInDistribution Z atTop (fun _ : Ω => (0:ℝ)) (fun _ => P) P := by
    have hh : TendstoInDistribution Z atTop (fun _ : ℝ => (0:ℝ)) (fun _ => P) μ :=
      sl.congr (fun n => ae_of_all _ fun ω => identity n ω) (ae_of_all _ fun x => mul_zero _)
    refine ⟨hh.forall_aemeasurable,aemeasurable_const,?_⟩
    convert! hh.tendsto using 2; simp
  have pr := source_weak_to_probability_at_ae_constant (P:=P) Z (fun _ => 0) (c:=0)
    (fun n => by dsimp [Z]; fun_prop) EventuallyEq.rfl weak
  have mid : TendstoInMeasure P Z atTop 0 := tendstoInMeasure_iff_measureReal_dist.mpr pr
  exact ⟨weak,pr,mid.exists_seq_tendsto_ae⟩

end ProSto.Basics
