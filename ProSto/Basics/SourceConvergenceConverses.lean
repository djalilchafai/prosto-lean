import ProSto.Basics.ConvergenceRelationsFull
import ProSto.Basics.SlutskyConstantLimitInProbability
import Mathlib.MeasureTheory.Function.UniformIntegrable

/-! The two converse assertions in `ch-rappels.tex`, lines 348–365. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace ProSto.Basics

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

/-- For every bounded continuous barrier as printed, the deviation probability
is its indicator expectation, bounded by the tested expectation, which tends to
zero under weak convergence to an almost surely constant observation. -/
theorem source_weak_constant_barrier (X : ℕ → Ω → ℝ) (Z : Ω → ℝ) {c ε : ℝ}
    (hm : ∀ n, Measurable (X n)) (hz : Z =ᵐ[P] fun _ => c)
    (hw : TendstoInDistribution X atTop Z (fun _ => P) P)
    (f : ℝ →ᵇ ℝ) (hf : f c = 0) (hg : ∀ x, (Ioo (c-ε) (c+ε))ᶜ.indicator (fun _ => (1:ℝ)) x ≤ f x) :
    let I := (Ioo (c-ε) (c+ε))ᶜ.indicator (fun _ => (1:ℝ))
    (∀ n, P.real {ω | ε ≤ |X n ω - Z ω|} = ∫ ω, I (X n ω) ∂P) ∧
    (∀ n, (∫ ω, I (X n ω) ∂P) ≤ ∫ ω, f (X n ω) ∂P) ∧
    Tendsto (fun n => ∫ ω, f (X n ω) ∂P) atTop (𝓝 0) := by
  intro I
  let A := fun n => X n ⁻¹' (Ioo (c-ε) (c+ε))ᶜ
  have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_Ioo.compl.preimage (hm n)
  have hI (n : ℕ) : (fun ω => I (X n ω)) = (A n).indicator (fun _ => (1:ℝ)) := by
    ext ω
    by_cases h : X n ω ∈ (Ioo (c-ε) (c+ε))ᶜ
    · exact (indicator_of_mem h _).trans (indicator_of_mem (show ω ∈ A n from h) (fun _ : Ω => (1:ℝ))).symm
    · exact (indicator_of_notMem h _).trans (indicator_of_notMem (show ω ∉ A n from h) (fun _ : Ω => (1:ℝ))).symm
  have hprob (n : ℕ) : {ω | ε ≤ |X n ω - Z ω|} =ᵐ[P] A n := by
    filter_upwards [hz] with ω hω
    simp only [A,mem_preimage,mem_compl_iff,mem_Ioo]
    rw [show Z ω = c from hω, ← not_lt,abs_lt]
    apply not_congr
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  have htest := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hw.forall_aemeasurable
    hw.aemeasurable_limit).mp hw f
  have hzero : (∫ ω, f (Z ω) ∂P) = 0 := by
    rw [integral_congr_ae (hz.mono fun ω hω => congrArg f hω),integral_const]
    simp [hf]
  rw [hzero] at htest
  refine ⟨?_,?_,htest⟩
  · intro n
    rw [measureReal_congr (hprob n),hI,integral_indicator_const _ (hA n)]
    simp
  · intro n
    have hIi : Integrable (fun ω => I (X n ω)) P := hI n ▸ (integrable_const _).indicator (hA n)
    have hfi : Integrable (fun ω => f (X n ω)) P := Integrable.of_bound
      ((f.continuous.measurable.comp (hm n)).aestronglyMeasurable) ‖f‖
      (Eventually.of_forall fun ω => f.norm_coe_le_norm _)
    exact integral_mono hIi hfi (fun ω => hg (X n ω))

/-- Convergence in law to Z almost surely equal to c implies convergence in
probability to the actual Z on this probability space. -/
theorem source_weak_to_probability_at_ae_constant (X : ℕ → Ω → ℝ) (Z : Ω → ℝ) {c : ℝ}
    (hm : ∀ n, Measurable (X n)) (hz : Z =ᵐ[P] fun _ => c)
    (hw : TendstoInDistribution X atTop Z (fun _ => P) P) :
    SourceProbabilityConverges P X Z := by
  have ht (g : ℝ → ℝ) (hgc : Continuous g) (hb : ∃ B, ∀ x, |g x| ≤ B) :
      Tendsto (fun n => ∫ ω, g (X n ω) ∂P) atTop (𝓝 (g c)) := by
    obtain ⟨B,hB⟩ := hb
    let f := BoundedContinuousFunction.ofNormedAddCommGroup g hgc B (fun x => by simpa using hB x)
    have h := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hw.forall_aemeasurable
      hw.aemeasurable_limit).mp hw f
    change Tendsto (fun n => ∫ ω, g (X n ω) ∂P) atTop (𝓝 (∫ ω, g (Z ω) ∂P)) at h
    rw [integral_congr_ae (hz.mono fun ω hω => congrArg g hω)] at h
    simpa using h
  intro ε hε
  apply (convergenceInLaw_const_implies_tendstoInMeasure P X c hm ht ε hε).congr
  intro n
  apply measureReal_congr
  filter_upwards [hz] with ω hω
  simp [hω]

/-- With convergence in probability and an integrable limit, the sequence lies
in L¹ and converges there precisely when the observations form a uniformly
integrable family. Integrability of every finite-index term is explicit on the
L¹ side, as required by the course's definition. -/
theorem source_probability_integrable_limit_L1_iff_UI (X : ℕ → Ω → ℝ) (Z : Ω → ℝ)
    (hz : Integrable Z P) (hp : SourceProbabilityConverges P X Z)
    (hm : ∀ n, AEStronglyMeasurable (X n) P) :
    ((∀ n, Integrable (X n) P) ∧
      Tendsto (fun n => eLpNorm (X n - Z) 1 P) atTop (𝓝 0)) ↔ UniformIntegrable X 1 P := by
  have hpr : TendstoInMeasure P X atTop Z := by
    apply tendstoInMeasure_iff_measureReal_dist.mpr
    simpa only [Real.dist_eq,SourceProbabilityConverges] using hp
  have hzL := memLp_one_iff_integrable.mpr hz
  constructor
  · rintro ⟨hi,hL⟩
    have hmL n := memLp_one_iff_integrable.mpr (hi n)
    refine ⟨unifIntegrable_of_tendsto_Lp le_rfl ENNReal.one_ne_top hmL hzL hL,?_⟩
    let U := fun n => (hmL n).toLp (X n)
    let V := hzL.toLp Z
    have hn : Tendsto (fun n => ‖U n-V‖) atTop (𝓝 0) := by
      simp only [U,V,← MemLp.toLp_sub,Lp.norm_toLp]
      simpa only [Function.comp_def,ENNReal.toReal_zero] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hL
    have hU : Tendsto U atTop (𝓝 V) := tendsto_iff_norm_sub_tendsto_zero.mpr hn
    obtain ⟨C,hC⟩ := hU.norm.bddAbove_range
    refine (iSup_le fun n => ?_ : ⨆ n, eLpNorm (X n) 1 P ≤ ENNReal.ofReal C).trans_lt
      ENNReal.ofReal_lt_top
    rw [← ofReal_lpNorm (hmL n)]
    exact ENNReal.ofReal_le_ofReal (by simpa only [U,Lp.norm_toLp,toReal_eLpNorm] using hC (mem_range_self n))
  · intro hu
    exact ⟨fun n => memLp_one_iff_integrable.mp (hu.memLp n),
      tendsto_Lp_finite_of_tendstoInMeasure le_rfl ENNReal.one_ne_top hm hzL hu.1 hpr⟩

end ProSto.Basics
