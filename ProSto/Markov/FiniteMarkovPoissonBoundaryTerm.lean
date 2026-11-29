import ProSto.Markov.FiniteMarkovPoissonEquation
import ProSto.Markov.FiniteMarkovCompensatedProcess
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The printed bounded Poisson boundary term tends to zero in probability,
and the literal sqrt(n)(average−μf) has the exact martingale decomposition. -/
open MeasureTheory ProbabilityTheory Classical Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {E Ω : Type*} [Fintype E] [DecidableEq E]
  [MeasurableSpace E] [MeasurableSingletonClass E] [MeasurableSpace Ω]

def finiteMarkovBoundaryTerm (S : SourceMarkovProcess Ω E) (g : E → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (g (S.trajectory ω n)-g (S.trajectory ω 0))/Real.sqrt (n : ℝ)

def finiteMarkovNormalizedSum (S : SourceMarkovProcess Ω E) (μ : Measure E) (f : E → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  Real.sqrt (n : ℝ)*((∑ k ∈ Finset.range n,f (S.trajectory ω k))/(n : ℝ)-finiteMarkovMean μ f)

theorem finiteMarkovBoundaryTerm_measurable (S : SourceMarkovProcess Ω E) (g : E → ℝ) (n : ℕ) :
    Measurable (finiteMarkovBoundaryTerm S g n) :=
  (((measurable_of_countable g).comp (sourceMarkovProcess_coordinate_measurable S n)).sub
    ((measurable_of_countable g).comp (sourceMarkovProcess_coordinate_measurable S 0))).div_const _

theorem finiteMarkovBoundaryTerm_tendsto (S : SourceMarkovProcess Ω E) (g : E → ℝ) :
    TendstoInMeasure S.measure (finiteMarkovBoundaryTerm S g) atTop (0 : Ω → ℝ) := by
  letI := S.probability
  obtain ⟨C,hC,hg⟩ := finiteMarkov_test_bound g
  have hs : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => 2*C/Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hs
  apply tendstoInMeasure_of_tendsto_ae (fun n => (finiteMarkovBoundaryTerm_measurable S g n).aestronglyMeasurable)
  filter_upwards [] with ω
  have hb (n : ℕ) : |finiteMarkovBoundaryTerm S g n ω|≤2*C/Real.sqrt (n : ℝ) := by
    rw [finiteMarkovBoundaryTerm,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact (abs_sub _ _).trans (by linarith [hg (S.trajectory ω n),hg (S.trajectory ω 0)])
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.norm_eq_abs] using squeeze_zero (fun n => abs_nonneg _) hb ht

theorem finiteMarkovNormalizedSum_measurable (S : SourceMarkovProcess Ω E) (μ : Measure E) (f : E → ℝ) (n : ℕ) :
    Measurable (finiteMarkovNormalizedSum S μ f n) := by
  apply Measurable.const_mul
  apply Measurable.sub_const
  apply Measurable.div_const
  exact Finset.measurable_fun_sum _ (fun k _ => (measurable_of_countable f).comp (sourceMarkovProcess_coordinate_measurable S k))

theorem finiteMarkov_poisson_normalized_identity (S : SourceMarkovProcess Ω E)
    (K : E → E → ℝ) (μ : Measure E) (f g : E → ℝ)
    (hg : finiteMarkovGenerator K g=(fun x => f x-finiteMarkovMean μ f)) (n : ℕ) (ω : Ω) :
    finiteMarkovNormalizedSum S μ f n ω=
      -finiteMarkovCompensated S K g n ω/Real.sqrt (n : ℝ)+finiteMarkovBoundaryTerm S g n ω := by
  have hsum : (∑ k ∈ Finset.range n,markovGenerator g (finiteMarkovOperator K g) (S.trajectory ω k))=
      (∑ k ∈ Finset.range n,f (S.trajectory ω k))-(n : ℝ)*finiteMarkovMean μ f := by
    have hh (x : E) : markovGenerator g (finiteMarkovOperator K g) x=f x-finiteMarkovMean μ f := congrFun hg x
    simp_rw [hh,Finset.sum_sub_distrib]
    simp
  by_cases hn : n=0
  · subst n
    simp [finiteMarkovNormalizedSum,finiteMarkovBoundaryTerm,finiteMarkovCompensated,markovGeneratorCompensated]
  · have hnr : (n : ℝ)≠0 := Nat.cast_ne_zero.mpr hn
    have hsr : Real.sqrt (n : ℝ)≠0 := (Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero hn)).ne'
    have hs : (Real.sqrt (n : ℝ))^2=(n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    unfold finiteMarkovNormalizedSum finiteMarkovBoundaryTerm finiteMarkovCompensated markovGeneratorCompensated
    rw [hsum]
    field_simp
    ring_nf
    rw [hs]
    ring

end ProSto.Markov
