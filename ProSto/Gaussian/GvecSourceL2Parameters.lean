import ProSto.Gaussian.GaussianVectorDefinition
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Source `ch-brownien.tex:gvec` (1422–1452): L² convergence gives
convergence of the actual means and coordinate covariance matrices.
No Gaussian closure or higher-moment assumption is used in this stage. -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace ProSto.Gaussian

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The actual vector mean in the source lemma. -/
def sourceGvecMean {d : ℕ} (P : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin d)) := ∫ ω,X ω ∂P

/-- The actual coordinate covariance matrix, without a Gaussianity assumption. -/
def sourceGvecCov {d : ℕ} (P : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ := fun i j => covariance (fun ω => X ω i) (fun ω => X ω j) P

/-- L² convergence expressed in the genuine L² function space. -/
theorem gvec_toLp_tendsto [NormedAddCommGroup E]
    (F : ℕ → Ω → E) (f : Ω → E) (hF : ∀ n,MemLp (F n) 2 P) (hf : MemLp f 2 P)
    (hconv : Tendsto (fun n => eLpNorm (F n-f) 2 P) atTop (𝓝 0)) :
    Tendsto (fun n => (hF n).toLp (F n)) atTop (𝓝 (hf.toLp f)) := by
  apply tendsto_iff_edist_tendsto_0.mpr
  simpa only [Lp.edist_toLp_toLp] using hconv

/-- The probability-space L²→L¹ bound gives mean convergence. -/
theorem gvec_integral_tendsto [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : ℕ → Ω → E) (f : Ω → E) (hF : ∀ n,MemLp (F n) 2 P)
    (hconv : Tendsto (fun n => eLpNorm (F n-f) 2 P) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω,F n ω ∂P) atTop (𝓝 (∫ ω,f ω ∂P)) := by
  apply tendsto_integral_of_L1' f (Eventually.of_forall (fun n => (hF n).integrable (by norm_num)))
  have hb (n : ℕ) : eLpNorm (F n-f) 1 P ≤ eLpNorm (F n-f) 2 P :=
    eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv (fun _ => bot_le) hb


/-- Linear coordinates preserve the actual L² convergence. -/
theorem gvec_linear_L2_tendsto [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℕ → Ω → E) (f : Ω → E) (hF : ∀ n,MemLp (F n) 2 P) (hf : MemLp f 2 P)
    (hconv : Tendsto (fun n => eLpNorm (F n-f) 2 P) atTop (𝓝 0)) (L : E →L[ℝ] ℝ) :
    Tendsto (fun n => eLpNorm ((fun ω => L (F n ω))-(fun ω => L (f ω))) 2 P) atTop (𝓝 0) := by
  have h := (L.compLpL (2 : ℝ≥0∞) P).continuous.tendsto (hf.toLp f) |>.comp
    (gvec_toLp_tendsto F f hF hf hconv)
  have he (g : Ω → E) (hg : MemLp g 2 P) :
      L.compLpL 2 P (hg.toLp g) = (hg.continuousLinearMap_comp L).toLp (fun ω => L (g ω)) := by
    apply Lp.ext
    filter_upwards [L.coeFn_compLpL (hg.toLp g),hg.coeFn_toLp,
      (hg.continuousLinearMap_comp L).coeFn_toLp] with ω h1 h2 h3
    simpa only [h2,h3] using h1
  dsimp only [Function.comp_def] at h
  simp only [he] at h
  simpa only [Lp.edist_toLp_toLp] using tendsto_iff_edist_tendsto_0.mp h

/-- The L² inner product is the actual cross moment. -/
theorem gvec_integral_mul_eq_inner (f g : Ω → ℝ) (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    (∫ ω,f ω*g ω ∂P)=inner ℝ (hf.toLp f) (hg.toLp g) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with ω h1 h2
  simp [h1,h2,mul_comm]

/-- Cauchy–Schwarz continuity of L² inner products gives covariance continuity. -/
theorem gvec_covariance_tendsto (F G : ℕ → Ω → ℝ) (f g : Ω → ℝ)
    (hF : ∀ n,MemLp (F n) 2 P) (hG : ∀ n,MemLp (G n) 2 P)
    (hf : MemLp f 2 P) (hg : MemLp g 2 P)
    (hFc : Tendsto (fun n => eLpNorm (F n-f) 2 P) atTop (𝓝 0))
    (hGc : Tendsto (fun n => eLpNorm (G n-g) 2 P) atTop (𝓝 0)) :
    Tendsto (fun n => covariance (F n) (G n) P) atTop (𝓝 (covariance f g P)) := by
  have hcross : Tendsto (fun n => inner ℝ ((hF n).toLp (F n)) ((hG n).toLp (G n))) atTop
      (𝓝 (inner ℝ (hf.toLp f) (hg.toLp g))) :=
    (gvec_toLp_tendsto F f hF hf hFc).inner (gvec_toLp_tendsto G g hG hg hGc)
  have hm := (gvec_integral_tendsto F f hF hFc).mul (gvec_integral_tendsto G g hG hGc)
  have he (n : ℕ) : covariance (F n) (G n) P =
      inner ℝ ((hF n).toLp (F n)) ((hG n).toLp (G n))-(∫ ω,F n ω ∂P)*(∫ ω,G n ω ∂P) := by
    rw [covariance_eq_sub (hF n) (hG n)]
    simp only [Pi.mul_apply]
    rw [gvec_integral_mul_eq_inner (F n) (G n) (hF n) (hG n)]
  have hel : covariance f g P = inner ℝ (hf.toLp f) (hg.toLp g)-(∫ ω,f ω ∂P)*(∫ ω,g ω ∂P) := by
    rw [covariance_eq_sub hf hg]
    simp only [Pi.mul_apply]
    rw [gvec_integral_mul_eq_inner f g hf hg]
  simpa only [he,hel] using hcross.sub hm

/-- Actual source parameters converge in their finite-dimensional topologies. -/
theorem gvec_L2_parameters {d : ℕ}
    (F : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (f : Ω → EuclideanSpace ℝ (Fin d))
    (hF : ∀ n,MemLp (F n) 2 P) (hf : MemLp f 2 P)
    (hconv : Tendsto (fun n => eLpNorm (F n-f) 2 P) atTop (𝓝 0)) :
    Tendsto (fun n => sourceGvecMean P (F n)) atTop (𝓝 (sourceGvecMean P f)) ∧
    Tendsto (fun n => sourceGvecCov P (F n)) atTop (𝓝 (sourceGvecCov P f)) := by
  refine ⟨gvec_integral_tendsto F f hF hconv,?_⟩
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  let L (i : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    (EuclideanSpace.proj i)
  exact gvec_covariance_tendsto (fun n ω => L i (F n ω)) (fun n ω => L j (F n ω))
    (fun ω => L i (f ω)) (fun ω => L j (f ω))
    (fun n => (hF n).continuousLinearMap_comp (L i)) (fun n => (hF n).continuousLinearMap_comp (L j))
    (hf.continuousLinearMap_comp (L i)) (hf.continuousLinearMap_comp (L j))
    (gvec_linear_L2_tendsto F f hF hf hconv (L i)) (gvec_linear_L2_tendsto F f hF hf hconv (L j))

end ProSto.Gaussian
