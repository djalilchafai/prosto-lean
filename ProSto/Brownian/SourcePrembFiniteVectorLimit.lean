import ProSto.Brownian.SourcePrembHilbertConstruction
import ProSto.Brownian.DonskerFiniteL2Remainders

/-! Gaussian finite-dimensional limits of the actual parallel partial sums,
French lines 1408–1412 and 1418–1419. -/

open MeasureTheory ProbabilityTheory Filter WithLp
open scoped Topology ENNReal NNReal InnerProductSpace

namespace ProSto.Brownian

theorem premb_source_finite_vector_limit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (X n))
    (hX : ∀ n, HasLaw (X n) (gaussianReal 0 1) P)
    (e : HilbertBasis ℕ ℝ SourcePreBrownianHilbert) (hind : iIndepFun X P)
    {d : ℕ} (t : Fin d → unitInterval) :
    let f := fun i => preBrownianUnitIndicator (t i)
    let F := fun (N : ℕ) ω => WithLp.toLp 2 (fun i => ∑ n ∈ Finset.range N, inner ℝ (f i) (e n)*X n ω)
    let B := fun ω => WithLp.toLp 2 (fun i => sourcePreBrownian P X hX e hind (t i) ω)
    (∀ N, HasGaussianLaw (F N) P) ∧
    Tendsto (fun N => eLpNorm (F N-B) 2 P) atTop (𝓝 0) ∧
    HasGaussianLaw B P ∧ (∀ i, (∫ ω, B ω i ∂P) = 0) ∧
    ∀ i j, covariance (fun ω => B ω i) (fun ω => B ω j) P = min (t i : ℝ) (t j) := by
  let f := fun i => preBrownianUnitIndicator (t i)
  let Y := fun i => sourcePreBrownian P X hX e hind (t i)
  let S := fun (N : ℕ) (i : Fin d) ω => ∑ n ∈ Finset.range N, inner ℝ (f i) (e n)*X n ω
  let F := fun (N : ℕ) ω => WithLp.toLp 2 (fun i => S N i ω)
  let B := fun ω => WithLp.toLp 2 (fun i => Y i ω)
  have hS (N i) : Measurable (S N i) := Finset.measurable_sum _ fun n _ => measurable_const.mul (hm n)
  have hY (i) : Measurable (Y i) := (Lp.stronglyMeasurable _).measurable
  have hF (N) : Measurable (F N) := (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval (hS N))
  have hB : Measurable B := (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval hY)
  have hg (N) : HasGaussianLaw (F N) P := by
    let L := fun n => (ContinuousLinearMap.id ℝ ℝ).smulRight
      (WithLp.toLp 2 (fun i => inner ℝ (f i) (e n)) : EuclideanSpace ℝ (Fin d))
    let J := Finset.range N
    have hi := (hind.restrict J).comp (fun n (z : ℝ) => L n z) (fun _ => (L _).continuous.measurable)
    have hs := hi.hasGaussianLaw_fun_sum (fun k : J => (hX k).hasGaussianLaw.map (L k))
    apply hs.congr
    apply Eventually.of_forall
    intro ω
    ext i
    change ((∑ k : J, L k (X k ω)) i) = ∑ n ∈ Finset.range N, inner ℝ (f i) (e n)*X n ω
    simp only [WithLp.ofLp_sum,Finset.sum_apply,L,ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply,PiLp.smul_apply,smul_eq_mul]
    rw [Finset.sum_coe_sort J (fun n : ℕ => X n ω * inner ℝ (f i) (e n))]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hc : Tendsto (fun N => eLpNorm (F N - B) 2 P) atTop (𝓝 0) :=
    donsker_finite_L2_remainders P (fun N i ω => S N i ω - Y i ω) (fun N i => (hS N i).sub (hY i))
      (fun i => (premb_source_linear_series P X hX e hind (f i)).2.1)
  have hL : MemLp B 2 P := memLp_piLp_iff.mpr (fun i => Lp.memLp _)
  have h := premb_source_indicator_process P X hX e hind
  exact ⟨hg,hc,ProSto.Gaussian.gvec_hasGaussianLaw_limit F B hF hB hg hL hc,
    fun i => h.2.1 (t i),fun i j => (h.2.2 (t i) (t j)).1⟩

end ProSto.Brownian
