import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.Real

/-! Source `premb` (1316–1419), first stage: the actual independent standard
normal variables form an orthonormal family in L². The Hilbert coefficient
series defines a linear isometry, not an assumed isonormal-process contract.
This stage is not the full premb theorem or a Brownian existence theorem. -/
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology InnerProductSpace
noncomputable section
namespace ProSto.Brownian

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ n, HasLaw (X n) (gaussianReal 0 1) P)

def preBrownianNormalLp (n : ℕ) : Lp ℝ 2 P := (hX n).hasGaussianLaw.memLp_two.toLp (X n)

omit [IsProbabilityMeasure P] in
theorem preBrownianNormalLp_ae (n : ℕ) :
    preBrownianNormalLp P X hX n =ᵐ[P] X n := MemLp.coeFn_toLp _

theorem preBrownianNormalLp_orthonormal (hind : iIndepFun X P) :
    Orthonormal ℝ (preBrownianNormalLp P X hX) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  have hXi := (hX i).hasGaussianLaw.memLp_two
  have hXj := (hX j).hasGaussianLaw.memLp_two
  have hi : P[X i] = 0 := by rw [(hX i).integral_eq, integral_id_gaussianReal]
  have hj : P[X j] = 0 := by rw [(hX j).integral_eq, integral_id_gaussianReal]
  have he : inner ℝ (preBrownianNormalLp P X hX i) (preBrownianNormalLp P X hX j) =
      covariance (X i) (X j) P := by
    rw [L2.inner_def, covariance_eq_sub hXi hXj, hi, hj, zero_mul, sub_zero]
    apply integral_congr_ae
    filter_upwards [preBrownianNormalLp_ae P X hX i, preBrownianNormalLp_ae P X hX j]
      with ω hiω hjω
    simp [hiω, hjω, mul_comm]
  rw [he]
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl, covariance_self (hX i).aemeasurable, (hX i).variance_eq,
      variance_id_gaussianReal]
    norm_num
  · rw [ite_eq_right hij]
    exact (hind.indepFun hij).covariance_eq_zero hXi hXj

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e : HilbertBasis ℕ ℝ H) (hind : iIndepFun X P)

/-- The source's map f ↦ sum X_n <f,e_n>, constructed as a genuine linear isometry. -/
def preBrownianHilbertIsometry : H →ₗᵢ[ℝ] Lp ℝ 2 P :=
  ((preBrownianNormalLp_orthonormal P X hX hind).orthogonalFamily.linearIsometry).comp
    e.repr.toLinearIsometry

theorem preBrownianHilbertSeries_hasSum (f : H) :
    HasSum (fun n => inner ℝ f (e n) • preBrownianNormalLp P X hX n)
      (preBrownianHilbertIsometry P X hX e hind f) := by
  have hh := (preBrownianNormalLp_orthonormal P X hX hind).orthogonalFamily.hasSum_linearIsometry
    (e.repr f)
  convert hh using 1 <;> simp [preBrownianHilbertIsometry,
    HilbertBasis.repr_apply_apply, real_inner_comm]

theorem preBrownianHilbertSeries_tendsto (f : H) :
    Tendsto (fun N => ∑ n ∈ Finset.range N,
      inner ℝ f (e n) • preBrownianNormalLp P X hX n) atTop
      (𝓝 (preBrownianHilbertIsometry P X hX e hind f)) :=
  (preBrownianHilbertSeries_hasSum P X hX e hind f).tendsto_sum_nat

/-- Covariance-isometry algebra at the L² level. -/
theorem preBrownianHilbertIsometry_inner (f g : H) :
    inner ℝ (preBrownianHilbertIsometry P X hX e hind f)
      (preBrownianHilbertIsometry P X hX e hind g) = inner ℝ f g :=
  (preBrownianHilbertIsometry P X hX e hind).inner_map_map f g

end ProSto.Brownian
