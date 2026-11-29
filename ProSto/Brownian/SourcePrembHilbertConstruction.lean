import ProSto.Brownian.PreBrownianUnitInterval
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Source lines 1316–1353, including the commented expansion of the
linear isometry and the printed intermediate Lebesgue integral. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace

namespace ProSto.Brownian

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ n, HasLaw (X n) (gaussianReal 0 1) P)
    (e : HilbertBasis ℕ ℝ SourcePreBrownianHilbert) (hind : iIndepFun X P)

include e in
/-- The source Hilbert inner product and the infinite dimension forced by the
given countably infinite orthonormal basis. -/
theorem premb_source_hilbert_space :
    ¬ FiniteDimensional ℝ SourcePreBrownianHilbert ∧
    ∀ f g : SourcePreBrownianHilbert,
      inner ℝ f g = ∫ x in Icc (0 : ℝ) 1, f x * g x := by
  refine ⟨fun h => ?_,fun f g => ?_⟩
  · let := h
    exact Module.Finite.not_linearIndependent_of_infinite (fun n => e n) e.orthonormal.linearIndependent
  · rw [L2.inner_def]
    simp [mul_comm]

/-- The partial sums evaluated with the originally supplied variables converge
in the actual L² metric, and their limit has the stated (possibly degenerate) law. -/
theorem premb_source_linear_series (f : SourcePreBrownianHilbert) :
    let T := preBrownianHilbertIsometry P X hX e hind
    HasSum (fun n => inner ℝ f (e n) • preBrownianNormalLp P X hX n) (T f) ∧
    Tendsto (fun N : ℕ => eLpNorm (fun ω =>
      (∑ n ∈ Finset.range N, inner ℝ f (e n)*X n ω) - T f ω) 2 P) atTop (𝓝 0) ∧
    HasLaw (fun ω => T f ω) (gaussianReal 0 (‖f‖₊^2)) P := by
  refine ⟨preBrownianHilbertSeries_hasSum P X hX e hind f,?_,
    preBrownianHilbertVariable_law P X hX e hind f⟩
  apply (preBrownianHilbertVariable_L2_tendsto P X hX e hind f).congr'
  apply Eventually.of_forall
  intro N
  apply eLpNorm_congr_ae
  have hh := Lp.coeFn_fun_finsetSum (Finset.range N)
    (fun n => inner ℝ f (e n) • preBrownianNormalLp P X hX n)
  have he (n : ℕ) := (Lp.coeFn_smul (inner ℝ f (e n)) (preBrownianNormalLp P X hX n)).trans
    ((preBrownianNormalLp_ae P X hX n).fun_comp (fun x => inner ℝ f (e n) • x))
  filter_upwards [hh,ae_all_iff.mpr he] with ω hω ha
  change (∑ n ∈ Finset.range N, inner ℝ f (e n) • preBrownianNormalLp P X hX n : Lp ℝ 2 P) ω - _ = _
  rw [hω]
  exact congrArg (fun z => z - preBrownianHilbertVariable P X hX e hind f ω)
    (Finset.sum_congr rfl fun n _ => ha n)

/-- Both the L² equality and its almost-sure statement for representatives,
with the exact covariance/inner-product formula from the archived display. -/
theorem premb_source_isometry_expansion (f g : SourcePreBrownianHilbert) (a b : ℝ) :
    let T := preBrownianHilbertIsometry P X hX e hind
    T (a • f + b • g) = a • T f + b • T g ∧ ‖T f‖ = ‖f‖ ∧
    (fun ω => T (a • f + b • g) ω) =ᵐ[P] (fun ω => a * T f ω + b * T g ω) ∧
    (∫ ω, T f ω * T g ω ∂P) = inner ℝ f g := by
  let T := preBrownianHilbertIsometry P X hX e hind
  have hlin : T (a • f + b • g) = a • T f + b • T g := by simp [map_add,map_smul]
  refine ⟨hlin,T.norm_map f,?_,?_⟩
  · change (⇑(T (a • f + b • g))) =ᵐ[P] _
    rw [hlin]
    exact (Lp.coeFn_add _ _).trans ((Lp.coeFn_smul a (T f)).add (Lp.coeFn_smul b (T g)))
  · have he := preBrownianHilbertVariable_covariance P X hX e hind f g
    have hF (v : SourcePreBrownianHilbert) : MemLp (preBrownianHilbertVariable P X hX e hind v) 2 P := Lp.memLp _
    rw [covariance_eq_sub (hF f) (hF g),preBrownianHilbertVariable_integral,
      preBrownianHilbertVariable_integral,zero_mul,sub_zero] at he
    exact he

/-- The indicator-indexed process is jointly Gaussian, and its original second
moment equals the indicator inner product, the interval integral and min(s,t). -/
theorem premb_source_indicator_process :
    let B := sourcePreBrownian P X hX e hind
    IsGaussianProcess B P ∧ (∀ t, P[B t] = 0) ∧
    ∀ s t : unitInterval,
      covariance (B s) (B t) P = min (s : ℝ) t ∧
      (∫ ω, B s ω * B t ω ∂P) = inner ℝ (preBrownianUnitIndicator s) (preBrownianUnitIndicator t) ∧
      inner ℝ (preBrownianUnitIndicator s) (preBrownianUnitIndicator t) =
        (∫ _ in (0 : ℝ)..min (s : ℝ) t, (1 : ℝ)) ∧
      (∫ _ in (0 : ℝ)..min (s : ℝ) t, (1 : ℝ)) = min (s : ℝ) t := by
  have h := premb_full_source_theorem P X hX e hind
  refine ⟨h.2.2.1,h.2.2.2.1,fun s t => ?_⟩
  have hu : (∫ _ in (0 : ℝ)..min (s : ℝ) t, (1 : ℝ)) = min (s : ℝ) t := by simp
  have he := preBrownianUnitIndicator_inner s t
  exact ⟨h.2.2.2.2.1 s t,(h.2.2.2.2.2 s t).trans he.symm,he.trans hu.symm,hu⟩

end ProSto.Brownian
