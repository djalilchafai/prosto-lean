import ProSto.Brownian.SourcePrembCauchyMoments

/-! Termwise linearity, the full covariance series and the commented
polarization computation in the French proof, lines 1385–1407. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace

namespace ProSto.Brownian

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ n, HasLaw (X n) (gaussianReal 0 1) P)
    (e : HilbertBasis ℕ ℝ SourcePreBrownianHilbert) (hind : iIndepFun X P)

/-- Each term is linear in the Hilbert input, and its L² sums, on taking
the linear combination, coincide with the series for the combined input. -/
theorem premb_source_termwise_linearity (f g : SourcePreBrownianHilbert) (a b : ℝ) :
    let Z := preBrownianNormalLp P X hX
    let T := preBrownianHilbertIsometry P X hX e hind
    (∀ n, inner ℝ (a • f + b • g) (e n) • Z n =
      a • (inner ℝ f (e n) • Z n) + b • (inner ℝ g (e n) • Z n)) ∧
    HasSum (fun n => inner ℝ (a • f + b • g) (e n) • Z n) (a • T f + b • T g) ∧
    T (a • f + b • g) = a • T f + b • T g ∧ ‖T f‖ = ‖f‖ := by
  have h := preBrownianHilbertSeries_hasSum P X hX e hind (a • f+b • g)
  refine ⟨fun n => ?_,by simpa only [map_add,map_smul] using h,by simp,by simp⟩
  simp [inner_add_left,real_inner_smul_left,add_smul,smul_smul]

/-- The two-index series really sums on ℕ × ℕ. Its off-diagonal terms
vanish, so it reduces to the Parseval sum and the inner product of the
two reconstructed basis expansions. -/
theorem premb_source_double_covariance_series (f g : SourcePreBrownianHilbert) :
    let T := preBrownianHilbertIsometry P X hX e hind
    let a := fun n => inner ℝ f (e n)
    let b := fun n => inner ℝ g (e n)
    let D := fun ij : ℕ × ℕ => (∫ ω, X ij.1 ω*X ij.2 ω ∂P)*a ij.1*b ij.2
    (∀ i j, (∫ ω, X i ω * X j ω ∂P) = if i=j then 1 else 0) ∧
    HasSum D (inner ℝ f g) ∧ HasSum (fun n => a n*b n) (inner ℝ f g) ∧
    HasSum (fun n => a n • e n) f ∧ HasSum (fun n => b n • e n) g ∧
    (∫ ω, T f ω * T g ω ∂P) = ∑' ij, D ij ∧
    (∑' ij, D ij) = ∑' n, a n*b n ∧ (∑' n, a n*b n) =
      inner ℝ (∑' n, a n • e n) (∑' n, b n • e n) ∧
    inner ℝ (∑' n, a n • e n) (∑' n, b n • e n) = inner ℝ f g := by
  classical
  let a := fun n => inner ℝ f (e n)
  let b := fun n => inner ℝ g (e n)
  let D := fun ij : ℕ × ℕ => (∫ ω, X ij.1 ω*X ij.2 ω ∂P)*a ij.1*b ij.2
  have hpair (i j : ℕ) : (∫ ω, X i ω * X j ω ∂P) = if i=j then 1 else 0 := by
    have he := orthonormal_iff_ite.mp (preBrownianNormalLp_orthonormal P X hX hind) i j
    rw [L2.inner_def] at he
    refine Eq.trans (integral_congr_ae ?_) he
    filter_upwards [preBrownianNormalLp_ae P X hX i,preBrownianNormalLp_ae P X hX j] with ω hi hj
    simp [hi,hj,mul_comm]
  have hdiag : HasSum (fun n => a n*b n) (inner ℝ f g) := by
    simpa only [a,b,real_inner_comm (e _) g] using e.hasSum_inner_mul_inner f g
  let d := fun n : ℕ => (n,n)
  have hd : Function.Injective d := fun _ _ h => congrArg Prod.fst h
  have hdouble : HasSum D (inner ℝ f g) := by
    apply (hd.hasSum_iff (f := D) ?_).mp
    · simpa only [D,d,Function.comp_def,hpair,ite_true,one_mul] using hdiag
    · rintro ⟨i,j⟩ h
      have hij : i ≠ j := fun hh => h (by subst j; exact ⟨i,rfl⟩)
      simp [D,hpair,hij]
  have hrepr (v : SourcePreBrownianHilbert) : HasSum (fun n => inner ℝ v (e n) • e n) v := by
    simpa only [e.repr_apply_apply,real_inner_comm (e _) v] using e.hasSum_repr v
  have hFG := (premb_source_isometry_expansion P X hX e hind f g 0 0).2.2.2
  refine ⟨hpair,hdouble,hdiag,hrepr f,hrepr g,hFG.trans hdouble.tsum_eq.symm,
    hdouble.tsum_eq.trans hdiag.tsum_eq.symm,?_,?_⟩
  · rw [(hrepr f).tsum_eq,(hrepr g).tsum_eq]
    exact hdiag.tsum_eq
  · rw [(hrepr f).tsum_eq,(hrepr g).tsum_eq]

/-- All steps of the archived polarization computation, on the original
Gaussian variables and for their actual Hilbert inputs. -/
theorem premb_source_polarization (f g : SourcePreBrownianHilbert) :
    let Y := preBrownianHilbertVariable P X hX e hind
    let A := (∫ ω, (Y f ω + Y g ω)^2 ∂P) - ∫ ω, (Y f ω - Y g ω)^2 ∂P
    let D := (∫ ω, (Y (f+g) ω)^2 ∂P) - ∫ ω, (Y (f-g) ω)^2 ∂P
    4*(∫ ω, Y f ω*Y g ω ∂P) = A ∧ A=D ∧ D=‖f+g‖^2-‖f-g‖^2 ∧
      ‖f+g‖^2-‖f-g‖^2 = 4*inner ℝ f g := by
  let Y := preBrownianHilbertVariable P X hX e hind
  have hsum (sg : ℝ) := (premb_source_isometry_expansion P X hX e hind f g 1 sg).2.2.1
  have hplus : Y (f+g) =ᵐ[P] (fun ω => Y f ω+Y g ω) := by simpa [Y,preBrownianHilbertVariable] using hsum 1
  have hminus : Y (f-g) =ᵐ[P] (fun ω => Y f ω-Y g ω) := by simpa [Y,preBrownianHilbertVariable,sub_eq_add_neg] using hsum (-1)
  have hev (v : SourcePreBrownianHilbert) : (∫ ω, Y v ω^2 ∂P) = ‖v‖^2 := by
    simpa [Y,preBrownianHilbertVariable,sq,real_inner_self_eq_norm_sq] using
      (premb_source_isometry_expansion P X hX e hind v v 0 0).2.2.2
  have hp := integral_congr_ae (hplus.fun_comp (fun x => x^2))
  have hm := integral_congr_ae (hminus.fun_comp (fun x => x^2))
  simp only [Function.comp_apply] at hp hm
  have hid : ‖f+g‖^2-‖f-g‖^2 = 4*inner ℝ f g := by
    rw [norm_add_sq_real,norm_sub_sq_real]
    ring
  have hfg := (premb_source_isometry_expansion P X hX e hind f g 0 0).2.2.2
  change 4*(∫ ω, Y f ω*Y g ω ∂P) = _ ∧ _
  refine ⟨?_,congrArg₂ (· - ·) hp.symm hm.symm,?_,hid⟩
  · rw [← hp,← hm,hev,hev,hid]
    exact congrArg (4*·) hfg
  · rw [hev,hev]

end ProSto.Brownian
