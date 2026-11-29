import ProSto.Gaussian.GvecSourceGaussianLimit
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.Topology.Order.LiminfLimsup

/-! Source `gvec`: Gaussian higher moments are uniformly bounded when the
actual scalar means and variances are bounded. The proof uses the explicit
normal affine representation and primitive standard-Gaussian moments. -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace ProSto.Gaussian

/-- The actual scalar Gaussian law is an affine image of one fixed standard law,
including variance zero. -/
theorem gvec_gaussianReal_affine (m : ℝ) (v : ℝ≥0) :
    (gaussianReal 0 1).map (fun z : ℝ => m+Real.sqrt (v : ℝ)*z)=gaussianReal m v := by
  have hv : (⟨(Real.sqrt (v : ℝ))^2,sq_nonneg _⟩ : ℝ≥0)=v := by
    ext
    exact Real.sq_sqrt v.property
  have he : (fun z : ℝ => m+Real.sqrt (v : ℝ)*z)=
      (fun z : ℝ => m+z) ∘ (fun z : ℝ => Real.sqrt (v : ℝ)*z) := rfl
  rw [he,← Measure.map_map (by fun_prop) (by fun_prop),gaussianReal_map_const_mul]
  simp only [mul_zero,mul_one,gaussianReal_map_const_add,zero_add]
  congr 1

/-- A quantitative higher-moment bound obtained from the actual affine normal law. -/
theorem gvec_gaussianReal_eLpNorm_le (m : ℝ) (v : ℝ≥0) (p : ℝ≥0∞) (hp : 1≤p) :
    eLpNorm (id : ℝ → ℝ) p (gaussianReal m v) ≤
      ENNReal.ofReal |m|+ENNReal.ofReal (Real.sqrt (v : ℝ))*eLpNorm (id : ℝ → ℝ) p (gaussianReal 0 1) := by
  have hmap := eLpNorm_map_measure (μ:=gaussianReal 0 1)
    (p:=p) (f:=fun z : ℝ => m+Real.sqrt (v : ℝ)*z) (g:=id)
    aestronglyMeasurable_id (by fun_prop)
  rw [gvec_gaussianReal_affine] at hmap
  rw [hmap]
  change eLpNorm ((fun _ : ℝ => m)+Real.sqrt (v : ℝ) • (id : ℝ → ℝ)) p (gaussianReal 0 1) ≤ _
  refine (eLpNorm_add_le hp).trans_eq ?_
  rw [eLpNorm_const m (ne_of_gt (zero_lt_one.trans_le hp)) (by exact NeZero.ne _),
    eLpNorm_const_smul]
  simp only [measure_univ,ENNReal.one_rpow,mul_one]
  congr 1
  · rw [← ofReal_norm,Real.norm_eq_abs]
  · congr 1
    rw [← ofReal_norm,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]

/-- The source bounded-parameter step for any finite real Gaussian family. -/
theorem gvec_scalar_uniform_Lp_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (F : ℕ → Ω → ℝ) (hG : ∀ n,HasGaussianLaw (F n) P)
    (hm : ∃ M : ℝ,∀ n, |∫ ω,F n ω ∂P|≤M)
    (hv : ∃ V : ℝ,∀ n, Var[F n; P]≤V)
    (p : ℝ≥0∞) (hp : 1≤p) (hpt : p≠⊤) :
    ∃ B : ℝ≥0∞, B<⊤ ∧ ∀ n,eLpNorm (F n) p P≤B := by
  obtain ⟨M,hM⟩ := hm
  obtain ⟨V,hV⟩ := hv
  let N := eLpNorm (id : ℝ → ℝ) p (gaussianReal 0 1)
  have hN : N<⊤ := (memLp_id_gaussianReal' p hpt).eLpNorm_lt_top
  refine ⟨ENNReal.ofReal M+ENNReal.ofReal (Real.sqrt (max V 0))*N,
    ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,ENNReal.mul_lt_top ENNReal.ofReal_lt_top hN⟩,?_⟩
  intro n
  have hvar : ((Var[F n; P]).toNNReal : ℝ)=Var[F n; P] := Real.coe_toNNReal _ (variance_nonneg _ _)
  have hnorm : eLpNorm (F n) p P=eLpNorm (id : ℝ → ℝ) p
      (gaussianReal (∫ ω,F n ω ∂P) (Var[F n; P]).toNNReal) := by
    rw [← (hG n).map_eq_gaussianReal]
    exact (eLpNorm_map_measure aestronglyMeasurable_id (hG n).aemeasurable).symm
  rw [hnorm]
  apply (gvec_gaussianReal_eLpNorm_le _ _ p hp).trans
  apply add_le_add (ENNReal.ofReal_le_ofReal (hM n))
  apply mul_le_mul_of_nonneg_right _ bot_le
  apply ENNReal.ofReal_le_ofReal
  apply Real.sqrt_le_sqrt
  rw [hvar]
  exact (hV n).trans (le_max_left V 0)

end ProSto.Gaussian
