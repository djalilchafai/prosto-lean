import ProSto.Gaussian.GvecSourceScalarMomentBounds

/-! Source `gvec`: bounded actual means/variances and Gaussian scalar laws give
uniform finite higher moments of the vector, without any joint-Gaussian assumption. -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace ProSto.Gaussian
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The finite-coordinate bound also includes dimension zero. -/
theorem gvec_norm_le_sum_coordinates {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖≤∑ i : Fin d,|x i| := by
  have he : (∑ i : Fin d,x i • (EuclideanSpace.basisFun (Fin d) ℝ) i)=x := by
    simpa [EuclideanSpace.inner_single_left] using (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr' x
  calc
    ‖x‖=‖∑ i : Fin d,x i • (EuclideanSpace.basisFun (Fin d) ℝ) i‖ := congrArg norm he.symm
    _≤∑ i : Fin d,‖x i • (EuclideanSpace.basisFun (Fin d) ℝ) i‖ := norm_sum_le _ _
    _=∑ i : Fin d,|x i| := by simp [norm_smul,Real.norm_eq_abs]

/-- Uniform bounds for every finite Lq norm, derived from L² convergence and Gaussian laws. -/
theorem gvec_uniform_Lp_bound {d : ℕ}
    (F : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (f : Ω → EuclideanSpace ℝ (Fin d))
    (hF : ∀ n,Measurable (F n)) (hG : ∀ n,HasGaussianLaw (F n) P)
    (hf2 : MemLp f 2 P)
    (hconv : Tendsto (fun n => eLpNorm (F n-f) 2 P) atTop (𝓝 0))
    (p : ℝ≥0∞) (hp : 1≤p) (hpt : p≠⊤) :
    ∃ B : ℝ≥0∞,B<⊤ ∧ ∀ n,eLpNorm (F n) p P≤B := by
  let L (i : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
  let Y (i : Fin d) (n : ℕ) (ω : Ω) := L i (F n ω)
  let y (i : Fin d) (ω : Ω) := L i (f ω)
  have hF2 := fun n => (hG n).memLp_two
  have hcoord (i : Fin d) : ∃ B : ℝ≥0∞,B<⊤ ∧ ∀ n,eLpNorm (Y i n) p P≤B := by
    have hY : ∀ n,MemLp (Y i n) 2 P := fun n => (hF2 n).continuousLinearMap_comp (L i)
    have hy : MemLp (y i) 2 P := hf2.continuousLinearMap_comp (L i)
    have hc := gvec_linear_L2_tendsto F f hF2 hf2 hconv (L i)
    have hm := (gvec_integral_tendsto (Y i) (y i) hY hc).abs
    have hv := gvec_covariance_tendsto (Y i) (Y i) (y i) (y i) hY hY hy hy hc hc
    have hself (n : ℕ) : covariance (Y i n) (Y i n) P=Var[Y i n; P] :=
      covariance_self (hY n).aestronglyMeasurable.aemeasurable
    simp only [hself,covariance_self hy.aestronglyMeasurable.aemeasurable] at hv
    obtain ⟨M,hM⟩ := hm.bddAbove_range
    obtain ⟨V,hV⟩ := hv.bddAbove_range
    exact gvec_scalar_uniform_Lp_bound (Y i) (fun n => (hG n).map_fun (L i))
      ⟨M,fun n => hM (Set.mem_range_self n)⟩ ⟨V,fun n => hV (Set.mem_range_self n)⟩ p hp hpt
  choose B hBt hB using hcoord
  refine ⟨∑ i,B i,ENNReal.sum_lt_top.mpr (fun i _ => hBt i),?_⟩
  intro n
  have hpoint : ∀ ω,‖F n ω‖≤‖∑ i : Fin d,|Y i n ω|‖ := by
    intro ω
    rw [Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg (Y i n ω))]
    exact gvec_norm_le_sum_coordinates (F n ω)
  calc
    eLpNorm (F n) p P≤eLpNorm (fun ω => ∑ i : Fin d,|Y i n ω|) p P :=
      eLpNorm_mono_ae (hF n).aestronglyMeasurable (ae_of_all _ hpoint)
    _≤∑ i : Fin d,eLpNorm (fun ω => |Y i n ω|) p P := by
      have he : (fun ω => ∑ i : Fin d,|Y i n ω|)=∑ i : Fin d,(fun ω => |Y i n ω|) := by
        funext ω; simp
      rw [he]
      exact eLpNorm_sum_le hp
    _≤∑ i : Fin d,B i := by
      apply Finset.sum_le_sum
      intro i _
      have hm : AEStronglyMeasurable (Y i n) P := ((hG n).map_fun (L i)).memLp_two.aestronglyMeasurable
      have he := eLpNorm_norm (p:=p) (Y i n) hm
      simpa only [Real.norm_eq_abs] using he.le.trans (hB i n)

end ProSto.Gaussian
