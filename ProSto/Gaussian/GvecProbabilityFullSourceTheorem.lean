import ProSto.Gaussian.GvecProbabilityScalarL2

/-! Full probability-only extension of gvec, ch-brownien.tex:1429.
The limit's L² membership and norm convergence are derived coordinatewise,
then the accepted source gvec theorem gives all parameter and Lp conclusions.
No joint Gaussianity of different sequence members is assumed. -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace ProSto.Gaussian

theorem gvecProbability_vector_norm_le {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ≤ ‖∑ i : Fin d, |x i|‖ := by
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg (x i))]
  exact gvec_norm_le_sum_coordinates x

theorem gvecProbability_vector_L2
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ}
    (F : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (f : Ω → EuclideanSpace ℝ (Fin d))
    (hF : ∀ n, Measurable (F n)) (hf : Measurable f)
    (hG : ∀ n, HasGaussianLaw (F n) P) (hc : TendstoInMeasure P F atTop f) :
    MemLp f 2 P ∧ Tendsto (fun n => eLpNorm (F n-f) 2 P) atTop (𝓝 0) := by
  let Y (i : Fin d) (n : ℕ) (ω : Ω) : ℝ := F n ω i
  let y (i : Fin d) (ω : Ω) : ℝ := f ω i
  have hproj (i : Fin d) : Measurable (fun x : EuclideanSpace ℝ (Fin d) => x i) := by fun_prop
  have hYm (i : Fin d) (n : ℕ) : Measurable (Y i n) := (hproj i).comp (hF n)
  have hym (i : Fin d) : Measurable (y i) := (hproj i).comp hf
  have hYi (i : Fin d) : ∀ n, HasGaussianLaw (Y i n) P :=
    fun n => (hG n).map_fun (EuclideanSpace.proj i)
  have hci (i : Fin d) : TendstoInMeasure P (Y i) atTop (y i) := by
    apply tendstoInMeasure_iff_norm.mpr
    intro ε hε
    have hle (n : ℕ) : P {ω | ε ≤ ‖Y i n ω-y i ω‖} ≤ P {ω | ε ≤ ‖F n ω-f ω‖} := by
      apply measure_mono
      intro ω hω
      change ε ≤ |F n ω i-f ω i| at hω
      have hi := PiLp.norm_apply_le (F n ω-f ω) i
      change |F n ω i-f ω i| ≤ ‖F n ω-f ω‖ at hi
      exact hω.trans hi
    rw [ENNReal.tendsto_atTop_zero]
    intro δ hδ
    obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp (tendstoInMeasure_iff_norm.mp hc ε hε)) δ hδ
    exact ⟨N, fun n hn => (hle n).trans (hN n hn)⟩
  have hcoord (i : Fin d) := gvecProbability_scalar_L2 (Y i) (y i) (hYm i) (hYi i) (hym i) (hci i)
  have hsum : MemLp (fun ω => ∑ i : Fin d, |y i ω|) 2 P := by
    simpa only [Real.norm_eq_abs] using
      memLp_finset_sum Finset.univ (fun i _ => (hcoord i).1.norm)
  have hfm : MemLp f 2 P := hsum.mono hf.aestronglyMeasurable
    (ae_of_all _ fun ω => gvecProbability_vector_norm_le (f ω))
  refine ⟨hfm, ?_⟩
  have hbound (n : ℕ) : eLpNorm (F n-f) 2 P ≤ ∑ i : Fin d, eLpNorm (Y i n-y i) 2 P := by
    calc
      eLpNorm (F n-f) 2 P ≤ eLpNorm (fun ω => ∑ i : Fin d, |Y i n ω-y i ω|) 2 P :=
        eLpNorm_mono_ae ((hF n).sub hf).aestronglyMeasurable
          (ae_of_all _ fun ω => gvecProbability_vector_norm_le (F n ω-f ω))
      _ ≤ ∑ i : Fin d, eLpNorm (fun ω => |Y i n ω-y i ω|) 2 P := by
        have he : (fun ω => ∑ i : Fin d, |Y i n ω-y i ω|) =
            ∑ i : Fin d, (fun ω => |Y i n ω-y i ω|) := by ext; simp
        rw [he]
        exact eLpNorm_sum_le (by norm_num)
      _ = ∑ i : Fin d, eLpNorm (Y i n-y i) 2 P := by
        apply Finset.sum_congr rfl
        intro i _
        simpa only [Real.norm_eq_abs, Pi.sub_apply] using
          eLpNorm_norm (Y i n-y i) ((hYm i n).sub (hym i)).aestronglyMeasurable
  have hlim := tendsto_finsetSum Finset.univ (fun i _ => (hcoord i).2)
  simp only [Finset.sum_const_zero] at hlim
  rw [ENNReal.tendsto_atTop_zero]
  intro δ hδ
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp hlim) δ hδ
  exact ⟨N, fun n hn => (hbound n).trans (hN n hn)⟩

/-- The full source Gaussian convergence lemma under only convergence in probability.
Actual limit moments and all finite Lp convergence are conclusions. -/
theorem gvec_probability_full_source_theorem
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ}
    (F : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (f : Ω → EuclideanSpace ℝ (Fin d))
    (hF : ∀ n, Measurable (F n)) (hf : Measurable f)
    (hG : ∀ n, GaussianScalarTests (P.map (F n))) (hc : TendstoInMeasure P F atTop f) :
    Tendsto (fun n => sourceGvecMean P (F n)) atTop (𝓝 (sourceGvecMean P f)) ∧
    Tendsto (fun n => sourceGvecCov P (F n)) atTop (𝓝 (sourceGvecCov P f)) ∧
    GaussianScalarTests (P.map f) ∧
    GaussianCharacteristicParameters (P.map f) (sourceGvecMean P f) (sourceGvecCov P f) ∧
    P.map f = multivariateGaussian (sourceGvecMean P f) (sourceGvecCov P f) ∧
    ∀ p : ℝ, 1 ≤ p →
      (∀ n, MemLp (F n) (ENNReal.ofReal p) P) ∧ MemLp f (ENNReal.ofReal p) P ∧
      Tendsto (fun n => eLpNorm (F n-f) (ENNReal.ofReal p) P) atTop (𝓝 0) := by
  have hFn (n : ℕ) : HasGaussianLaw (F n) P :=
    ⟨(hF n).aemeasurable, gaussianScalarTests_isGaussian (hG n)⟩
  have hL2 := gvecProbability_vector_L2 P F f hF hf hFn hc
  exact gvec_full_source_theorem P F f hF hf hG hL2.1 hL2.2


/-- Named-parameter form of the same probability-only extension. Supplied Gaussian
parameters are identified with actual source moments before taking limits. -/
theorem gvec_probability_full_source_named_parameters
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ}
    (F : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (f : Ω → EuclideanSpace ℝ (Fin d))
    (hF : ∀ n, Measurable (F n)) (hf : Measurable f)
    (m : ℕ → EuclideanSpace ℝ (Fin d)) (K : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hG : ∀ n, GaussianCharacteristicParameters (P.map (F n)) (m n) (K n))
    (hc : TendstoInMeasure P F atTop f) :
    Tendsto m atTop (𝓝 (sourceGvecMean P f)) ∧
    Tendsto K atTop (𝓝 (sourceGvecCov P f)) ∧
    P.map f = multivariateGaussian (sourceGvecMean P f) (sourceGvecCov P f) ∧
    ∀ p : ℝ, 1 ≤ p → MemLp f (ENNReal.ofReal p) P ∧
      Tendsto (fun n => eLpNorm (F n-f) (ENNReal.ofReal p) P) atTop (𝓝 0) := by
  have htests (n : ℕ) : GaussianScalarTests (P.map (F n)) :=
    gaussianAffineIid_scalarTests (gaussianCharacteristic_affineIid (hG n))
  have hFn (n : ℕ) : HasGaussianLaw (F n) P :=
    ⟨(hF n).aemeasurable, gaussianScalarTests_isGaussian (htests n)⟩
  have hL2 := gvecProbability_vector_L2 P F f hF hf hFn hc
  exact gvec_full_source_named_parameters P F f hF hf m K hG hL2.1 hL2.2

end ProSto.Gaussian
