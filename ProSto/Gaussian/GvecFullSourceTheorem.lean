import ProSto.Gaussian.GvecSourceLpConvergence

/-!
# Full original Gaussian L² convergence lemma

Source: `ch-brownien.tex:gvec`, 1422–1452, inside the prebm proof but with
no Brownian hypothesis. Gaussianity is the original scalar-test definition;
all parameters, moment bounds, UI and the limit law are derived. -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace ProSto.Gaussian

/-- Full gvec: actual means/covariances converge, the actual limit is Gaussian
with these parameters, and every finite real Lp norm of the error tends to zero. -/
theorem gvec_full_source_theorem
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ}
    (F : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (f : Ω → EuclideanSpace ℝ (Fin d))
    (hF : ∀ n,Measurable (F n)) (hf : Measurable f)
    (hG : ∀ n,GaussianScalarTests (P.map (F n))) (hf2 : MemLp f 2 P)
    (hconv : Tendsto (fun n => eLpNorm (F n-f) 2 P) atTop (𝓝 0)) :
    Tendsto (fun n => sourceGvecMean P (F n)) atTop (𝓝 (sourceGvecMean P f)) ∧
    Tendsto (fun n => sourceGvecCov P (F n)) atTop (𝓝 (sourceGvecCov P f)) ∧
    GaussianScalarTests (P.map f) ∧
    GaussianCharacteristicParameters (P.map f) (sourceGvecMean P f) (sourceGvecCov P f) ∧
    P.map f=multivariateGaussian (sourceGvecMean P f) (sourceGvecCov P f) ∧
    ∀ p : ℝ,1≤p →
      (∀ n,MemLp (F n) (ENNReal.ofReal p) P) ∧ MemLp f (ENNReal.ofReal p) P ∧
      Tendsto (fun n => eLpNorm (F n-f) (ENNReal.ofReal p) P) atTop (𝓝 0) := by
  have hFn (n : ℕ) : HasGaussianLaw (F n) P :=
    ⟨(hF n).aemeasurable,gaussianScalarTests_isGaussian (hG n)⟩
  have hc := gvec_L2_parameters F f (fun n => (hFn n).memLp_two) hf2 hconv
  have hflaw := gvec_hasGaussianLaw_limit F f hF hf hFn hf2 hconv
  letI := hflaw.isGaussian_map
  have hpar := gvec_gaussian_actual_law f hf hflaw
  refine ⟨hc.1,hc.2,gaussianScalarTests_of_isGaussian _,hpar.1,hpar.2,?_⟩
  intro p hp
  have hlp := gvec_Lp_convergence F f hF hf hFn hf2 hconv p hp
  exact ⟨fun n => (hFn n).memLp ENNReal.ofReal_ne_top,hlp.1,hlp.2⟩

/-- The source's named m_n,K_n formulation. The supplied Gaussian parameters
are identified with the actual moments, rather than treated as unrelated data. -/
theorem gvec_full_source_named_parameters
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ}
    (F : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (f : Ω → EuclideanSpace ℝ (Fin d))
    (hF : ∀ n,Measurable (F n)) (hf : Measurable f)
    (m : ℕ → EuclideanSpace ℝ (Fin d)) (K : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hG : ∀ n,GaussianCharacteristicParameters (P.map (F n)) (m n) (K n))
    (hf2 : MemLp f 2 P)
    (hconv : Tendsto (fun n => eLpNorm (F n-f) 2 P) atTop (𝓝 0)) :
    Tendsto m atTop (𝓝 (sourceGvecMean P f)) ∧
    Tendsto K atTop (𝓝 (sourceGvecCov P f)) ∧
    P.map f=multivariateGaussian (sourceGvecMean P f) (sourceGvecCov P f) ∧
    ∀ p : ℝ,1≤p → MemLp f (ENNReal.ofReal p) P ∧
      Tendsto (fun n => eLpNorm (F n-f) (ENNReal.ofReal p) P) atTop (𝓝 0) := by
  have htests (n : ℕ) : GaussianScalarTests (P.map (F n)) :=
    gaussianAffineIid_scalarTests (gaussianCharacteristic_affineIid (hG n))
  have hh := gvec_full_source_theorem P F f hF hf htests hf2 hconv
  have hm : (fun n => sourceGvecMean P (F n))=m := by
    funext n
    exact (gaussianRandomVector_actualParameters P (F n) (hF n) (hG n)).1
  have hK : (fun n => sourceGvecCov P (F n))=K := by
    funext n i j
    exact (gaussianRandomVector_actualParameters P (F n) (hF n) (hG n)).2 i j
  rw [hm] at hh
  rw [hK] at hh
  exact ⟨hh.1,hh.2.1,hh.2.2.2.2.1,fun p hp => (hh.2.2.2.2.2 p hp).2⟩

end ProSto.Gaussian
