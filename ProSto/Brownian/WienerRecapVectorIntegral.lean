import ProSto.Brownian.WienerRecapVectorInput

/-! Completed finite-dimensional deterministic Wiener integration against the
same scalar Brownian motion. The covariance is a Gram matrix; its trace is
the scalar energy. This is a labelled reading of the archived vector notation. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace BigOperators
noncomputable section
namespace ProSto.Brownian
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P)
    {d : ℕ} {g : ℝ → EuclideanSpace ℝ (Fin d)}

def wienerRecapVectorIntegral (hg : MemLp g 2 sourceWienerTimeMeasure) :
    Ω → EuclideanSpace ℝ (Fin d) :=
  fun ω => WithLp.toLp 2 (fun i => sourceWienerVariable P B hB (wienerRecapCoordinate hg i) ω)

lemma wienerRecapVectorIntegral_gaussian (hg : MemLp g 2 sourceWienerTimeMeasure) :
    HasGaussianLaw (wienerRecapVectorIntegral P B hB hg) P :=
  (sourceWienerVariable_finite_gaussian P B hB (wienerRecapCoordinate hg)).map_equiv
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm

lemma wienerRecapVectorIntegral_memLp (hg : MemLp g 2 sourceWienerTimeMeasure) :
    MemLp (wienerRecapVectorIntegral P B hB hg) 2 P :=
  MemLp.of_eval_piLp (fun i => Lp.memLp (sourceWienerIntegral P B hB (wienerRecapCoordinate hg i)))

lemma wienerRecapVectorIntegral_centered (hg : MemLp g 2 sourceWienerTimeMeasure) (i : Fin d) :
    (∫ ω, wienerRecapVectorIntegral P B hB hg ω i ∂P) = 0 :=
  sourceWienerVariable_integral P B hB _

lemma wienerRecapVectorIntegral_covariance (hg : MemLp g 2 sourceWienerTimeMeasure) (i j : Fin d) :
    covariance (fun ω => wienerRecapVectorIntegral P B hB hg ω i)
      (fun ω => wienerRecapVectorIntegral P B hB hg ω j) P =
        ∫ t, g t i * g t j ∂sourceWienerTimeMeasure := by
  change covariance (sourceWienerVariable P B hB (wienerRecapCoordinate hg i))
    (sourceWienerVariable P B hB (wienerRecapCoordinate hg j)) P = _
  rw [sourceWienerVariable_covariance, wienerRecapCoordinate_inner]

lemma wienerRecapVectorIntegral_energy (hg : MemLp g 2 sourceWienerTimeMeasure) :
    (∫ ω, ‖wienerRecapVectorIntegral P B hB hg ω‖ ^ 2 ∂P) =
      ∫ t, ‖g t‖ ^ 2 ∂sourceWienerTimeMeasure := by
  rw [wienerRecapVector_energy_trace hg]
  simp_rw [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, pow_two]
  rw [integral_finsetSum (f := fun i ω => wienerRecapVectorIntegral P B hB hg ω i *
    wienerRecapVectorIntegral P B hB hg ω i) Finset.univ (fun i _ =>
    ((wienerRecapVectorIntegral_memLp P B hB hg).eval_piLp i).integrable_mul
      ((wienerRecapVectorIntegral_memLp P B hB hg).eval_piLp i))]
  apply Finset.sum_congr rfl
  intro i hi
  change (∫ ω, sourceWienerVariable P B hB (wienerRecapCoordinate hg i) ω *
    sourceWienerVariable P B hB (wienerRecapCoordinate hg i) ω ∂P) = _
  rw [sourceWienerIntegral_product_integral, wienerRecapCoordinate_inner]

lemma wienerRecapVectorIntegral_trace (hg : MemLp g 2 sourceWienerTimeMeasure) :
    (∑ i : Fin d, covariance (fun ω => wienerRecapVectorIntegral P B hB hg ω i)
      (fun ω => wienerRecapVectorIntegral P B hB hg ω i) P) =
        ∫ t, ‖g t‖ ^ 2 ∂sourceWienerTimeMeasure := by
  simp_rw [wienerRecapVectorIntegral_covariance]
  exact (wienerRecapVector_energy_trace hg).symm

end ProSto.Brownian
