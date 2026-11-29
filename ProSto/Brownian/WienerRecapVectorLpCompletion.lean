import ProSto.Brownian.WienerRecapVectorCompletion

/-! The actual completed vector integral is an L2 isometry. This formulation
makes norm convergence for arbitrary vector inputs explicit; its probability
space is exactly the original scalar Brownian probability space. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal InnerProductSpace Topology
noncomputable section
namespace ProSto.Brownian
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) {d : ℕ}

def wienerRecapVectorLp (f : Lp (EuclideanSpace ℝ (Fin d)) 2 sourceWienerTimeMeasure) :
    Lp (EuclideanSpace ℝ (Fin d)) 2 P :=
  (wienerRecapVectorIntegral_memLp P B hB (Lp.memLp f)).toLp
    (wienerRecapVectorIntegral P B hB (Lp.memLp f))

lemma wienerRecapLp_norm_sq {A E : Type*} [MeasurableSpace A] {μ : Measure A}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : Lp E 2 μ) :
    ‖f‖^2 = ∫ a, ‖f a‖^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall (fun a => real_inner_self_eq_norm_sq (f a)))

lemma wienerRecapVectorLp_difference_sq
    (f h : Lp (EuclideanSpace ℝ (Fin d)) 2 sourceWienerTimeMeasure) :
    ‖wienerRecapVectorLp P B hB f-wienerRecapVectorLp P B hB h‖^2 = ‖f-h‖^2 := by
  rw [wienerRecapLp_norm_sq, wienerRecapLp_norm_sq]
  have ho (a : Lp (EuclideanSpace ℝ (Fin d)) 2 sourceWienerTimeMeasure) :
      wienerRecapVectorLp P B hB a =ᵐ[P] wienerRecapVectorIntegral P B hB (Lp.memLp a) :=
    MemLp.coeFn_toLp _
  calc
    _ = ∫ ω, ‖wienerRecapVectorIntegral P B hB (Lp.memLp f) ω-
      wienerRecapVectorIntegral P B hB (Lp.memLp h) ω‖^2 ∂P := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (wienerRecapVectorLp P B hB f) (wienerRecapVectorLp P B hB h), ho f, ho h]
        with ω hsub hf hh
      rw [hsub]
      change ‖wienerRecapVectorLp P B hB f ω-wienerRecapVectorLp P B hB h ω‖^2 = _
      rw [hf,hh]
    _ = ∫ t, ‖f t-h t‖^2 ∂sourceWienerTimeMeasure :=
      wienerRecapVectorIntegral_difference_energy P B hB (Lp.memLp f) (Lp.memLp h)
    _ = _ := integral_congr_ae ((Lp.coeFn_sub f h).fun_comp (fun v => ‖v‖^2)).symm

lemma wienerRecapVectorLp_isometry : Isometry (wienerRecapVectorLp P B hB (d := d)) := by
  apply Isometry.of_dist_eq
  intro f h
  simp only [dist_eq_norm]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (wienerRecapVectorLp_difference_sq P B hB f h)

/-- Any vector L2 approximation converges to this same completed integral. -/
lemma wienerRecapVectorLp_tendsto {ι : Type*} {l : Filter ι}
    {f : ι → Lp (EuclideanSpace ℝ (Fin d)) 2 sourceWienerTimeMeasure}
    {g : Lp (EuclideanSpace ℝ (Fin d)) 2 sourceWienerTimeMeasure} (hg : Tendsto f l (𝓝 g)) :
    Tendsto (fun i => wienerRecapVectorLp P B hB (f i)) l (𝓝 (wienerRecapVectorLp P B hB g)) :=
  (wienerRecapVectorLp_isometry P B hB).continuous.continuousAt.tendsto.comp hg

end ProSto.Brownian
