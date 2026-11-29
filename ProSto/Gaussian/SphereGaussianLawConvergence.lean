import ProSto.Gaussian.SphereGaussianProjection

/-! Full weak convergence of the actual uniform-sphere marginal laws. The
canonical iid coupling is constructed, not supplied as an existence premise.
The source's LLN argument supplies its almost sure convergence; exact marginal
laws transfer that conclusion to arbitrary original sphere-valued vectors. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section
namespace ProSto.Gaussian

def sphereGaussianIidLaw : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)

instance sphereGaussianIidLaw_probability : IsProbabilityMeasure sphereGaussianIidLaw := by
  unfold sphereGaussianIidLaw
  infer_instance

theorem sphereGaussian_iid_coordinate_law (i : ℕ) :
    HasLaw (fun ω : ℕ → ℝ => ω i) (gaussianReal 0 1) sphereGaussianIidLaw :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 0 1) i).hasLaw

theorem sphereGaussian_iid_independent :
    iIndepFun (fun i (ω : ℕ → ℝ) => ω i) sphereGaussianIidLaw :=
  iIndepFun_infinitePi (X := fun _ : ℕ => id) (fun _ => measurable_id)

theorem sphereGaussian_marginal_laws_tendsto (k : ℕ) :
    Tendsto (fun n => ((sphereGaussianSurfaceLaw n).map (sphereGaussianProjection k n)).toProbabilityMeasure)
      atTop (𝓝 (multivariateGaussian 0 (1 : Matrix (Fin k) (Fin k) ℝ)).toProbabilityMeasure) := by
  let Z : ℕ → (ℕ → ℝ) → ℝ := fun i ω => ω i
  have hm : ∀ i, Measurable (Z i) := fun i => measurable_pi_apply i
  have hD := tendstoInDistribution_of_ae_tendsto
    (fun n => (sphereGaussianNormalizedBlock_measurable Z hm k n).aemeasurable)
    (sphereGaussianBlock_measurable Z hm k).aemeasurable
    (sphereGaussian_block_ae_limit sphereGaussianIidLaw Z hm sphereGaussian_iid_independent
      sphereGaussian_iid_coordinate_law k)
  have hlimit := (sphereGaussian_block_hasLaw sphereGaussianIidLaw Z sphereGaussian_iid_independent
    sphereGaussian_iid_coordinate_law k).map_eq
  have hconv : Tendsto (fun n => (sphereGaussianIidLaw.map
      (sphereGaussianNormalizedBlock Z k n)).toProbabilityMeasure)
      atTop (𝓝 (multivariateGaussian 0 (1 : Matrix (Fin k) (Fin k) ℝ)).toProbabilityMeasure) := by
    have hl : (sphereGaussianIidLaw.map (sphereGaussianBlock Z k)).toProbabilityMeasure =
        (multivariateGaussian 0 (1 : Matrix (Fin k) (Fin k) ℝ)).toProbabilityMeasure :=
      Subtype.ext hlimit
    have hd := hD.tendsto
    change Tendsto (fun n => (sphereGaussianIidLaw.map
      (sphereGaussianNormalizedBlock Z k n)).toProbabilityMeasure) atTop
      (𝓝 (sphereGaussianIidLaw.map (sphereGaussianBlock Z k)).toProbabilityMeasure) at hd
    rwa [hl] at hd
  apply hconv.congr'
  filter_upwards [eventually_ge_atTop k] with n hn
  apply Subtype.ext
  change sphereGaussianIidLaw.map (sphereGaussianNormalizedBlock Z k n) =
    (sphereGaussianSurfaceLaw n).map (sphereGaussianProjection k n)
  have hs := sphereGaussian_normalized_prefix_hasLaw sphereGaussianIidLaw Z
    sphereGaussian_iid_independent sphereGaussian_iid_coordinate_law n
  rw [← hs.map_eq]
  rw [Measure.map_map (sphereGaussianProjection_measurable k n)
    (show Measurable (fun ω => sphereGaussianScaledDirection n (sphereGaussianBlock Z n ω)) from
      (sphereGaussianScaledDirection_measurable n).comp (sphereGaussianBlock_measurable Z hm n))]
  congr 1
  funext ω
  exact sphereGaussian_normalized_block_eq_projection Z k n hn ω

theorem sphereGaussian_original_projection_limit
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : (n : ℕ) → Ω → EuclideanSpace ℝ (Fin n))
    (hX : ∀ n, HasLaw (X n) (sphereGaussianSurfaceLaw n) P) (k : ℕ) :
    TendstoInDistribution (fun n ω => sphereGaussianProjection k n (X n ω))
      atTop id (fun _ => P) (multivariateGaussian 0 (1 : Matrix (Fin k) (Fin k) ℝ)) where
  forall_aemeasurable n := (sphereGaussianProjection_measurable k n).comp_aemeasurable (hX n).aemeasurable
  tendsto := by
    have heq (n : ℕ) : P.map (fun ω => sphereGaussianProjection k n (X n ω)) =
        (sphereGaussianSurfaceLaw n).map (sphereGaussianProjection k n) := by
      rw [← (hX n).map_eq]
      exact ((sphereGaussianProjection_measurable k n).aemeasurable.map_map_of_aemeasurable
        (hX n).aemeasurable).symm
    have hf : (fun n => (P.map (fun ω => sphereGaussianProjection k n (X n ω))).toProbabilityMeasure) =
        (fun n => ((sphereGaussianSurfaceLaw n).map (sphereGaussianProjection k n)).toProbabilityMeasure) := by
      funext n
      exact Subtype.ext (heq n)
    change Tendsto (fun n => (P.map (fun ω => sphereGaussianProjection k n (X n ω))).toProbabilityMeasure)
      atTop (𝓝 ((multivariateGaussian 0 (1 : Matrix (Fin k) (Fin k) ℝ)).map id).toProbabilityMeasure)
    simp only [Measure.map_id, hf]
    exact sphereGaussian_marginal_laws_tendsto k

end ProSto.Gaussian
