import ProSto.Brownian.WienerSourceGaussianCylinders
import ProSto.Brownian.WienerSourceHeatKernel

/-! Literal finite heat-kernel density with the source augmented t0=x0=0.
The Gaussian increment product is transported by the derived volume-
preserving triangular map. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

def sourceWienerCylinderDensity {d n : ℕ} (u : Fin n → ℝ≥0) (x : Fin n → Fin d → ℝ) : ℝ≥0∞ :=
  ∏ i : Fin n, ENNReal.ofReal (sourceWienerHeatKernel d
    (sourceWienerAugmentedTimes u i.succ-sourceWienerAugmentedTimes u i.castSucc)
    (sourceWienerAugmentedPositions x i.succ-sourceWienerAugmentedPositions x i.castSucc))

theorem sourceWiener_gaussian_increment_product_density {d n : ℕ}
    (τ : Fin n → ℝ≥0) (hτ : ∀ i, 0<τ i) :
    Measure.pi (fun i => sourceBrownianGaussian d (τ i))=
      volume.withDensity (fun x : Fin n → Fin d → ℝ => ∏ i, ENNReal.ofReal (sourceWienerHeatKernel d (τ i) (x i))) := by
  have h := sourceWiener_finite_product_density n (fun _ => (volume : Measure (Fin d → ℝ)))
    (fun i => sourceBrownianGaussian d (τ i))
    (fun i x => ENNReal.ofReal (sourceWienerHeatKernel d (τ i) x))
    (fun i => sourceWiener_heat_kernel_measurable d (τ i))
    (fun i => sourceWiener_gaussian_heat_density d (τ i) (hτ i))
  simpa only [← volume_pi] using h

theorem sourceWiener_cumulative_heat_density {d n : ℕ} (u : Fin n → ℝ≥0)
    (hu : StrictMono u) (hpos : ∀ i, 0<u i) :
    (Measure.pi (fun i : Fin n => sourceBrownianGaussian d
      (sourceWienerAugmentedTimes u i.succ-sourceWienerAugmentedTimes u i.castSucc))).map (sourceWienerCumulative d n)=
        volume.withDensity (sourceWienerCylinderDensity u) := by
  let τ : Fin n → ℝ≥0 := fun i => sourceWienerAugmentedTimes u i.succ-sourceWienerAugmentedTimes u i.castSucc
  have hτ (i : Fin n) : 0<τ i := tsub_pos_iff_lt.mpr
    (sourceWienerAugmentedTimes_strict u hu hpos (show i.castSucc < i.succ from Fin.castSucc_lt_succ))
  rw [sourceWiener_gaussian_increment_product_density τ hτ]
  have hm : Measurable (fun x : Fin n → Fin d → ℝ => ∏ i, ENNReal.ofReal (sourceWienerHeatKernel d (τ i) (x i))) :=
    Finset.measurable_prod _ (fun i _ => (sourceWiener_heat_kernel_measurable d (τ i)).comp (measurable_pi_apply i))
  rw [sourceWiener_map_density_equiv (sourceWienerCumulative d n) volume volume
    (sourceWienerCumulative_volume d n) _ hm]
  refine congrArg (fun g => (volume : Measure (Fin n → Fin d → ℝ)).withDensity g) (funext fun x => ?_)
  simp only [sourceWienerCylinderDensity]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [sourceWienerCumulative_inverse_adjacent]

theorem sourceBrownian_positive_position_density
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {d n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → Fin d → ℝ)
    (hB : IsSourceFilteredBrownian d P F B) (u : Fin n → ℝ≥0)
    (hu : StrictMono u) (hpos : ∀ i, 0<u i) :
    P.map (fun ω i => B (u i) ω)=volume.withDensity (sourceWienerCylinderDensity u) := by
  rw [sourceBrownian_positive_positions_law P F B hB u hu hpos,
    sourceWiener_cumulative_heat_density u hu hpos]

end ProSto.Brownian
