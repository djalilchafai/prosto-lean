import ProSto.Brownian.WienerSourcePositionDifferences
import ProSto.Brownian.WienerSourceCanonicalBrownian

/-! Ordered positive-time positions are the cumulative image of actual
independent Gaussian increments, with the source t0=x0=0 convention. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem sourceBrownian_positive_positions_law
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {d n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → Fin d → ℝ)
    (hB : IsSourceFilteredBrownian d P F B) (u : Fin n → ℝ≥0)
    (hu : StrictMono u) (hpos : ∀ i, 0<u i) :
    P.map (fun ω i => B (u i) ω)=
      (Measure.pi (fun i : Fin n => sourceBrownianGaussian d
        (sourceWienerAugmentedTimes u i.succ-sourceWienerAugmentedTimes u i.castSucc))).map (sourceWienerCumulative d n) := by
  let v := sourceWienerAugmentedTimes u
  let D : Ω → Fin n → Fin d → ℝ := fun ω i => B (v i.succ) ω-B (v i.castSucc) ω
  have hm (t : ℝ≥0) : Measurable (B t) := (hB.adapted t).mono (F.le t) le_rfl
  have hD : Measurable D := Measurable.of_eval (fun i => (hm _).sub (hm _))
  have hDl := sourceBrownian_finite_increment_law P F B hB v (sourceWienerAugmentedTimes_strict u hu hpos).monotone
  rw [← hDl.map_eq,Measure.map_map (sourceWienerCumulative d n).measurable hD]
  apply Measure.map_congr
  filter_upwards [hB.zero_ae] with ω hω
  have haug : sourceWienerAugmentedPositions (fun i => B (u i) ω)=fun j => B (v j) ω := by
    funext j
    cases j using Fin.cases with
    | zero => simpa only [sourceWienerAugmentedPositions,v,sourceWienerAugmentedTimes,Fin.cases_zero] using hω.symm
    | succ j => rfl
  have hinv : (sourceWienerCumulative d n).symm (fun i => B (u i) ω)=D ω := by
    funext i
    rw [sourceWienerCumulative_inverse_adjacent,haug]
  have he := congrArg (sourceWienerCumulative d n) hinv
  simpa only [MeasurableEquiv.apply_symm_apply,Function.comp_apply] using he

end ProSto.Brownian
