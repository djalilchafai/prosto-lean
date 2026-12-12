import ProSto.Brownian.EnglishDyadicStopSeries
import ProSto.Brownian.WienerSourceCanonicalBrownian
import ProSto.Brownian.EnglishBrownianNaturalZeroStartCompanion
import ProSto.Brownian.VectorTimeInversionSourceCoordinates

/-! On canonical Wiener space let T=1 off the zero terminal coordinate and
T=∞ on it. This is almost surely finite. The literal English dyadic series
has value zero on precisely this terminal null event, which is invisible
in the raw initial filtration. -/
open MeasureTheory ProbabilityTheory Set ProSto.Poisson
open scoped ENNReal NNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem english_dyadic_stop_series_exceptional_counterexample :
    let P := sourceWienerMeasure 1
    let F := sourceWienerFiltration 1
    let B := sourceWienerEvaluation 1
    let T := fun w : SourceWienerPath 1 => if w 1 0 = 0 then (∞ : ℝ≥0∞) else 1
    IsSourceFilteredBrownian 1 P F B ∧ IsStoppingTime F T ∧ (∀ᵐ w ∂P, T w < ∞) ∧
    (∀ n, ¬ T ≤ englishDyadicStopSeries T n) ∧
    (∀ n, ¬ IsStoppingTime F (englishDyadicStopSeries T n)) := by
  classical
  let P := sourceWienerMeasure 1
  let F := sourceWienerFiltration 1
  let B := sourceWienerEvaluation 1
  let T := fun w : SourceWienerPath 1 => if w 1 0 = 0 then (∞ : ℝ≥0∞) else 1
  have hB := sourceWiener_canonical_Brownian 1
  have hs : IsStoppingTime F T := by
    intro t
    change MeasurableSet[F t] {w | T w ≤ (t:ℝ≥0∞)}
    by_cases ht : 1 ≤ t
    · have he : {w | T w ≤ (t:ℝ≥0∞)} = {w : SourceWienerPath 1 | w 1 0 ≠ 0} := by
        ext w
        by_cases h : w 1 0 = 0 <;> simp [T,h,ht]
      rw [he]
      exact (F.mono ht) _ (measurableSet_eq_fun ((measurable_pi_apply 0).comp (hB.adapted 1)) measurable_const).compl
    · have he : {w | T w ≤ (t:ℝ≥0∞)} = ∅ := by
        ext w
        by_cases h : w 1 0 = 0 <;> simp [T,h,ht]
      rw [he]
      exact @MeasurableSet.empty _ (F t)
  have hU : HasLaw (fun w : SourceWienerPath 1 => w 1 0) (gaussianReal 0 1) P :=
    ((measurePreserving_eval (fun _ : Fin 1 => gaussianReal 0 1) 0).hasLaw).comp
      (hB.isEnglishSourceBrownian.zeroStart_hasLaw hB.zero_ae 1)
  let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal (by norm_num)
  have hn : ∀ᵐ w ∂P, w 1 0 ≠ 0 :=
    (hU.ae_iff (p := fun x => x ≠ 0) (by measurability)).mpr
      (ae_iff.mpr (by simp))
  let z : SourceWienerPath 1 := 0
  let v : SourceWienerPath 1 := ⟨fun t _ => (t : ℝ),continuous_pi fun _ => NNReal.continuous_coe⟩
  have hzT : T z = ∞ := by simp [T,z]
  have hvT : T v = 1 := by simp [T,v]
  refine ⟨hB,hs,hn.mono (fun w h => by simp [h]),?_,?_⟩
  · intro n h
    have he : T z ≤ englishDyadicStopSeries T n z := h z
    rw [hzT,(english_dyadic_stop_series_infinite T n z hzT).1] at he
    simp at he
  · intro n h
    let D := {w | englishDyadicStopSeries T n w ≤ 0}
    have hD : MeasurableSet[F 0] D := h 0
    have hF : F 0 ≤ MeasurableSpace.comap (B 0) inferInstance := by
      change (⨆ j ≤ (0:ℝ≥0), MeasurableSpace.comap (B j) _) ≤ _
      exact iSup₂_le fun j hj => (nonpos_iff_eq_zero.mp hj) ▸ le_rfl
    obtain ⟨U,_,hU⟩ := hF D hD
    have hz : z ∈ D := (english_dyadic_stop_series_infinite T n z hzT).1.le
    have hv : v ∉ D := by
      have hpos : 0 < englishDyadicStopSeries T n v := by
        rw [english_dyadic_stop_series_finite T n v (by rw [hvT]; simp)]
        exact lt_of_lt_of_le (by rw [hvT]; norm_num) (poissonStoppingDyadic_le T n v)
      exact hpos.not_ge
    have he : B 0 z = B 0 v := by funext i; simp [B,sourceWienerEvaluation,z,v]
    rw [← hU] at hz hv
    exact hv (he ▸ hz : B 0 v ∈ U)

end ProSto.Brownian
