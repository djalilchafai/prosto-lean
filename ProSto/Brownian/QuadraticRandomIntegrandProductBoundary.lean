import ProSto.Brownian.QuadraticStochasticInterpretation
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → Fin 1 → ℝ}

-- French2146 / English2101: actual input integrand equivalence, rather
-- than only fixed-time identification. No claim about all alternative
-- deterministic-Wiener representations of output random variables.
theorem sourceQuadratic_integrand_not_deterministic_product_ae
    (hB : IsSourceFilteredBrownian 1 P F B) (T : ℝ) (hT : 0 < T) :
    ¬ ∃ f : ℝ → ℝ,
      (fun q : ℝ × Ω => B q.1.toNNReal q.2 0) =ᵐ[((volume : Measure ℝ).restrict (Ioo 0 T)).prod P]
        (fun q => f q.1) := by
  rintro ⟨f,hf⟩
  let μ : Measure ℝ := (volume : Measure ℝ).restrict (Ioo 0 T)
  haveI : NeZero μ := ⟨by
    intro hz
    have hu : μ Set.univ = 0 := by
      rw [hz]
      rfl
    have hpos : 0 < μ Set.univ := by
      simpa [μ,Real.volume_Ioo] using ENNReal.ofReal_pos.mpr hT
    exact (ne_of_gt hpos) hu⟩
  have hsections : ∀ᵐ t ∂μ, (fun ω => B t.toNNReal ω 0) =ᵐ[P] fun _ => f t :=
    Measure.ae_ae_of_ae_prod hf
  obtain ⟨t,ht,hconst⟩ := ((ae_restrict_mem measurableSet_Ioo).and hsections).exists
  have htpos : 0 < t := ht.1
  have htn : 0 < t.toNNReal := Real.toNNReal_pos.mpr htpos
  have hv := hB.isEnglishSourceBrownian.zeroStart_hasLaw hB.zero_ae t.toNNReal
  have hl : HasLaw (fun ω => B t.toNNReal ω 0) (gaussianReal 0 t.toNNReal) P :=
    ((measurePreserving_eval (fun _ : Fin 1 => gaussianReal 0 t.toNNReal) (0 : Fin 1)).hasLaw).comp hv
  have hvar : Var[(fun ω => B t.toNNReal ω 0);P] = (t.toNNReal : ℝ) := by
    rw [hl.variance_eq,variance_id_gaussianReal]
  have hc := variance_congr hconst
  have hz : Var[(fun _ : Ω => f t);P] = 0 := by
    rw [variance_eq_sub (memLp_const (f t))]
    simp
  rw [hvar,hz] at hc
  exact (ne_of_gt (show (0 : ℝ) < t.toNNReal from htn)) hc
end ProSto.Brownian
