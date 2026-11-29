import ProSto.Poisson.OrderStatisticsUniformSimplexVolume
import Mathlib.MeasureTheory.Group.Measure

/-! Strict ordered interval volumes, with arbitrary endpoints. Empty
coordinate blocks are retained and have volume one. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson

def orderStatisticsUniformIntervalSimplex (n : ℕ) (a b : ℝ) : Set (Fin n → ℝ) :=
  {w | StrictMono w} ∩ Set.univ.pi (fun _ => Ioo a b)

theorem orderStatisticsUniformIntervalSimplex_measurable (n : ℕ) (a b : ℝ) :
    MeasurableSet (orderStatisticsUniformIntervalSimplex n a b) :=
  (poisson_strict_order_measurable n).inter (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)

theorem orderStatisticsUniform_interval_simplex_volume (n : ℕ) (a b : ℝ) (hab : a < b) :
    volume (orderStatisticsUniformIntervalSimplex n a b) =
      (ENNReal.ofReal (b-a))^n / (n.factorial : ℝ≥0∞) := by
  have he : (fun w : Fin n → ℝ => w + (fun _ => a)) ⁻¹'
      orderStatisticsUniformIntervalSimplex n a b = poissonUniformSimplex n (b-a) := by
    ext w
    change (StrictMono (w + (fun _ => a)) ∧ ∀ i ∈ Set.univ, a < w i+a ∧ w i+a < b) ↔
      (StrictMono w ∧ ∀ i ∈ Set.univ, 0 < w i ∧ w i < b-a)
    constructor
    · rintro ⟨ho,hb⟩
      refine ⟨fun i j hij => ?_, fun i hi => ?_⟩
      · exact (add_lt_add_iff_right a).mp (ho hij)
      · have hh := hb i hi; constructor <;> linarith
    · rintro ⟨ho,hb⟩
      refine ⟨fun i j hij => ?_, fun i hi => ?_⟩
      · change w i+a < w j+a
        linarith [ho hij]
      · have hh := hb i hi; constructor <;> linarith
  have hm := (measurePreserving_add_right (volume : Measure (Fin n → ℝ)) (fun _ => a)).measure_preimage
    (orderStatisticsUniformIntervalSimplex_measurable n a b).nullMeasurableSet
  rw [he] at hm
  rw [← hm]
  exact orderStatisticsUniform_simplex_volume n (b-a) (sub_pos.mpr hab)

end ProSto.Poisson
