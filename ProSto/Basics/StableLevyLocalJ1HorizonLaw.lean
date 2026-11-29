import ProSto.Basics.StableLevyLocalJ1CadlagMeasurability
import ProSto.Poisson.ExponentialMemorylessnessForward

/-! The actual exponential weighting measure for the standard integral
local J1 metric. It is a nonatomic probability on nonnegative horizons,
with strictly positive tails exp(-T). No path topology is assumed. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal ENNReal
noncomputable section
namespace ProSto.Basics

def stableLevyLocalJ1HorizonLaw : Measure ℝ≥0 := (expMeasure 1).map Real.toNNReal

instance stableLevyLocalJ1HorizonLaw_probability : IsProbabilityMeasure stableLevyLocalJ1HorizonLaw := by
  haveI := isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < 1)
  unfold stableLevyLocalJ1HorizonLaw
  infer_instance

theorem stableLevyLocalJ1HorizonLaw_tail (T : ℝ≥0) :
    stableLevyLocalJ1HorizonLaw (Ioi T) = ENNReal.ofReal (Real.exp (-(T : ℝ))) := by
  rw [stableLevyLocalJ1HorizonLaw,Measure.map_apply (by fun_prop : Measurable Real.toNNReal) measurableSet_Ioi]
  have he : Real.toNNReal ⁻¹' Ioi T = Ioi (T : ℝ) := by
    ext x
    exact Real.lt_toNNReal_iff_coe_lt
  rw [he]
  simpa only [one_mul] using ProSto.Poisson.ExponentialMemorylessnessForward.expMeasure_tail
    (rate := 1) (t := (T : ℝ)) (by norm_num) T.property

theorem stableLevyLocalJ1HorizonLaw_tail_pos (T : ℝ≥0) : 0 < stableLevyLocalJ1HorizonLaw (Ioi T) := by
  rw [stableLevyLocalJ1HorizonLaw_tail]
  exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)

theorem stableLevyLocalJ1HorizonLaw_singleton_zero : stableLevyLocalJ1HorizonLaw {0} = 0 := by
  haveI := isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < 1)
  rw [stableLevyLocalJ1HorizonLaw,Measure.map_apply (by fun_prop : Measurable Real.toNNReal) (measurableSet_singleton 0)]
  have he : Real.toNNReal ⁻¹' ({0} : Set ℝ≥0) = Iic (0 : ℝ) := by
    ext x
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_Iic,Real.toNNReal_eq_zero]
  rw [he,← ofReal_cdf (expMeasure 1) 0,cdf_expMeasure_eq (by norm_num)]
  norm_num

instance stableLevyLocalJ1HorizonLaw_noAtoms : NullSingletonClass stableLevyLocalJ1HorizonLaw := by
  constructor
  intro T
  by_cases hT : T = 0
  · subst T
    exact stableLevyLocalJ1HorizonLaw_singleton_zero
  · rw [stableLevyLocalJ1HorizonLaw,Measure.map_apply (by fun_prop : Measurable Real.toNNReal) (measurableSet_singleton T)]
    have hp : 0 < T := pos_iff_ne_zero.mpr hT
    have he : Real.toNNReal ⁻¹' {T} = ({(T : ℝ)} : Set ℝ) := by
      ext x
      simp only [Set.mem_preimage,Set.mem_singleton_iff]
      constructor
      · intro hx
        have hxpos : 0 < x := (Real.lt_toNNReal_iff_coe_lt (r := 0)).mp (hx ▸ hp)
        rw [← Real.coe_toNNReal x hxpos.le,hx]
      · intro hx
        rw [hx,Real.toNNReal_coe]
    rw [he]
    simp [expMeasure,gammaMeasure]

end ProSto.Basics
