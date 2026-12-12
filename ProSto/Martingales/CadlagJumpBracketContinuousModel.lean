import ProSto.Martingales.CadlagJumpBracketDiscreteModel
import ProSto.Martingales.CadlagJumpBracketDefinitions

/-! The actual original-time martingale and clocks obtained by the discrete
floor embedding. The oblique clock is the conditional-increment definition,
not a supplied deterministic variance or compensation contract. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Martingales
noncomputable section

 def cadlagJumpFiltration := sourceDiscreteFloorFiltration cadlagJumpDiscreteFiltration
 def cadlagJumpProcess := sourceDiscreteFloorProcess cadlagJumpDiscreteProcess
 def cadlagJumpRightClock := sourceDiscreteFloorProcess (sourceDiscreteRightBracket cadlagJumpDiscreteProcess)
 def cadlagJumpPredictableClock := sourceDiscreteFloorProcess
   (obliqueBracket cadlagJumpDiscreteFiltration cadlagJumpProbability cadlagJumpDiscreteProcess)

 theorem sourceDiscreteFloorIndex_eq_zero_iff (t : ℝ≥0) : sourceDiscreteFloorIndex t=0 ↔ t<1 := by
  change ⌊(t : ℝ)⌋₊=0 ↔ t<1
  constructor
  · intro h
    have hh : ⌊(t : ℝ)⌋₊<1 := by simpa only [h] using Nat.zero_lt_one
    exact_mod_cast (Nat.floor_lt_one (NNReal.coe_nonneg t)).mp hh
  · intro h
    have hh : (t : ℝ)<1 := by exact_mod_cast h
    exact Nat.lt_one_iff.mp ((Nat.floor_lt_one (NNReal.coe_nonneg t)).mpr hh)

 theorem cadlagJumpProcess_step (t : ℝ≥0) (ω : CadlagJumpSample) :
    cadlagJumpProcess t ω=if 1≤t then cadlagJumpVariable ω else 0 := by
  change cadlagJumpDiscreteProcess (sourceDiscreteFloorIndex t) ω=_
  by_cases ht : (1 : ℝ≥0) ≤ t
  · have hn : sourceDiscreteFloorIndex t≠0 := fun hn => not_lt_of_ge ht ((sourceDiscreteFloorIndex_eq_zero_iff t).mp hn)
    simp [cadlagJumpDiscreteProcess,hn,ht]
  · have hn := (sourceDiscreteFloorIndex_eq_zero_iff t).mpr (lt_of_not_ge ht)
    simp [cadlagJumpDiscreteProcess,hn,ht]

 theorem cadlagJumpRightClock_step (t : ℝ≥0) (ω : CadlagJumpSample) :
    cadlagJumpRightClock t ω=if 1≤t then (cadlagJumpVariable ω)^2 else 0 := by
  change sourceDiscreteRightBracket cadlagJumpDiscreteProcess (sourceDiscreteFloorIndex t) ω=_
  rw [cadlagJumpDiscreteProcess_rightBracket]
  by_cases ht : (1 : ℝ≥0) ≤ t
  · have hn : sourceDiscreteFloorIndex t≠0 := fun hn => not_lt_of_ge ht ((sourceDiscreteFloorIndex_eq_zero_iff t).mp hn)
    simp [hn,ht]
  · have hn := (sourceDiscreteFloorIndex_eq_zero_iff t).mpr (lt_of_not_ge ht)
    simp [hn,ht]

 theorem cadlagJumpPredictableClock_step (t : ℝ≥0) (ω : CadlagJumpSample) :
    cadlagJumpPredictableClock t ω=if 1≤t then 2 else 0 := by
  change obliqueBracket cadlagJumpDiscreteFiltration cadlagJumpProbability cadlagJumpDiscreteProcess (sourceDiscreteFloorIndex t) ω=_
  rw [cadlagJumpDiscreteProcess_obliqueBracket]
  by_cases ht : (1 : ℝ≥0) ≤ t
  · have hn : sourceDiscreteFloorIndex t≠0 := fun hn => not_lt_of_ge ht ((sourceDiscreteFloorIndex_eq_zero_iff t).mp hn)
    simp [hn,ht]
  · have hn := (sourceDiscreteFloorIndex_eq_zero_iff t).mpr (lt_of_not_ge ht)
    simp [hn,ht]

 theorem cadlagJumpProcess_martingale : Martingale cadlagJumpProcess cadlagJumpFiltration cadlagJumpProbability :=
  sourceDiscreteFloorProcess_martingale _ _ _ cadlagJumpDiscreteProcess_martingale
 theorem cadlagJumpProcess_memLp (t : ℝ≥0) : MemLp (cadlagJumpProcess t) 2 cadlagJumpProbability :=
  cadlagJumpDiscreteProcess_memLp _
 theorem cadlagJumpProcess_cadlag (ω : CadlagJumpSample) : IsCadlag (fun t => cadlagJumpProcess t ω) :=
  sourceDiscreteFloorProcess_cadlag _ ω
 theorem cadlagJumpRightClock_cadlag (ω : CadlagJumpSample) : IsCadlag (fun t => cadlagJumpRightClock t ω) :=
  sourceDiscreteFloorProcess_cadlag _ ω
 theorem cadlagJumpPredictableClock_cadlag (ω : CadlagJumpSample) : IsCadlag (fun t => cadlagJumpPredictableClock t ω) :=
  sourceDiscreteFloorProcess_cadlag _ ω

 theorem cadlagJumpRightClock_eq_square (t : ℝ≥0) (ω : CadlagJumpSample) :
    cadlagJumpRightClock t ω=(cadlagJumpProcess t ω)^2 := by
  rw [cadlagJumpRightClock_step,cadlagJumpProcess_step]
  split_ifs <;> simp
 theorem cadlagJumpRightClock_adapted : StronglyAdapted cadlagJumpFiltration cadlagJumpRightClock := by
  intro t
  convert (continuous_pow 2).comp_stronglyMeasurable (cadlagJumpProcess_martingale.stronglyMeasurable t) using 1
  funext ω
  exact cadlagJumpRightClock_eq_square t ω

 theorem cadlagJumpPredictableClock_predictable : IsStronglyPredictable cadlagJumpFiltration cadlagJumpPredictableClock := by
  have he : cadlagJumpPredictableClock=(fun t (_ : CadlagJumpSample) => if (1 : ℝ≥0) ≤ t then (2 : ℝ) else 0) := by
    funext t ω
    exact cadlagJumpPredictableClock_step t ω
  rw [he]
  apply sourceCadlag_deterministic_predictable
  exact measurable_const.piecewise measurableSet_Ici measurable_const

 theorem cadlagJumpRightClock_zero : cadlagJumpRightClock 0=(fun _ => (0 : ℝ)) := by
  funext ω
  simp [cadlagJumpRightClock_step]
 theorem cadlagJumpPredictableClock_zero : cadlagJumpPredictableClock 0=(fun _ => (0 : ℝ)) := by
  funext ω
  simp [cadlagJumpPredictableClock_step]
 theorem cadlagJumpProcess_zero : cadlagJumpProcess 0=(fun _ => (0 : ℝ)) := by
  funext ω
  simp [cadlagJumpProcess_step]

 theorem cadlagJumpRightClock_monotone (ω : CadlagJumpSample) : Monotone (fun t => cadlagJumpRightClock t ω) := by
  intro s t hst
  change cadlagJumpRightClock s ω ≤ cadlagJumpRightClock t ω
  rw [cadlagJumpRightClock_step,cadlagJumpRightClock_step]
  by_cases hs : (1 : ℝ≥0) ≤ s
  · have ht := hs.trans hst
    simp [hs,ht]
  · by_cases ht : (1 : ℝ≥0) ≤ t <;> simp [hs,ht,sq_nonneg]
 theorem cadlagJumpPredictableClock_monotone (ω : CadlagJumpSample) : Monotone (fun t => cadlagJumpPredictableClock t ω) := by
  intro s t hst
  change cadlagJumpPredictableClock s ω ≤ cadlagJumpPredictableClock t ω
  rw [cadlagJumpPredictableClock_step,cadlagJumpPredictableClock_step]
  by_cases hs : (1 : ℝ≥0) ≤ s
  · have ht := hs.trans hst
    simp [hs,ht]
  · by_cases ht : (1 : ℝ≥0) ≤ t <;> norm_num [hs,ht]

 theorem cadlagJump_square_compensation_identity :
    (fun t ω => (cadlagJumpProcess t ω)^2-cadlagJumpPredictableClock t ω)=cadlagJumpProcess := by
  funext t ω
  rw [cadlagJumpProcess_step,cadlagJumpPredictableClock_step]
  by_cases ht : (1 : ℝ≥0) ≤ t <;> simp [ht,cadlagJumpVariable_square_relation]
 theorem cadlagJump_right_compensation_identity :
    (fun t ω => cadlagJumpRightClock t ω-cadlagJumpPredictableClock t ω)=cadlagJumpProcess := by
  funext t ω
  rw [cadlagJumpRightClock_eq_square]
  exact congrFun (congrFun cadlagJump_square_compensation_identity t) ω

 theorem cadlagJump_square_compensation_martingale :
    Martingale (fun t ω => (cadlagJumpProcess t ω)^2-cadlagJumpPredictableClock t ω)
      cadlagJumpFiltration cadlagJumpProbability := by
  rw [cadlagJump_square_compensation_identity]
  exact cadlagJumpProcess_martingale
 theorem cadlagJump_right_compensation_martingale :
    Martingale (fun t ω => cadlagJumpRightClock t ω-cadlagJumpPredictableClock t ω)
      cadlagJumpFiltration cadlagJumpProbability := by
  rw [cadlagJump_right_compensation_identity]
  exact cadlagJumpProcess_martingale

 theorem cadlagJump_clocks_ne_after_jump (t : ℝ≥0) (ht : 1≤t) (ω : CadlagJumpSample) :
    cadlagJumpRightClock t ω≠cadlagJumpPredictableClock t ω := by
  rw [cadlagJumpRightClock_step,cadlagJumpPredictableClock_step]
  simp only [ite_eq_left ht]
  fin_cases ω <;> norm_num [cadlagJumpVariable]

end
end ProSto.Martingales
