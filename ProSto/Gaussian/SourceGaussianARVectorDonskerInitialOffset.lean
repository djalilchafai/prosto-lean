import ProSto.Gaussian.SourceGaussianARVectorDonsker
import Mathlib.MeasureTheory.Measure.DiracProba

/-! Deterministic initial-state correction to the critical Gaussian AR
polygonal Donsker limit. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal
noncomputable section

namespace ProSto.Gaussian

def sourceGaussianARInitialOffsetPath (d : ℕ) (y₀ : SourceGaussianARState d)
    (n : ℕ) : C(ℝ≥0, Fin d → ℝ) :=
  ContinuousMap.const ℝ≥0 (fun i => y₀.ofLp i / Real.sqrt (n : ℝ))

/-- Coordinate increments of the source AR process at the critical parameter. -/
def sourceGaussianARProcessIncrement (d : ℕ) (y₀ : SourceGaussianARState d)
    (i : Fin d) (k : ℕ) (ω : SourceGaussianARPath d) : ℝ :=
  (sourceGaussianARProcess d 1 y₀ (k + 1) ω -
    sourceGaussianARProcess d 1 y₀ k ω).ofLp i

theorem sourceGaussianARProcessIncrement_eq_innovation (d : ℕ)
    (y₀ : SourceGaussianARState d) (i : Fin d) (k : ℕ)
    (ω : SourceGaussianARPath d) :
    sourceGaussianARProcessIncrement d y₀ i k ω =
      (sourceGaussianARInnovation d k ω).ofLp i := by
  simp [sourceGaussianARProcessIncrement,
    sourceGaussianAR_critical_increment_eq_innovation]

/-- Polygonal trajectory obtained by interpolating the actual critical AR
process increments, with the initial value included. -/
def sourceGaussianARProcessTrajectoryPath (d : ℕ) (y₀ : SourceGaussianARState d)
    (n : ℕ) (ω : SourceGaussianARPath d) : C(ℝ≥0, Fin d → ℝ) :=
  sourceGaussianARVectorPath d n ω + sourceGaussianARInitialOffsetPath d y₀ n

def sourceGaussianARProcessIncrementPath (d : ℕ) (y₀ : SourceGaussianARState d)
    (n : ℕ) (ω : SourceGaussianARPath d) : C(ℝ≥0, Fin d → ℝ) :=
  ContinuousMap.piEquiv (ℝ≥0) (fun _ : Fin d => ℝ)
    (fun i => sourceGaussianARScalarDonskerPath n
      (fun k => sourceGaussianARProcessIncrement d y₀ i k ω))

theorem sourceGaussianARProcessIncrementPath_eq_innovationPath (d : ℕ)
    (y₀ : SourceGaussianARState d) (n : ℕ) (ω : SourceGaussianARPath d) :
    sourceGaussianARProcessIncrementPath d y₀ n ω = sourceGaussianARVectorPath d n ω := by
  ext t i
  change sourceGaussianARScalarDonskerPath n
      (fun k => sourceGaussianARProcessIncrement d y₀ i k ω) t =
    sourceGaussianARScalarDonskerPath n
      (sourceGaussianARScalarSequence d i ω) t
  congr 2
  funext k
  exact sourceGaussianARProcessIncrement_eq_innovation d y₀ i k ω

theorem sourceGaussianARProcessTrajectoryPath_eq_source_interpolation (d : ℕ)
    (y₀ : SourceGaussianARState d) (n : ℕ) (ω : SourceGaussianARPath d) :
    sourceGaussianARProcessTrajectoryPath d y₀ n ω =
      sourceGaussianARProcessIncrementPath d y₀ n ω +
        sourceGaussianARInitialOffsetPath d y₀ n := by
  simp only [sourceGaussianARProcessTrajectoryPath,
    sourceGaussianARProcessIncrementPath_eq_innovationPath]


def sourceGaussianARVectorTrajectoryLawWithInitial (d : ℕ)
    (y₀ : SourceGaussianARState d) (n : ℕ) :
    ProbabilityMeasure C(ℝ≥0, Fin d → ℝ) :=
  (sourceGaussianARVectorTrajectoryLaw d n).map
    (fun w => w + sourceGaussianARInitialOffsetPath d y₀ n)

theorem sourceGaussianARVectorTrajectoryLawWithInitial_eq_source_process_law (d : ℕ)
    (y₀ : SourceGaussianARState d) (n : ℕ) :
    (sourceGaussianARVectorTrajectoryLawWithInitial d y₀ n).toMeasure =
      (sourceGaussianARLaw d).map (sourceGaussianARProcessTrajectoryPath d y₀ n) := by
  rw [sourceGaussianARVectorTrajectoryLawWithInitial,
    ProbabilityMeasure.toMeasure_map, sourceGaussianARVectorTrajectoryLaw]
  exact Measure.map_map (by fun_prop) (sourceGaussianARVectorPath_measurable d n)

theorem sourceGaussianARInitialOffsetPath_tendsto (d : ℕ)
    (y₀ : SourceGaussianARState d) :
    Tendsto (sourceGaussianARInitialOffsetPath d y₀) atTop (𝓝 0) := by
  have hscale : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) := by
    exact tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hvec : Tendsto
      (fun (n : ℕ) (i : Fin d) => y₀.ofLp i * (Real.sqrt (n : ℝ))⁻¹) atTop
      (𝓝 (fun _ : Fin d => 0)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    convert (continuous_const_mul (y₀.ofLp i)).continuousAt.tendsto.comp hscale using 1
    · funext n
      rfl
    · simp
  have hconst : Continuous (fun x : Fin d → ℝ => ContinuousMap.const ℝ≥0 x) := by
    fun_prop
  have := hconst.continuousAt.tendsto.comp hvec
  have hzero : ContinuousMap.const ℝ≥0 (fun _ : Fin d => (0 : ℝ)) = 0 := by
    ext t i
    simp [ContinuousMap.const]
  rw [hzero] at this
  convert this using 1
  · funext n
    ext t i
    simp [sourceGaussianARInitialOffsetPath, div_eq_mul_inv]

def sourceGaussianARInitialJointLaw (d : ℕ) (y₀ : SourceGaussianARState d)
    (n : ℕ) : ProbabilityMeasure (Fin 2 → C(ℝ≥0, Fin d → ℝ)) :=
  ProbabilityMeasure.pi (fun i =>
    if i = 0 then sourceGaussianARVectorTrajectoryLaw d n
    else MeasureTheory.diracProba (sourceGaussianARInitialOffsetPath d y₀ n))

def sourceGaussianARInitialJointLimit (d : ℕ) :
    ProbabilityMeasure (Fin 2 → C(ℝ≥0, Fin d → ℝ)) :=
  ProbabilityMeasure.pi (fun i =>
    if i = 0 then sourceGaussianARVectorWienerMeasure d
    else MeasureTheory.diracProba 0)

def sourceGaussianARAddTwoPaths (d : ℕ)
    (f : Fin 2 → C(ℝ≥0, Fin d → ℝ)) :
    C(ℝ≥0, Fin d → ℝ) := f 0 + f 1

theorem sourceGaussianARAddTwoPaths_continuous (d : ℕ) :
    Continuous (sourceGaussianARAddTwoPaths d) := by
  have h0 : Continuous (fun f : Fin 2 → C(ℝ≥0, Fin d → ℝ) => f 0) :=
    continuous_apply 0
  have h1 : Continuous (fun f : Fin 2 → C(ℝ≥0, Fin d → ℝ) => f 1) :=
    continuous_apply 1
  exact continuous_add.comp (h0.prodMk h1)

theorem sourceGaussianARPiFinTwo_add_dirac (d : ℕ)
    (μ : ProbabilityMeasure C(ℝ≥0, Fin d → ℝ))
    (c : C(ℝ≥0, Fin d → ℝ)) :
    ((ProbabilityMeasure.pi (fun i : Fin 2 =>
        if i = 0 then μ else MeasureTheory.diracProba c)).map
          (sourceGaussianARAddTwoPaths d)).toMeasure =
      (μ.map (fun w => w + c)).toMeasure := by
  let ν : Fin 2 → Measure C(ℝ≥0, Fin d → ℝ) := fun i =>
    if i = 0 then μ.toMeasure else Measure.dirac c
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => C(ℝ≥0, Fin d → ℝ))
  have hp : (Measure.pi ν).map e = (ν 0).prod (ν 1) :=
    (measurePreserving_piFinTwo ν).map_eq
  have hp' : ((ν 0).prod (ν 1)).map e.symm = Measure.pi ν := by
    calc
      _ = ((Measure.pi ν).map e).map e.symm := by rw [hp]
      _ = Measure.pi ν := MeasurableEquiv.map_symm_map e
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_pi]
  have hν : (fun i : Fin 2 =>
      (if i = 0 then μ else MeasureTheory.diracProba c).toMeasure) = ν := by
    funext i
    fin_cases i <;> simp [ν, MeasureTheory.diracProba]
  rw [hν]
  have h0 : ν 0 = μ.toMeasure := by simp [ν]
  have h1 : ν 1 = Measure.dirac c := by simp [ν]
  rw [← hp', h0, h1, Measure.map_map (sourceGaussianARAddTwoPaths_continuous d).measurable
    (MeasurableEquiv.measurable e.symm), Measure.prod_dirac c,
    Measure.map_map
      ((sourceGaussianARAddTwoPaths_continuous d).measurable.comp
        (MeasurableEquiv.measurable e.symm)) (by fun_prop)]
  rfl

theorem sourceGaussianARInitialJointLaw_tendsto (d : ℕ)
    (y₀ : SourceGaussianARState d) :
    Tendsto (sourceGaussianARInitialJointLaw d y₀) atTop
      (𝓝 (sourceGaussianARInitialJointLimit d)) := by
  have hcoords : Tendsto
      (fun (n : ℕ) (i : Fin 2) => if i = 0 then sourceGaussianARVectorTrajectoryLaw d n
        else MeasureTheory.diracProba (sourceGaussianARInitialOffsetPath d y₀ n))
      atTop
      (𝓝 (fun (i : Fin 2) => if i = 0 then sourceGaussianARVectorWienerMeasure d
        else MeasureTheory.diracProba 0)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    fin_cases i
    · simpa using sourceGaussianARVector_donsker d
    · convert (MeasureTheory.continuous_diracProba.continuousAt.tendsto.comp
        (sourceGaussianARInitialOffsetPath_tendsto d y₀)) using 1
      · ext n
        simp
      · simp
  have hprod := (ProbabilityMeasure.continuous_pi.tendsto _).comp hcoords
  change Tendsto (fun n => ProbabilityMeasure.pi (fun i : Fin 2 =>
      if i = 0 then sourceGaussianARVectorTrajectoryLaw d n
      else MeasureTheory.diracProba (sourceGaussianARInitialOffsetPath d y₀ n))) atTop _
  exact hprod

theorem sourceGaussianARVectorTrajectoryLawWithInitial_eq_joint_map (d : ℕ)
    (y₀ : SourceGaussianARState d) (n : ℕ) :
    (sourceGaussianARVectorTrajectoryLawWithInitial d y₀ n).toMeasure =
      ((sourceGaussianARInitialJointLaw d y₀ n).map (sourceGaussianARAddTwoPaths d)).toMeasure := by
  let μ : Fin 2 → Measure C(ℝ≥0, Fin d → ℝ) := fun i =>
    if i = 0 then (sourceGaussianARVectorTrajectoryLaw d n).toMeasure
    else Measure.dirac (sourceGaussianARInitialOffsetPath d y₀ n)
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => C(ℝ≥0, Fin d → ℝ))
  have hp : (Measure.pi μ).map e = (μ 0).prod (μ 1) :=
    (measurePreserving_piFinTwo μ).map_eq
  have h := sourceGaussianARPiFinTwo_add_dirac d
    (sourceGaussianARVectorTrajectoryLaw d n) (sourceGaussianARInitialOffsetPath d y₀ n)
  simpa [sourceGaussianARVectorTrajectoryLawWithInitial,
    sourceGaussianARInitialJointLaw, MeasureTheory.diracProba,
    ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_pi] using h.symm

theorem sourceGaussianARVector_donsker_with_initial (d : ℕ)
    (y₀ : SourceGaussianARState d) :
    Tendsto (fun n => sourceGaussianARVectorTrajectoryLawWithInitial d y₀ n) atTop
      (𝓝 (sourceGaussianARVectorWienerMeasure d)) := by
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (sourceGaussianARInitialJointLaw d y₀) (sourceGaussianARInitialJointLimit d)
    (sourceGaussianARInitialJointLaw_tendsto d y₀)
    (sourceGaussianARAddTwoPaths_continuous d)
  have htarget : (sourceGaussianARInitialJointLimit d).map
      (sourceGaussianARAddTwoPaths d) = sourceGaussianARVectorWienerMeasure d := by
    apply Subtype.ext
    have h := sourceGaussianARPiFinTwo_add_dirac d
      (sourceGaussianARVectorWienerMeasure d) (0 : C(ℝ≥0, Fin d → ℝ))
    simpa [sourceGaussianARInitialJointLimit] using h
  have hmap' : Tendsto (fun n => (sourceGaussianARInitialJointLaw d y₀ n).map
      (sourceGaussianARAddTwoPaths d)) atTop
      (𝓝 (sourceGaussianARVectorWienerMeasure d)) := by
    simpa [htarget] using hmap
  clear hmap
  apply hmap'.congr'
  filter_upwards [] with n
  apply Subtype.ext
  exact (sourceGaussianARVectorTrajectoryLawWithInitial_eq_joint_map d y₀ n).symm

end ProSto.Gaussian
