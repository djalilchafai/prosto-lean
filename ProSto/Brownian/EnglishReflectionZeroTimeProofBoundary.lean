import ProSto.Brownian.ReflectionClosedEndpointPartition
import ProSto.Brownian.EnglishHittingNegativeLevelBoundary

/-! Isolated D16: an actual source Brownian model double-counts the closed
endpoint atom at t=a=0. Its actual supremum/absolute-endpoint laws still agree
and are the genuine Dirac probability, not zero measures. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
noncomputable section
namespace ProSto.Brownian.EnglishReflectionZero
abbrev Sample := EnglishNegativeHit.Sample
abbrev P := EnglishNegativeHit.P
abbrev B := EnglishNegativeHit.B

def maximumEvent : Set Sample := {ω | (0 : ℝ)≤pathSupremum (B := B) 0 ω}
def lowerEvent : Set Sample := {ω | (0 : ℝ)≤pathSupremum (B := B) 0 ω ∧ B 0 ω≤0}
def upperEvent : Set Sample := {ω | (0 : ℝ)≤pathSupremum (B := B) 0 ω ∧ (0 : ℝ)≤B 0 ω}

theorem maximum_probability : P maximumEvent=1 := by
  have he : maximumEvent =ᵐ[P] Set.univ := by
    filter_upwards [EnglishNegativeHit.original_zero_start] with ω hω
    simp [maximumEvent,pathSupremum,hω]
  rw [measure_congr he,measure_univ]

theorem lower_probability : P lowerEvent=1 := by
  have he : lowerEvent =ᵐ[P] Set.univ := by
    filter_upwards [EnglishNegativeHit.original_zero_start] with ω hω
    simp [lowerEvent,pathSupremum,hω]
  rw [measure_congr he,measure_univ]

theorem upper_probability : P upperEvent=1 := by
  have he : upperEvent =ᵐ[P] Set.univ := by
    filter_upwards [EnglishNegativeHit.original_zero_start] with ω hω
    simp [upperEvent,pathSupremum,hω]
  rw [measure_congr he,measure_univ]

theorem closed_partition_failure : P maximumEvent≠P lowerEvent+P upperEvent := by
  rw [maximum_probability,lower_probability,upper_probability]
  norm_num

theorem supremum_zero_law : P.map (pathSupremum (B := B) 0)=Measure.dirac (0 : ℝ) := by
  have he : pathSupremum (B := B) 0 =ᵐ[P] fun _ => (0 : ℝ) := by
    filter_upwards [EnglishNegativeHit.original_zero_start] with ω hω
    simp [pathSupremum,hω]
  rw [Measure.map_congr he]
  simp

theorem abs_endpoint_zero_law : P.map (fun ω => |B 0 ω|)=Measure.dirac (0 : ℝ) := by
  have he : (fun ω => |B 0 ω|) =ᵐ[P] fun _ => (0 : ℝ) := by
    filter_upwards [EnglishNegativeHit.original_zero_start] with ω hω
    simp [hω]
  rw [Measure.map_congr he]
  simp

theorem source_counterexample :
    IsSourceFilteredBrownian 1 P (sourceWienerFiltration 1) (sourceWienerEvaluation 1) ∧
    IsFrenchSourceBrownian 1 P (sourceWienerEvaluation 1) ∧
    P maximumEvent=1 ∧ P lowerEvent=1 ∧ P upperEvent=1 ∧
    P maximumEvent≠P lowerEvent+P upperEvent ∧
    P.map (pathSupremum (B := B) 0)=Measure.dirac (0 : ℝ) ∧
    P.map (pathSupremum (B := B) 0)=P.map (fun ω => |B 0 ω|) :=
  ⟨sourceWiener_canonical_Brownian 1,EnglishNegativeHit.actual_source_isFrench,
    maximum_probability,lower_probability,upper_probability,closed_partition_failure,
    supremum_zero_law,supremum_zero_law.trans abs_endpoint_zero_law.symm⟩
end ProSto.Brownian.EnglishReflectionZero
