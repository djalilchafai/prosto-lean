import ProSto.Poisson.InsurancePoissonRuinDriftIncrements
import Mathlib.Probability.Process.HittingTime
import Mathlib.Probability.Independence.InfinitePi

/-! The actual increment history for the printed negative-drift ladder proof,
exam2025:437–444. Time n reveals precisely increments with index<n.
This filtration leaves the first future increment at index n fresh. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Poisson

def insuranceRuinLadderSum {Ω : Type*} (Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, Z i ω

def insuranceRuinLadderTail {Ω : Type*} (Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℕ → ℝ :=
  fun k => Z (n+k) ω

def insuranceRuinLadderFiltration {Ω : Type*} [m : MeasurableSpace Ω]
    (Z : ℕ → Ω → ℝ) (hZ : ∀ n, Measurable (Z n)) : Filtration ℕ m where
  seq n := ⨆ i : ℕ, ⨆ (_ : i<n), MeasurableSpace.comap (Z i) inferInstance
  mono' := by
    intro n k hnk
    exact iSup_le fun i => iSup_le fun hi =>
      le_iSup_of_le i (le_iSup_of_le (lt_of_lt_of_le hi hnk) le_rfl)
  le' := fun _ => iSup_le fun i => iSup_le fun _ => (hZ i).comap_le

theorem insuranceRuinLadder_coordinate_measurable {Ω : Type*} [MeasurableSpace Ω]
    (Z : ℕ → Ω → ℝ) (hZ : ∀ n, Measurable (Z n)) (n i : ℕ) (hi : i<n) :
    Measurable[insuranceRuinLadderFiltration Z hZ n] (Z i) :=
  Measurable.of_comap_le (le_iSup_of_le i (le_iSup_of_le hi le_rfl))

theorem insuranceRuinLadderSum_adapted {Ω : Type*} [MeasurableSpace Ω]
    (Z : ℕ → Ω → ℝ) (hZ : ∀ n, Measurable (Z n)) :
    Adapted (insuranceRuinLadderFiltration Z hZ) (insuranceRuinLadderSum Z) := by
  intro n
  exact Finset.measurable_sum _ fun i hi =>
    insuranceRuinLadder_coordinate_measurable Z hZ n i (Finset.mem_range.mp hi)

theorem insuranceRuinLadderSum_shift {Ω : Type*} (Z : ℕ → Ω → ℝ)
    (n k : ℕ) (ω : Ω) :
    (∑ i ∈ Finset.range k, insuranceRuinLadderTail Z n ω i) =
      insuranceRuinLadderSum Z (n+k) ω-insuranceRuinLadderSum Z n ω := by
  simp only [insuranceRuinLadderSum,insuranceRuinLadderTail,Finset.sum_range_add]
  ring

theorem insuranceRuinLadderSum_actual_walk {Ω : Type*}
    (E X : ℕ → Ω → ℝ) (p : ℝ) (n : ℕ) (ω : Ω) :
    insuranceRuinLadderSum (insuranceRuinDriftIncrement E X p) n ω =
      insuranceRuinWalk (fun i => E i ω) (fun i => X i ω) p n := rfl

end ProSto.Poisson
