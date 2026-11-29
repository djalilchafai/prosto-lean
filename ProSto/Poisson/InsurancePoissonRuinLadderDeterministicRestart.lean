import ProSto.Poisson.InsurancePoissonRuinLadderFiltration
import Mathlib.Probability.IdentDistribIndep

/-! Fresh deterministic tails for the actual history before each increment.
No stopped-tail law is postulated. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace ProSto.Poisson

 theorem insuranceRuinLadderTail_measurable {Ω : Type*} [MeasurableSpace Ω]
    (Z : ℕ → Ω → ℝ) (hZ : ∀ i, Measurable (Z i)) (n : ℕ) :
    Measurable (insuranceRuinLadderTail Z n) :=
  measurable_pi_iff.mpr (fun k => hZ (n+k))

 theorem insuranceRuinLadderTail_independent_history {Ω : Type*} [m : MeasurableSpace Ω]
    (P : Measure Ω) (Z : ℕ → Ω → ℝ) (hZ : ∀ i, Measurable (Z i))
    (hi : iIndepFun Z P) (n : ℕ) :
    Indep (insuranceRuinLadderFiltration Z hZ n)
      (MeasurableSpace.comap (insuranceRuinLadderTail Z n) inferInstance) P := by
  have hd : Disjoint (Iio n) (Ici n) := by
    apply disjoint_left.mpr
    intro i hi hj
    exact (not_lt_of_ge (show n ≤ i from hj)) (show i < n from hi)
  have hh := indep_iSup_of_disjoint (fun i => (hZ i).comap_le) hi hd
  apply indep_of_indep_of_le_right hh
  have hm : @Measurable Ω (ℕ → ℝ)
      (⨆ i ∈ Ici n, MeasurableSpace.comap (Z i) inferInstance) _
      (insuranceRuinLadderTail Z n) := by
    letI : MeasurableSpace Ω := ⨆ i ∈ Ici n, MeasurableSpace.comap (Z i) inferInstance
    apply measurable_pi_iff.mpr
    intro k
    apply Measurable.of_comap_le
    exact le_iSup_of_le (n+k) (le_iSup_of_le (Nat.le_add_right n k) le_rfl)
  exact hm.comap_le

 theorem insuranceRuinLadderTail_identDistrib {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Z : ℕ → Ω → ℝ) (hZ : ∀ i, Measurable (Z i))
    (hi : iIndepFun Z P) (heq : ∀ i, IdentDistrib (Z i) (Z 0) P P) (n : ℕ) :
    IdentDistrib (insuranceRuinLadderTail Z n) (fun ω i => Z i ω) P P := by
  exact IdentDistrib.pi (fun i => (heq (n+i)).trans (heq i).symm)
    (hi.precomp (g := fun i => n+i) (fun i j h => Nat.add_left_cancel h)) hi

end ProSto.Poisson
