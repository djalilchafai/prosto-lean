import ProSto.Martingales.ContinuousLocalGridRefinement
import ProSto.Martingales.ContinuousLocalPhysicalDyadicGrid

/-! Actual physical dyadic terminal left sums and their refined differences.
Coarse-coefficient measurability is derived from the actual predecessor-time
inequality, rather than supplied as a desired predictable-transform contract. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

def continuousLocal_physicalTerminalLeftSum {Ω : Type*} (M : ℝ≥0 → Ω → ℝ)
    (T n : ℕ) : Ω → ℝ := continuousLocal_gridTransform M (continuousLocal_physicalDyadicTime n)
      (fun i => M (continuousLocal_physicalDyadicTime n i)) (T*(2 : ℕ)^n)

def continuousLocal_dyadicDifferenceCoefficient {Ω : Type*} (M : ℝ≥0 → Ω → ℝ)
    (n m i : ℕ) (ω : Ω) : ℝ := M (continuousLocal_physicalDyadicTime (n+m) i) ω-
      M (continuousLocal_physicalDyadicTime n (i/(2 : ℕ)^m)) ω

lemma continuousLocal_gridTransform_sub_coeff {Ω : Type*} (M : ℝ≥0 → Ω → ℝ)
    (a : ℕ → ℝ≥0) (H G : ℕ → Ω → ℝ) (N : ℕ) :
    continuousLocal_gridTransform M a (fun i ω => H i ω-G i ω) N=
      (fun ω => continuousLocal_gridTransform M a H N ω-continuousLocal_gridTransform M a G N ω) := by
  funext ω
  simp only [continuousLocal_gridTransform,continuousLocal_gridTerm,sub_mul,Finset.sum_sub_distrib]

lemma continuousLocal_physicalTerminalLeft_refinement {Ω : Type*} (M : ℝ≥0 → Ω → ℝ)
    (T n m : ℕ) :
    continuousLocal_gridTransform M (continuousLocal_physicalDyadicTime (n+m))
      (fun i => M (continuousLocal_physicalDyadicTime n (i/(2 : ℕ)^m))) (T*(2 : ℕ)^(n+m))=
      continuousLocal_physicalTerminalLeftSum M T n := by
  funext ω
  have hh := continuousLocal_gridLeft_refinement M (continuousLocal_physicalDyadicTime n)
    (continuousLocal_physicalDyadicTime (n+m)) ((2 : ℕ)^m) (by positivity)
    (fun j => continuousLocal_physicalDyadicTime_refine n m j) (T*(2 : ℕ)^n) ω
  have hcount : (T*(2 : ℕ)^n)*(2 : ℕ)^m=T*(2 : ℕ)^(n+m) := by rw [pow_add,Nat.mul_assoc]
  rw [hcount] at hh
  exact hh

lemma continuousLocal_physicalTerminalLeft_difference {Ω : Type*} (M : ℝ≥0 → Ω → ℝ)
    (T n m : ℕ) :
    (fun ω => continuousLocal_physicalTerminalLeftSum M T (n+m) ω-
      continuousLocal_physicalTerminalLeftSum M T n ω)=
      continuousLocal_gridTransform M (continuousLocal_physicalDyadicTime (n+m))
        (continuousLocal_dyadicDifferenceCoefficient M n m) (T*(2 : ℕ)^(n+m)) := by
  unfold continuousLocal_dyadicDifferenceCoefficient
  rw [continuousLocal_gridTransform_sub_coeff]
  rw [continuousLocal_physicalTerminalLeft_refinement M T n m]
  rfl

lemma continuousLocal_dyadicDifferenceCoefficient_measurable {Ω : Type*}
    [mΩ : MeasurableSpace Ω] (F : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ)
    (hm : StronglyAdapted F M) (n m i : ℕ) :
    StronglyMeasurable[F (continuousLocal_physicalDyadicTime (n+m) i)]
      (continuousLocal_dyadicDifferenceCoefficient M n m i) := by
  change StronglyMeasurable[F (continuousLocal_physicalDyadicTime (n+m) i)]
    (fun ω => M (continuousLocal_physicalDyadicTime (n+m) i) ω-
      M (continuousLocal_physicalDyadicTime n (i/(2 : ℕ)^m)) ω)
  apply (hm (continuousLocal_physicalDyadicTime (n+m) i)).sub
  apply (hm (continuousLocal_physicalDyadicTime n (i/(2 : ℕ)^m))).mono
  apply F.mono
  exact_mod_cast (sub_nonneg.mp (continuousLocal_physicalDyadic_parent_gap n m i).1)

lemma continuousLocal_dyadicDifferenceCoefficient_bound {Ω : Type*} (M : ℝ≥0 → Ω → ℝ)
    (K : ℝ) (ω : Ω) (hb : ∀ t, |M t ω| ≤ K) (n m i : ℕ) :
    |continuousLocal_dyadicDifferenceCoefficient M n m i ω| ≤ 2*K := by
  unfold continuousLocal_dyadicDifferenceCoefficient
  have h1 := hb (continuousLocal_physicalDyadicTime (n+m) i)
  have h2 := hb (continuousLocal_physicalDyadicTime n (i/(2 : ℕ)^m))
  exact (abs_sub _ _).trans (by linarith)


end
end ProSto.Martingales
