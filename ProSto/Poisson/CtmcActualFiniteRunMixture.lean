import ProSto.Poisson.CtmcActualRunClockLaw
import ProSto.Poisson.CtmcActualRunCountPartition
import ProSto.Poisson.CtmcFiniteProductMixture

/-! The actual finite jump-state prefix law is partitioned by the original
positive holding counts, then its simultaneous Gamma laws are mixed. -/
open MeasureTheory ProbabilityTheory Set Filter Classical
open scoped ENNReal
set_option autoImplicit false
noncomputable section
namespace ProSto.Poisson
open ProSto.Markov
variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E]
  [MeasurableSpace E] [MeasurableSingletonClass E]

theorem sourceCtmcActualJumpTime_aemeasurable (S : SourceMarkovProcess Ω E)
    (A : E × ℕ → Ω → ℝ) (hA : ∀ q, Measurable (A q)) (rate : E → ℝ) (hr : ∀ x,0 < rate x)
    (hlaw : ∀ q,HasLaw (A q) (expMeasure (rate q.1)) S.measure)
    (hnonexplosion : ∀ᵐ ω ∂S.measure,
      nonExplosionTotalTime (sourceCtmcHolding (fun k ω => S.trajectory ω k) A) ω = ∞) (n : ℕ) :
    AEMeasurable (sourceCtmcActualJumpTime S A n) S.measure := by
  have he := sourceCtmcActualJumpTime_eq_embedded_ae S A rate hr hlaw hnonexplosion
  exact (sourceCtmcActualEmbeddedTime_measurable S A hA n).aemeasurable.congr
    (he.mono (fun _ h => (h n).symm))

theorem sourceCtmcActualDurationVector_aemeasurable (S : SourceMarkovProcess Ω E)
    (A : E × ℕ → Ω → ℝ) (hA : ∀ q, Measurable (A q)) (rate : E → ℝ) (hr : ∀ x,0 < rate x)
    (hlaw : ∀ q,HasLaw (A q) (expMeasure (rate q.1)) S.measure)
    (hnonexplosion : ∀ᵐ ω ∂S.measure,
      nonExplosionTotalTime (sourceCtmcHolding (fun k ω => S.trajectory ω k) A) ω = ∞) (r : ℕ) :
    AEMeasurable (sourceCtmcActualDurationVector S A r) S.measure := by
  apply aemeasurable_pi_iff.mpr
  intro j
  exact ((sourceCtmcActualJumpTime_aemeasurable S A hA rate hr hlaw hnonexplosion (j.val+1)).sub
    (sourceCtmcActualJumpTime_aemeasurable S A hA rate hr hlaw hnonexplosion j.val)).ennreal_toReal

/-- Raw joint-prefix law before normalizing or summing the count vectors. -/
theorem sourceCtmc_actual_finite_run_mixture (S : SourceMarkovProcess Ω E)
    (A : E × ℕ → Ω → ℝ) (hA : ∀ q, Measurable (A q)) (rate : E → ℝ)
    (hr : ∀ x,0 < rate x)
    (hlaw : ∀ q,HasLaw (A q) (expMeasure (rate q.1)) S.measure) (hi : iIndepFun A S.measure)
    (hZA : IndepFun S.trajectory (fun ω q => A q ω) S.measure)
    (hnonexplosion : ∀ᵐ ω ∂S.measure,
      nonExplosionTotalTime (sourceCtmcHolding (fun k ω => S.trajectory ω k) A) ω = ∞)
    (x : ℕ → E) (r : ℕ) (hxy : ∀ j,j < r → x (j+1) ≠ x j) :
    (S.measure.restrict (S.trajectory ⁻¹' sourceCtmcFiniteJumpStateEvent x r)).map
      (sourceCtmcActualDurationVector S A r) =
      Measure.sum (fun m : Fin r → ℕ =>
        (S.initialLaw (x 0) * ∏ j ∈ Finset.range r,
          (S.transition (x j) (x j) ^ sourceCtmcExtendRunCounts m j * S.transition (x j) (x (j+1)))) •
        Measure.pi (fun j : Fin r => gammaMeasure ((m j : ℝ)+1) (rate (x j.val)))) := by
  have hV := sourceCtmcActualDurationVector_aemeasurable S A hA rate hr hlaw hnonexplosion r
  have hu : S.trajectory ⁻¹' sourceCtmcFiniteJumpStateEvent x r =
      ⋃ m : Fin r → ℕ, S.trajectory ⁻¹' sourceCtmcRunAtom x (sourceCtmcExtendRunCounts m) r := by
    rw [sourceCtmc_finite_state_eq_union_counts,Set.preimage_iUnion]
  have hd : Pairwise (Function.onFun Disjoint
      (fun m : Fin r → ℕ => S.trajectory ⁻¹' sourceCtmcRunAtom x (sourceCtmcExtendRunCounts m) r)) := by
    intro m l hml
    change Disjoint (S.trajectory ⁻¹' sourceCtmcRunAtom x (sourceCtmcExtendRunCounts m) r)
      (S.trajectory ⁻¹' sourceCtmcRunAtom x (sourceCtmcExtendRunCounts l) r)
    rw [Set.disjoint_left]
    intro ω hm hl
    exact (Set.disjoint_left.mp (sourceCtmc_run_count_atoms_disjoint x r hml)) hm hl
  have hrestr := Measure.restrict_iUnion (μ := S.measure) hd
    (fun m => sourceCtmcRunAtom_measurable S x (sourceCtmcExtendRunCounts m) r)
  rw [hu,hrestr]
  have hsumV : AEMeasurable (sourceCtmcActualDurationVector S A r)
      (Measure.sum (fun m : Fin r → ℕ => S.measure.restrict
        (S.trajectory ⁻¹' sourceCtmcRunAtom x (sourceCtmcExtendRunCounts m) r))) := by
    rw [← hrestr]
    exact hV.restrict
  rw [Measure.map_sum hsumV]
  congr 1
  funext m
  rw [sourceCtmc_actual_run_clock_restricted_law S A hA rate hr hlaw hi hZA hnonexplosion x
    (sourceCtmcExtendRunCounts m) r,sourceCtmcRunAtom_mass S x (sourceCtmcExtendRunCounts m) r hxy]
  have hm : ∀ j : Fin r, sourceCtmcExtendRunCounts m j.val = m j := fun j => by
    simp [sourceCtmcExtendRunCounts, j.isLt]
  simp only [hm]
end ProSto.Poisson
