import ProSto.Poisson.PoissonArrivalTriangularCoordinates
import ProSto.Poisson.PoissonFiniteWaitProductDensity
import ProSto.Poisson.PoissonPreservingDensityTransport
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Basic

/-! Source `stato` (i): the original iid waiting product is pushed through
the actual determinant-one triangular arrival map. The resulting density
contains the derived inverse interarrival coordinates explicitly. -/
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson

theorem sourcePoisson_arrival_vector_transported_density
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P) (n : ℕ) :
    P.map (fun ω (i : Fin (n+1)) => sourcePoissonArrival (fun k => E k ω) (i.val+1)) =
      volume.withDensity (fun t : Fin (n+1) → ℝ =>
        ∏ i, exponentialPDF rate ((poissonArrivalTriangularEquiv (n+1)).symm t i)) := by
  classical
  let waitBlock : Ω → Fin (n+1) → ℝ := fun ω i => E i.val ω
  have hp : Measurable waitBlock := measurable_pi_iff.mpr (fun i => hE i.val)
  have hi : iIndepFun (fun i : Fin (n+1) => E i.val) P := hind.precomp Fin.val_injective
  have hl : P.map waitBlock = Measure.pi (fun _ : Fin (n+1) => expMeasure rate) := by
    have h := hi.map_fun_eq_pi_map (fun i : Fin (n+1) => (hlaw i.val).aemeasurable)
    simpa only [(hlaw _).map_eq] using h
  let e := (poissonArrivalTriangularEquiv (n+1)).toHomeomorph.toMeasurableEquiv
  have he : MeasurePreserving e volume volume := poissonArrivalTriangularEquiv_preserves_volume (n+1)
  have hf : Measurable (fun w : Fin (n+1) → ℝ => ∏ i, exponentialPDF rate (w i)) :=
    Finset.measurable_prod _ (fun i _ =>
      (ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal rate)).comp (measurable_pi_apply i))
  calc
    P.map (fun ω (i : Fin (n+1)) => sourcePoissonArrival (fun k => E k ω) (i.val+1)) =
        (P.map waitBlock).map e := by
      rw [Measure.map_map e.measurable hp]
      congr 1
      funext ω i
      exact (poissonArrivalTriangularEquiv_actual_prefix (n+1) (fun k => E k ω) i).symm
    _ = (Measure.pi (fun _ : Fin (n+1) => expMeasure rate)).map e := by rw [hl]
    _ = (volume.withDensity (fun w : Fin (n+1) → ℝ => ∏ i, exponentialPDF rate (w i))).map e := by
      rw [poisson_finite_wait_product_density rate hr]
    _ = volume.withDensity (fun t : Fin (n+1) → ℝ =>
        ∏ i, exponentialPDF rate ((poissonArrivalTriangularEquiv (n+1)).symm t i)) :=
      poisson_preserving_map_withDensity volume e he _ hf

end ProSto.Poisson
