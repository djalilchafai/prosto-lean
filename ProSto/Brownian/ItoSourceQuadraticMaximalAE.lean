import ProSto.Brownian.ItoSourceContinuousQuadraticMaximal
import ProSto.Brownian.ItoSourceNullAugmentedContinuousPair

/-! The energy maximal inequality on the original arbitrary probability
space with AE continuous paths. Null augmentation and fully continuous
versions are constructed internally and removed by simultaneous pathwise
AE comparison; no source completeness/usualness premise is added. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section

theorem itoSource_quadratic_maximal_bound_ae
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M A : ℝ≥0 → Ω → ℝ)
    (hM : Martingale M F P) (hA : StronglyAdapted F A)
    (hQ : Martingale (fun t ω => (M t ω)^2-A t ω) F P)
    (hMC : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (hAC : ∀ᵐ ω ∂P, Continuous (fun t => A t ω))
    (hMono : ∀ᵐ ω ∂P, Monotone (fun t => A t ω))
    (hM0 : ∀ ω, M 0 ω=0) (hA0 : ∀ ω, A 0 ω=0)
    {ε b : ℝ} (hε : 0 < ε) (hb : 0 < b) (R : ℝ≥0) :
    P {ω | ε ≤ pathSupremum (B := fun t ω => |M t ω|) R ω} ≤
      ENNReal.ofReal (b/(ε^2))+P {ω | b ≤ A R ω} := by
  obtain ⟨M',A',hM',hA',hQ',hMC',hAC',hMono',h0,hAgree⟩ :=
    itoSource_null_augmented_continuous_pair P F M A hM hA hQ hMC hAC hMono hM0 hA0
  have hh := itoSource_continuous_quadratic_maximal_bound P (brownianNullAugmentedFiltration P F)
    M' A' hM' hA' hQ' hMC' hAC' hMono' (fun ω => (h0 ω).1) (fun ω => (h0 ω).2) hε hb R
  have hsup : (fun ω => pathSupremum (B := fun t ω => |M' t ω|) R ω) =ᵐ[P]
      (fun ω => pathSupremum (B := fun t ω => |M t ω|) R ω) := by
    filter_upwards [hAgree] with ω hω
    have he : (fun t : ℝ≥0 => |M' t ω|)=(fun t => |M t ω|) :=
      funext (fun t => congrArg abs (hω t).1)
    unfold pathSupremum
    rw [he]
  have hMax : {ω | ε ≤ pathSupremum (B := fun t ω => |M' t ω|) R ω} =ᵐ[P]
      {ω | ε ≤ pathSupremum (B := fun t ω => |M t ω|) R ω} := by
    filter_upwards [hsup] with ω hω
    change (ε ≤ pathSupremum (B := fun t ω => |M' t ω|) R ω) ↔
      (ε ≤ pathSupremum (B := fun t ω => |M t ω|) R ω)
    rw [hω]
  have hEnergy : {ω | b ≤ A' R ω} =ᵐ[P] {ω | b ≤ A R ω} := by
    filter_upwards [hAgree] with ω hω
    change (b ≤ A' R ω) ↔ (b ≤ A R ω)
    rw [(hω R).2]
  rw [measure_congr hMax,measure_congr hEnergy] at hh
  exact hh

end
end ProSto.Brownian
