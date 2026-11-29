import ProSto.Martingales.CadlagDiscreteFloorEmbedding
import ProSto.Martingales.CadlagSingleJumpPhysicalQuadraticVariation

/-! Honest càdlàg source interfaces for the jump part of footnote1428–1436.
These are NOT the continuous-only source QV interface. No general existence,
uniqueness, BDG or predictable-integral theorem is asserted here. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section

 structure IsSourceCadlagRightQuadraticVariation {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 mΩ) (P : Measure Ω) (M Q : ℝ≥0 → Ω → ℝ) : Prop where
  process_adapted : StronglyAdapted F M
  process_cadlag_ae : ∀ᵐ ω ∂P, IsCadlag (fun t => M t ω)
  clock_adapted : StronglyAdapted F Q
  clock_cadlag_ae : ∀ᵐ ω ∂P, IsCadlag (fun t => Q t ω)
  zero_ae : Q 0 =ᵐ[P] (fun _ => 0)
  monotone_ae : ∀ᵐ ω ∂P, Monotone (fun t => Q t ω)
  mesh_limit : ∀ T : ℝ≥0, TendstoInMeasure P
    (fun δ : IntervalPartition 0 (T : ℝ) =>
      brownianPartitionQuadraticVariation (fun r => M r.toNNReal) δ)
    (comap intervalPartitionMesh (𝓝 0)) (Q T)

 structure IsSourceCadlagPredictableCompensator {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 mΩ) (P : Measure Ω) (M A : ℝ≥0 → Ω → ℝ) : Prop where
  martingale : Martingale M F P
  square_integrable : ∀ t, MemLp (M t) 2 P
  process_cadlag_ae : ∀ᵐ ω ∂P, IsCadlag (fun t => M t ω)
  predictable : IsStronglyPredictable F A
  clock_cadlag_ae : ∀ᵐ ω ∂P, IsCadlag (fun t => A t ω)
  zero_ae : A 0 =ᵐ[P] (fun _ => 0)
  monotone_ae : ∀ᵐ ω ∂P, Monotone (fun t => A t ω)
  compensated_square : Martingale (fun t ω => (M t ω)^2-A t ω) F P

 theorem sourceCadlag_deterministic_predictable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 mΩ) (g : ℝ≥0 → ℝ) (hg : Measurable g) :
    IsStronglyPredictable F (fun t _ => g t) := by
  have hfst : Measurable[F.predictable] (Prod.fst : ℝ≥0 × Ω → ℝ≥0) := by
    apply measurable_of_Ioi
    intro t
    have hm : MeasurableSet[F.predictable] (Ioi t ×ˢ (univ : Set Ω)) :=
      measurableSet_predictable_Ioi_prod (@MeasurableSet.univ Ω (F t))
    convert hm using 1
    ext p
    simp
  exact (hg.comp hfst).stronglyMeasurable

end
end ProSto.Martingales
