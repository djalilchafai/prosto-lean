import ProSto.Markov.SourceInvariantMeasureNormalizationProof
import ProSto.Markov.SourceGreenGeneratorInverse

/-! The recurrent residual proof and the transient dominated-convergence
proof of the invariant measure theorem, French lines 1870–1892. -/
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

theorem recurrent_measure_residual_power_argument (K : E → E → ℝ≥0∞) (hr : ∀ z, ∑' y, K z y=1)
    (hi : ∀ u v, sourceKernelLeads K u v) (hc : CanonicalKernelRecurrent K hr)
    (μ : Measure E) (hm : chapterInvariantMeasure K μ) (x : E) (hx : μ {x}=1) :
    let R := canonicalReturnOccupationWeight K hr x
    let d := fun y => μ {y} - R y
    (∀ y, R y ≤ μ {y}) ∧ InvariantENNWeight K R ∧ R x=1 ∧ InvariantENNWeight K d ∧ d x=0 ∧
    (∀ n y, d x = ∑' w, d w * countableKernelPower K n w x ∧
      d y * countableKernelPower K n y x ≤ d x) ∧
    (∀ y, ∃ n : ℕ, 0<n ∧ 0<countableKernelPower K n y x ∧ d y=0 ∧ μ {y}=R y) := by
  intro R d
  have hdom := canonicalReturnOccupation_le_normalized_invariant K hr x _ hm.2.2 hx
  have hR : InvariantENNWeight K R := sourceChain_meanVisits_invariant_of_recurrent
    (canonicalSourceLawFrom K hr x) x (canonicalSourceLawFrom_initial_self K hr x) (hc x)
  have hrx : R x=1 := sourceChain_meanVisits_self _ x (canonicalSourceLawFrom_initial_self K hr x)
  have hd := invariantENNWeight_residual K _ _ hm.2.2 hR hdom (fun y => ne_top_of_le_ne_top (hm.2.1 y) (hdom y))
  have zero : d x=0 := by simp [d,hx,hrx]
  have bound (n y) := subinvariantWeight_mul_kernelPower_le K d (fun z => (hd z).le) n y x
  refine ⟨hdom,hR,hrx,hd,zero,fun n y => ⟨?_,bound n y⟩,fun y => ?_⟩
  · simpa only [mul_comm] using (invariantENNWeight_kernelPower K d hd n x).symm
  · obtain ⟨n,hn,hp⟩ := hi y x
    have hmul := bound n y
    rw [zero,nonpos_iff_eq_zero,mul_eq_zero] at hmul
    have he := hmul.resolve_right hp.ne'
    exact ⟨n,hn,hp,he,le_antisymm (tsub_eq_zero_iff_le.mp he) (hdom y)⟩

theorem transient_measure_power_limit (K : E → E → ℝ≥0∞) (hr : ∀ z, ∑' y, K z y=1)
    (ht : CanonicalKernelTransient K hr) (μ : Measure E) [IsFiniteMeasure μ] (y : E) :
    (∀ x, kernelGreenPotential K x y ≠ ⊤ ∧ Tendsto (fun n => countableKernelPower K n x y) atTop (𝓝 0)) ∧
    Integrable (fun _ : E => (1:ℝ)) μ ∧
    Tendsto (fun n => ∑' x, μ {x} * countableKernelPower K n x y) atTop (𝓝 0) ∧
    (InvariantENNWeight K (fun x => μ {x}) → (∀ n, (∑' x, μ {x} * countableKernelPower K n x y) = μ {y}) ∧ μ {y}=0) := by
  have green (x : E) := canonicalGreen_incoming_finite_of_returnProbability_lt_one K hr y (ht y) x
  have decay (x : E) := countableKernelPower_tendsto_zero_of_green_finite K x y (green x)
  have hi := tendsto_lintegral_of_dominated_convergence (μ:=μ) (fun _ : E => (1:ℝ≥0∞))
    (F:=fun n x => countableKernelPower K n x y) (f:=fun _ => 0)
    (fun _ => measurable_of_countable _) (fun n => ae_of_all _ (fun x => countableKernelPower_le_one K hr n x y))
    (by simp) (ae_of_all _ decay)
  have hsum (n : ℕ) : (∫⁻ x, countableKernelPower K n x y ∂μ) = ∑' x, μ {x} * countableKernelPower K n x y := by
    conv_lhs => rw [← Measure.sum_smul_dirac μ]
    rw [lintegral_sum_measure]
    simp only [lintegral_smul_measure,lintegral_dirac,smul_eq_mul]
  simp only [hsum,lintegral_zero] at hi
  refine ⟨fun x => ⟨green x,decay x⟩,integrable_const _,hi,fun hm => ?_⟩
  have he (n : ℕ) : (∑' x, μ {x} * countableKernelPower K n x y) = μ {y} := by
    simpa only [mul_comm] using invariantENNWeight_kernelPower K _ hm n y
  exact ⟨he,tendsto_nhds_unique (show Tendsto (fun _ : ℕ => μ {y}) atTop (𝓝 (μ {y})) from tendsto_const_nhds) (by simpa only [he] using hi)⟩

theorem transient_invariant_measure_infinite_consequences (K : E → E → ℝ≥0∞) (hr : ∀ z, ∑' y, K z y=1)
    (hi : ∀ u v, sourceKernelLeads K u v) (ht : CanonicalKernelTransient K hr) (x : E) :
    (∀ μ : Measure E, chapterInvariantMeasure K μ → μ univ=⊤) ∧ Infinite E ∧
      ¬ ∃ π : Measure E, IsProbabilityMeasure π ∧ chapterInvariantMeasure K π :=
  (irreducible_transient_recurrent_measure_alternatives K hr hi x).2.2 ht

end ProSto.Markov
