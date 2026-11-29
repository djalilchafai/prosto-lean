import ProSto.Gaussian.RejectionSamplerFirstEventMeasure

/-! Positive acceptance mass on actual iid trials implies almost-sure
termination. Geometric probabilities are derived by finite-cylinder products;
neither termination nor a first-success law is an input. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Gaussian

def rejectionSamplerSuccessParameter {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (A : Set α) : unitInterval :=
  ⟨μ.real A,measureReal_nonneg,measureReal_le_one⟩

theorem rejectionSampler_parameter_measure {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (A : Set α) :
    ENNReal.ofReal (rejectionSamplerSuccessParameter μ A : ℝ) = μ A :=
  ENNReal.ofReal_toReal (measure_ne_top μ A)

theorem rejectionSampler_parameter_ne_zero {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (A : Set α) (hpos : μ A ≠ 0) :
    rejectionSamplerSuccessParameter μ A ≠ 0 := by
  intro hp
  have hv : (rejectionSamplerSuccessParameter μ A : ℝ)=0 := congrArg Subtype.val hp
  have hh := rejectionSampler_parameter_measure μ A
  rw [hv,ENNReal.ofReal_zero] at hh
  exact hpos hh.symm

theorem rejectionSampler_complement_parameter {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (A : Set α) (hA : MeasurableSet A) :
    μ Aᶜ = ENNReal.ofReal (1-(rejectionSamplerSuccessParameter μ A : ℝ)) := by
  rw [measure_compl hA (measure_ne_top μ A),← rejectionSampler_parameter_measure μ A,
    ENNReal.ofReal_sub 1 (rejectionSamplerSuccessParameter μ A).prop.1,ENNReal.ofReal_one,measure_univ]

theorem rejectionSampler_firstEvent_geometric {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (A : Set α) (hA : MeasurableSet A)
    (hpos : μ A ≠ 0) (n : ℕ) :
    rejectionSamplerIidLaw μ (rejectionSamplerFirstEvent A n) =
      geometricMeasure (rejectionSamplerSuccessParameter μ A) {n} := by
  rw [rejectionSampler_firstEvent_measure μ A hA n,
    rejectionSampler_complement_parameter μ A hA,← rejectionSampler_parameter_measure μ A,
    geometricMeasure_singleton (rejectionSampler_parameter_ne_zero μ A hpos)]
  rw [ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr (rejectionSamplerSuccessParameter μ A).prop.2) n),
    ENNReal.ofReal_pow]
  exact sub_nonneg.mpr (rejectionSamplerSuccessParameter μ A).prop.2

theorem rejectionSampler_termination_probability {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (A : Set α) (hA : MeasurableSet A)
    (hpos : μ A ≠ 0) :
    rejectionSamplerIidLaw μ {ω | ∃ n, ω n∈A} = 1 := by
  classical
  have he : {ω : ℕ → α | ∃ n, ω n∈A} = ⋃ n, rejectionSamplerFirstEvent A n := by
    ext ω
    constructor
    · intro hh
      refine Set.mem_iUnion.mpr ⟨Nat.find hh,?_,?_⟩
      · exact Nat.find_spec hh
      · intro k hk
        exact Nat.find_min hh hk
    · intro hh
      obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hh
      exact ⟨n,hn.1⟩
  rw [he,measure_iUnion (rejectionSampler_firstEvents_disjoint A)
    (rejectionSampler_firstEvent_measurable A hA)]
  simp_rw [rejectionSampler_firstEvent_geometric μ A hA hpos]
  have hd : Pairwise (fun n m : ℕ => Disjoint ({n} : Set ℕ) {m}) :=
    fun n m hnm => Set.disjoint_singleton.mpr hnm
  have hu := measure_iUnion (μ := geometricMeasure (rejectionSamplerSuccessParameter μ A))
    hd (fun n => measurableSet_singleton n)
  have heU : (⋃ n : ℕ, ({n} : Set ℕ)) = univ := by
    ext n
    simp only [Set.mem_iUnion,Set.mem_singleton_iff,Set.mem_univ,iff_true]
    exact ⟨n,rfl⟩
  rw [heU,measure_univ] at hu
  exact hu.symm

theorem rejectionSampler_termination_ae {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (A : Set α) (hA : MeasurableSet A)
    (hpos : μ A ≠ 0) : ∀ᵐ ω ∂rejectionSamplerIidLaw μ, rejectionSamplerFirstTime A ω < ⊤ := by
  have hAn (n : ℕ) : MeasurableSet {ω : ℕ → α | ω n∈A} :=
    hA.preimage (measurable_pi_apply n)
  have hmeas : MeasurableSet {ω : ℕ → α | ∃ n, ω n∈A} := by
    simpa only [Set.iUnion_ofPred] using MeasurableSet.iUnion hAn
  have hh : ∀ᵐ ω ∂rejectionSamplerIidLaw μ, ∃ n, ω n∈A := by
    rw [ae_iff]
    change rejectionSamplerIidLaw μ ({ω : ℕ → α | ∃ n, ω n∈A}ᶜ) = 0
    rw [measure_compl hmeas (measure_ne_top _ _),rejectionSampler_termination_probability μ A hA hpos]
    simp
  exact hh.mono (fun ω hω => (rejectionSampler_firstTime_finite_iff A ω).mpr hω)

end ProSto.Gaussian
