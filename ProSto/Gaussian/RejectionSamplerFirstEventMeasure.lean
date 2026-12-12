import ProSto.Gaussian.RejectionSamplerFirstTime

/-! Exact cylinder probabilities for the actual iid infinite-product model.
The first accepted mark and preceding rejections are derived coordinate events. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Gaussian

def rejectionSamplerIidLaw {α : Type*} [MeasurableSpace α] (μ : Measure α) : Measure (ℕ → α) :=
  Measure.infinitePi (fun _ : ℕ => μ)

instance rejectionSamplerIidLaw_probability {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] : IsProbabilityMeasure (rejectionSamplerIidLaw μ) := by
  unfold rejectionSamplerIidLaw
  infer_instance

def rejectionSamplerFirstMarked {α : Type*} (A B : Set α) (n : ℕ) : Set (ℕ → α) :=
  {ω | ω n∈B ∧ ∀ k<n, ω k∉A}

theorem rejectionSampler_firstMarked_measurable {α : Type*} [MeasurableSpace α]
    (A B : Set α) (hA : MeasurableSet A) (hB : MeasurableSet B) (n : ℕ) :
    MeasurableSet (rejectionSamplerFirstMarked A B n) := by
  have hAk (k : ℕ) : MeasurableSet {ω : ℕ → α | ω k∉A} :=
    hA.compl.preimage (measurable_pi_apply k)
  have hp : MeasurableSet {ω : ℕ → α | ∀ k<n, ω k∉A} := by
    simpa only [Set.iInter_ofPred] using MeasurableSet.iInter (fun k : ℕ =>
      MeasurableSet.iInter (fun hk : k<n => hAk k))
  exact (hB.preimage (measurable_pi_apply n)).inter hp

theorem rejectionSampler_firstMarked_measure {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (A B : Set α)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (n : ℕ) :
    rejectionSamplerIidLaw μ (rejectionSamplerFirstMarked A B n) = (μ Aᶜ)^n*μ B := by
  classical
  have he : rejectionSamplerFirstMarked A B n =
      Set.pi (Finset.range (n+1) : Set ℕ) (fun k => if k=n then B else Aᶜ) := by
    ext ω
    simp only [rejectionSamplerFirstMarked,mem_ofPred_eq,Set.mem_pi,Finset.mem_coe,Finset.mem_range]
    constructor
    · rintro ⟨hb,hp⟩ k hk
      by_cases hkn : k=n
      · simpa [hkn] using hb
      · simp only [ite_eq_right hkn,mem_compl_iff]
        exact hp k (by omega)
    · intro hh
      constructor
      · have hn := hh n (by omega)
        simpa using hn
      · intro k hk
        have hn := hh k (by omega)
        simpa [show k≠n by omega] using hn
  rw [he,rejectionSamplerIidLaw]
  have hm := Measure.infinitePi_pi (μ := fun _ : ℕ => μ)
    (s := Finset.range (n+1)) (t := fun k => if k=n then B else Aᶜ)
    (fun k hk => by split_ifs; exact hB; exact hA.compl)
  rw [hm,Finset.prod_range_succ]
  simp only [ite_true]
  congr 1
  calc
    (∏ k ∈ Finset.range n, μ (if k=n then B else Aᶜ)) = ∏ k ∈ Finset.range n, μ Aᶜ := by
      apply Finset.prod_congr rfl
      intro k hk
      rw [ite_eq_right (by have hkn := Finset.mem_range.mp hk; omega)]
    _ = (μ Aᶜ)^n := by simp

theorem rejectionSampler_firstEvent_measure {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (A : Set α) (hA : MeasurableSet A) (n : ℕ) :
    rejectionSamplerIidLaw μ (rejectionSamplerFirstEvent A n) = (μ Aᶜ)^n*μ A :=
  rejectionSampler_firstMarked_measure μ A A hA hA n

end ProSto.Gaussian
