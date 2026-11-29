import ProSto.Gaussian.RejectionSamplerGeometricTermination

/-! The actual selected proposal, with an explicit fallback0 only when no
trial ever accepts. Its measurability and selected-index identities are
proved before the returned probability law is computed. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
noncomputable section
namespace ProSto.Gaussian

def rejectionSamplerIndex {α : Type*} (A : Set α) (ω : ℕ → α) : ℕ :=
  WithTop.untopD 0 (rejectionSamplerFirstTime A ω)

def rejectionSamplerReturned {α : Type*} (A : Set α) (v : α → ℝ) (ω : ℕ → α) : ℝ :=
  if rejectionSamplerFirstTime A ω=⊤ then 0 else v (ω (rejectionSamplerIndex A ω))

theorem rejectionSampler_index_measurable {α : Type*} [MeasurableSpace α]
    (A : Set α) (hA : MeasurableSet A) : Measurable (rejectionSamplerIndex A) :=
  (measurable_of_countable (WithTop.untopD 0)).comp (rejectionSampler_firstTime_measurable A hA)

theorem rejectionSampler_returned_measurable {α : Type*} [MeasurableSpace α]
    (A : Set α) (hA : MeasurableSet A) (v : α → ℝ) (hv : Measurable v) :
    Measurable (rejectionSamplerReturned A v) := by
  have hsel : Measurable (fun ω : ℕ → α => ω (rejectionSamplerIndex A ω)) := by
    have he : Measurable (fun p : ℕ × (ℕ → α) => p.2 p.1) :=
      measurable_from_prod_countable_right (fun n => measurable_pi_apply n)
    exact he.comp ((rejectionSampler_index_measurable A hA).prodMk measurable_id)
  exact Measurable.ite ((rejectionSampler_firstTime_measurable A hA) (measurableSet_singleton ⊤))
    measurable_const (hv.comp hsel)

theorem rejectionSampler_firstTime_eq_index {α : Type*} (A : Set α) (ω : ℕ → α)
    (h : rejectionSamplerFirstTime A ω < ⊤) :
    rejectionSamplerFirstTime A ω = (rejectionSamplerIndex A ω : WithTop ℕ) := by
  cases he : rejectionSamplerFirstTime A ω with
  | top => simp [he] at h
  | coe n =>
    simp only [rejectionSamplerIndex,he,WithTop.untopD_coe,WithTop.untopD_natCast]
    simpa only [Nat.cast_id] using (WithTop.coe_natCast (α := ℕ) n)

theorem rejectionSampler_returned_at_first {α : Type*} (A : Set α) (v : α → ℝ)
    (ω : ℕ → α) (n : ℕ) (hn : ω∈rejectionSamplerFirstEvent A n) :
    rejectionSamplerReturned A v ω = v (ω n) := by
  have he := (rejectionSampler_firstTime_eq_iff A ω n).mpr hn
  simp only [rejectionSamplerReturned,rejectionSamplerIndex,he,WithTop.coe_ne_top,ite_false]
  exact congrArg (fun k => v (ω k)) (WithTop.untopD_natCast (α := ℕ) 0 n)

theorem rejectionSampler_returned_event_iff {α : Type*} (A : Set α) (v : α → ℝ)
    (s : Set ℝ) (ω : ℕ → α) (ht : rejectionSamplerFirstTime A ω < ⊤) :
    rejectionSamplerReturned A v ω∈s ↔
      ω∈⋃ n, rejectionSamplerFirstMarked A (A∩v ⁻¹' s) n := by
  have hindex := rejectionSampler_firstTime_eq_index A ω ht
  have hfirst := (rejectionSampler_firstTime_eq_iff A ω (rejectionSamplerIndex A ω)).mp hindex
  constructor
  · intro hs
    refine Set.mem_iUnion.mpr ⟨rejectionSamplerIndex A ω,⟨hfirst.1,?_⟩,hfirst.2⟩
    rw [rejectionSampler_returned_at_first A v ω _ hfirst] at hs
    exact hs
  · intro hs
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hs
    rw [rejectionSampler_returned_at_first A v ω n ⟨hn.1.1,hn.2⟩]
    exact hn.1.2

end ProSto.Gaussian
