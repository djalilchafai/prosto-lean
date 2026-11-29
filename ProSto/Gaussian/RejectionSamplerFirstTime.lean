import Mathlib

/-! The actual extended first acceptance time of an infinite trial path.
No termination hypothesis is built into its definition. Trial0 is the first
trial, so a geometric index counts failures before the first success. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace ProSto.Gaussian

def rejectionSamplerFirstTime {α : Type*} (A : Set α) (ω : ℕ → α) : WithTop ℕ :=
  hittingAfter (fun n (ω : ℕ → α) => ω n) A 0 ω

def rejectionSamplerFirstEvent {α : Type*} (A : Set α) (n : ℕ) : Set (ℕ → α) :=
  {ω | ω n∈A ∧ ∀ k<n, ω k∉A}

theorem rejectionSampler_firstTime_finite_iff {α : Type*} (A : Set α) (ω : ℕ → α) :
    rejectionSamplerFirstTime A ω < ⊤ ↔ ∃ n, ω n∈A := by
  simp only [rejectionSamplerFirstTime,lt_top_iff_ne_top,ne_eq,hittingAfter_eq_top_iff,
    Nat.zero_le,true_implies,not_forall,not_not]

theorem rejectionSampler_firstTime_eq_iff {α : Type*} (A : Set α) (ω : ℕ → α) (n : ℕ) :
    rejectionSamplerFirstTime A ω = n ↔ ω∈rejectionSamplerFirstEvent A n := by
  constructor
  · intro h
    have hn : rejectionSamplerFirstTime A ω ≠ ⊤ := by rw [h]; simp
    have hh := hittingAfter_mem_set_of_ne_top
      (u := fun k (ω : ℕ → α) => ω k) (s := A) (n := 0) (ω := ω) hn
    have hmem : ω n∈A := by
      change ω (rejectionSamplerFirstTime A ω).untopA ∈ A at hh
      rw [h] at hh
      simpa using hh
    refine ⟨hmem,?_⟩
    intro k hk hka
    have hle := hittingAfter_le_of_mem (u := fun k (ω : ℕ → α) => ω k)
      (s := A) (ω := ω) (Nat.zero_le k) hka
    change rejectionSamplerFirstTime A ω ≤ (k : WithTop ℕ) at hle
    rw [h] at hle
    exact (not_le.mpr hk) (WithTop.coe_le_coe.mp hle)
  · rintro ⟨hmem,hprev⟩
    apply le_antisymm
    · exact hittingAfter_le_of_mem (Nat.zero_le n) hmem
    · apply le_of_not_gt
      intro hlt
      obtain ⟨k,hk,hka⟩ := (hittingAfter_lt_iff.mp hlt)
      exact hprev k hk.2 hka

theorem rejectionSampler_firstEvent_measurable {α : Type*} [MeasurableSpace α]
    (A : Set α) (hA : MeasurableSet A) (n : ℕ) :
    MeasurableSet (rejectionSamplerFirstEvent A n) := by
  have hAk (k : ℕ) : MeasurableSet {ω : ℕ → α | ω k∉A} :=
    hA.compl.preimage (measurable_pi_apply k)
  have hp : MeasurableSet {ω : ℕ → α | ∀ k<n, ω k∉A} := by
    simpa only [Set.iInter_ofPred] using MeasurableSet.iInter (fun k : ℕ =>
      MeasurableSet.iInter (fun hk : k<n => hAk k))
  exact (hA.preimage (measurable_pi_apply n)).inter hp

theorem rejectionSampler_firstTime_measurable {α : Type*} [MeasurableSpace α]
    (A : Set α) (hA : MeasurableSet A) : Measurable (rejectionSamplerFirstTime A) := by
  apply measurable_to_countable'
  intro t
  cases t with
  | top =>
    have he : (rejectionSamplerFirstTime A) ⁻¹' {⊤} =
        {ω : ℕ → α | ∀ k, ω k∉A} := by
      ext ω
      simp [rejectionSamplerFirstTime,hittingAfter_eq_top_iff]
    rw [he]
    have hAk (k : ℕ) : MeasurableSet {ω : ℕ → α | ω k∉A} :=
      hA.compl.preimage (measurable_pi_apply k)
    simpa only [Set.iInter_ofPred] using MeasurableSet.iInter hAk
  | coe n =>
    have he : (rejectionSamplerFirstTime A) ⁻¹' {(n : WithTop ℕ)} =
        rejectionSamplerFirstEvent A n := by
      ext ω
      exact rejectionSampler_firstTime_eq_iff A ω n
    exact he.symm ▸ rejectionSampler_firstEvent_measurable A hA n

theorem rejectionSampler_firstEvents_disjoint {α : Type*} (A : Set α) :
    Pairwise (fun m n => Disjoint (rejectionSamplerFirstEvent A m) (rejectionSamplerFirstEvent A n)) := by
  intro m n hmn
  apply Set.disjoint_left.mpr
  intro ω hm hn
  rcases lt_or_gt_of_ne hmn with h|h
  · exact hn.2 m h hm.1
  · exact hm.2 n h hn.1

end ProSto.Gaussian
