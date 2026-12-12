import ProSto.Markov.DirichletSourceFiniteClosure

/-! Literal first-entrance boundary payoff for `dirich`, with a measurable
zero convention on paths that never reach the boundary. -/
open MeasureTheory Set Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]

private def sourceDirichletHitSearch (F : Set E) (ω : ℕ → E) (n : ℕ) : Prop :=
  ω n ∈ F ∨ (n = 0 ∧ ∀ k, ω k ∉ F)

private theorem sourceDirichletHitSearch_exists (F : Set E) (ω : ℕ → E) :
    ∃ n, sourceDirichletHitSearch F ω n := by
  by_cases h : ∃ n, ω n ∈ F
  · obtain ⟨n,hn⟩ := h; exact ⟨n,Or.inl hn⟩
  · exact ⟨0,Or.inr ⟨rfl,by simpa using h⟩⟩

/-- A measurable natural index; zero is only the no-hit fallback. The extended
first hitting time itself remains `sourcePathFirstHit`, including infinity. -/
def sourceDirichletHitIndex (F : Set E) (ω : ℕ → E) : ℕ := by
  classical
  exact Nat.find (sourceDirichletHitSearch_exists F ω)

theorem measurable_sourceDirichletHitIndex (F : Set E) :
    Measurable (sourceDirichletHitIndex F) := by
  classical
  unfold sourceDirichletHitIndex
  apply measurable_find (fun ω => sourceDirichletHitSearch_exists F ω)
  intro n
  change MeasurableSet {ω : ℕ → E | ω n ∈ F ∨ (n = 0 ∧ ∀ k, ω k ∉ F)}
  rw [Set.ofPred_or]
  apply MeasurableSet.union
  · exact (Set.to_countable F).measurableSet.preimage (measurable_pi_apply n)
  · by_cases hn : n = 0
    · simp only [hn,true_and]
      have hm := MeasurableSet.iInter (fun k : ℕ =>
        ((Set.to_countable F).measurableSet.preimage (measurable_pi_apply k)).compl)
      have he : {ω : ℕ → E | ∀ k,ω k ∉ F} =
          ⋂ k : ℕ, ((fun ω : ℕ → E => ω k) ⁻¹' F)ᶜ := by
        ext ω
        simp
      change MeasurableSet {ω : ℕ → E | ∀ k,ω k ∉ F}
      rw [he]
      exact hm
    · simp only [hn,false_and]
      exact MeasurableSet.empty

/-- On a hit path the total index is exactly the genuine first entrance. -/
theorem sourceDirichletHitIndex_eq_find (F : Set E) (ω : ℕ → E)
    (h : ∃ n, ω n ∈ F) : sourceDirichletHitIndex F ω = Nat.find h := by
  classical
  unfold sourceDirichletHitIndex
  apply Nat.find_congr'
  intro n
  change (ω n ∈ F ∨ (n=0 ∧ ∀ k,ω k ∉ F)) ↔ ω n ∈ F
  constructor
  · rintro (hn|⟨_,hall⟩)
    · exact hn
    · obtain ⟨k,hk⟩ := h
      exact (hall k hk).elim
  · exact Or.inl

/-- Actual source payoff, including the correct boundary value at time zero. -/
def sourceDirichletExitPayoff (F : Set E) (g : F → ℝ) (ω : ℕ → E) : ℝ :=
  sourceDirichletExtend F g (ω (sourceDirichletHitIndex F ω))

theorem measurable_sourceDirichletExitPayoff (F : Set E) (g : F → ℝ) :
    Measurable (sourceDirichletExitPayoff F g) := by
  have heval : Measurable (fun p : (ℕ → E) × ℕ => p.1 p.2) :=
    measurable_from_prod_countable_left (fun n => measurable_pi_apply n)
  exact (measurable_of_countable (sourceDirichletExtend F g)).comp
    (heval.comp (measurable_id.prodMk (measurable_sourceDirichletHitIndex F)))

theorem sourceDirichletExitPayoff_no_hit (F : Set E) (g : F → ℝ) (ω : ℕ → E)
    (hn : ¬ ∃ n, ω n ∈ F) : sourceDirichletExitPayoff F g ω = 0 := by
  classical
  have hnot : ω (sourceDirichletHitIndex F ω) ∉ F := fun h => hn ⟨_,h⟩
  simp [sourceDirichletExitPayoff,sourceDirichletExtend,hnot]

theorem sourceDirichletExitPayoff_of_firstHit (F : Set E) (g : F → ℝ) (ω : ℕ → E)
    (t : ℕ) (ht : sourcePathFirstHit F ω = (t : WithTop ℕ)) :
    sourceDirichletExitPayoff F g ω =
      g ⟨ω t,((sourcePathFirstHit_eq_coe_iff F ω t).mp ht).1⟩ := by
  classical
  have hm := (sourcePathFirstHit_eq_coe_iff F ω t).mp ht
  have hex : ∃ n,ω n ∈ F := ⟨t,hm.1⟩
  have hind : sourceDirichletHitIndex F ω=t := by
    rw [sourceDirichletHitIndex_eq_find F ω hex]
    exact (Nat.find_eq_iff hex).mpr hm
  simp [sourceDirichletExitPayoff,sourceDirichletExtend,hind,hm.1]

theorem sourceDirichletExitPayoff_initial (F : Set E) (g : F → ℝ) (ω : ℕ → E)
    (h : ω 0 ∈ F) : sourceDirichletExitPayoff F g ω = g ⟨ω 0,h⟩ := by
  apply sourceDirichletExitPayoff_of_firstHit F g ω 0
  exact (sourcePathFirstHit_eq_coe_iff F ω 0).mpr ⟨h,by omega⟩

theorem sourceDirichletExitPayoff_bounded (F : Set E) (hF : F.Finite) (g : F → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ω, ‖sourceDirichletExitPayoff F g ω‖ ≤ C := by
  obtain ⟨C,hC,hb⟩ := sourceDirichletExtend_bounded F hF g
  exact ⟨C,hC,fun ω => hb _⟩

/-- Before a first step outside F, deleting that first step leaves the actual
boundary payoff unchanged. This also covers paths that never hit F. -/
theorem sourceDirichletExitPayoff_shift (F : Set E) (g : F → ℝ) (ω : ℕ → E)
    (h0 : ω 0 ∉ F) :
    sourceDirichletExitPayoff F g ω =
      sourceDirichletExitPayoff F g (fun n => ω (n+1)) := by
  classical
  by_cases hex : ∃ n,ω n ∈ F
  · let t := Nat.find hex
    have ht : ω t ∈ F := Nat.find_spec hex
    have hp : 0 < t := Nat.pos_of_ne_zero (by intro hz; exact h0 (hz ▸ ht))
    have hfirst : sourcePathFirstHit F ω = (t : WithTop ℕ) := by
      apply (sourcePathFirstHit_eq_coe_iff F ω t).mpr
      exact ⟨ht,fun k hk => Nat.find_min hex hk⟩
    have htail : sourcePathFirstHit F (fun n => ω (n+1)) = ((t-1 : ℕ) : WithTop ℕ) := by
      apply (sourcePathFirstHit_eq_coe_iff F _ (t-1)).mpr
      constructor
      · simpa [Nat.sub_add_cancel (by omega : 1 ≤ t)] using ht
      · intro k hk
        exact Nat.find_min hex (by omega : k+1 < t)
    rw [sourceDirichletExitPayoff_of_firstHit F g ω t hfirst,
      sourceDirichletExitPayoff_of_firstHit F g _ (t-1) htail]
    congr 1
    apply Subtype.ext
    simp [Nat.sub_add_cancel (by omega : 1 ≤ t)]
  · rw [sourceDirichletExitPayoff_no_hit F g ω hex,
      sourceDirichletExitPayoff_no_hit F g _ (by
        rintro ⟨n,hn⟩; exact hex ⟨n+1,hn⟩)]

end ProSto.Markov
