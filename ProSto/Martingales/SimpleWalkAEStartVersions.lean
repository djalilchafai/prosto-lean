import ProSto.Martingales.SimpleWalkFullSourceTheorem

/-! Raw natural-filtration versions for an AE-zero-start walk. The
centered walk Y=X−X₀ has exactly zero start and the same actual increments.
Its raw natural filtration is only included in that of X. Finite-history
factorization, not equality of raw filtrations, supplies adapted versions. -/
open MeasureTheory ProbabilityTheory Filter
noncomputable section
namespace ProSto.Martingales
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

def simpleWalkAEStartCentered (X : ℕ → Ω → ℝ) : ℕ → Ω → ℝ := fun n ω => X n ω-X 0 ω

theorem simpleWalkAEStartCentered_measurable (X : ℕ → Ω → ℝ) (hm : ∀ n,Measurable (X n)) (n : ℕ) :
    Measurable (simpleWalkAEStartCentered X n) := (hm n).sub (hm 0)

theorem simpleWalkAEStart_filtration_le (X : ℕ → Ω → ℝ) (hm : ∀ n,Measurable (X n)) (n : ℕ) :
    Filtration.natural (simpleWalkAEStartCentered X) (fun k => (simpleWalkAEStartCentered_measurable X hm k).stronglyMeasurable) n ≤
      Filtration.natural X (fun k => (hm k).stronglyMeasurable) n := by
  change (⨆ j ≤ n,MeasurableSpace.comap (simpleWalkAEStartCentered X j) inferInstance) ≤ _
  apply iSup₂_le
  intro j hj
  have hcoord (k : ℕ) (hk : k≤n) : Measurable[Filtration.natural X (fun k => (hm k).stronglyMeasurable) n] (X k) :=
    (comap_measurable (X k)).mono (le_iSup_of_le k (le_iSup_of_le hk le_rfl)) le_rfl
  exact ((hcoord j hj).sub (hcoord 0 (Nat.zero_le n))).comap_le

theorem simpleWalkAEStart_adapted_version (μ : Measure Ω) (X : ℕ → Ω → ℝ)
    (hm : ∀ n,Measurable (X n)) (hzero : X 0 =ᵐ[μ] 0)
    (M : ℕ → Ω → ℝ)
    (hM : StronglyAdapted (Filtration.natural X (fun k => (hm k).stronglyMeasurable)) M) :
    ∃ J : ℕ → Ω → ℝ,
      StronglyAdapted (Filtration.natural (simpleWalkAEStartCentered X)
        (fun k => (simpleWalkAEStartCentered_measurable X hm k).stronglyMeasurable)) J ∧
      ∀ n,J n =ᵐ[μ] M n := by
  have hfactor (n : ℕ) : ∃ f : (Set.Iic n → ℝ) → ℝ,Measurable f ∧
      M n=f ∘ (fun ω (k : Set.Iic n) => X k ω) := by
    have hh := (hM n).measurable
    rw [Filtration.natural_eq_comap] at hh
    exact Measurable.exists_eq_measurable_comp hh
  choose f hf he using hfactor
  let J : ℕ → Ω → ℝ := fun n ω => f n (fun k : Set.Iic n => simpleWalkAEStartCentered X k ω)
  refine ⟨J,?_,?_⟩
  · intro n
    apply (hf n).comp ?_ |>.stronglyMeasurable
    rw [Filtration.natural_eq_comap]
    exact comap_measurable _
  · intro n
    filter_upwards [hzero] with ω hz
    change X 0 ω=0 at hz
    rw [he n]
    simp only [J,Function.comp_apply,simpleWalkAEStartCentered,hz,sub_zero]

end ProSto.Martingales
