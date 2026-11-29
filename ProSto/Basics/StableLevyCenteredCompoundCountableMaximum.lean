import ProSto.Basics.StableLevyCenteredCompoundFiniteMaximum

/-! The actual L2 maximum bound on any countable collection of bounded
times, derived by increasing finite observation sets and monotone convergence. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace ProSto.Basics

def stableLevyCenteredCompoundCountableMaximum (μ : Measure ℝ) (rate : ℝ)
    (u : ℕ → ℝ≥0) (ω : StableLevyCompoundPathSample) : ℝ≥0∞ :=
  ⨆ i : ℕ,ENNReal.ofReal ((stableLevyCenteredCompoundPath μ rate ω (u i))^2)

theorem stableLevyCenteredCompoundFiniteMaximum_measurable (μ : Measure ℝ) (rate : ℝ)
    (u : ℕ → ℝ≥0) (I : Finset ℕ) : Measurable (stableLevyCenteredCompoundFiniteMaximum μ rate u I) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact measurable_const
  | @insert i I hi ih =>
    have hm := ENNReal.measurable_ofReal.comp ((stableLevyCenteredCompoundPath_measurable μ rate (u i)).pow_const 2)
    have he : stableLevyCenteredCompoundFiniteMaximum μ rate u (insert i I) =
        (fun ω => ENNReal.ofReal ((stableLevyCenteredCompoundPath μ rate ω (u i))^2)) ⊔
          stableLevyCenteredCompoundFiniteMaximum μ rate u I := by
      funext ω
      exact Finset.sup_insert
    rw [he]
    exact hm.sup ih

theorem stableLevyCenteredCompoundCountableMaximum_measurable (μ : Measure ℝ) (rate : ℝ)
    (u : ℕ → ℝ≥0) : Measurable (stableLevyCenteredCompoundCountableMaximum μ rate u) :=
  Measurable.iSup (fun i => ENNReal.measurable_ofReal.comp ((stableLevyCenteredCompoundPath_measurable μ rate (u i)).pow_const 2))

theorem stableLevyCenteredCompound_countable_maximum_lintegral (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (rate : ℝ) (hr : 0 < rate) (b : ℝ≥0) (hb : ∀ᵐ x : ℝ ∂μ, |x| ≤ (b : ℝ))
    (T : ℝ≥0) (u : ℕ → ℝ≥0) (hT : ∀ i,u i ≤ T) :
    (∫⁻ ω,stableLevyCenteredCompoundCountableMaximum μ rate u ω ∂stableLevyCompoundPathInput μ rate) ≤
      ENNReal.ofReal (4*rate*(T : ℝ)*(∫ x : ℝ,x^2 ∂μ)) := by
  let F : ℕ → StableLevyCompoundPathSample → ℝ≥0∞ := fun n => stableLevyCenteredCompoundFiniteMaximum μ rate u (Finset.range n)
  have he : stableLevyCenteredCompoundCountableMaximum μ rate u = fun ω => ⨆ n,F n ω := by
    funext ω
    apply le_antisymm
    · apply iSup_le
      intro i
      exact le_iSup_of_le (i+1) (Finset.le_sup (f := fun j => ENNReal.ofReal ((stableLevyCenteredCompoundPath μ rate ω (u j))^2))
        (Finset.mem_range.mpr (Nat.lt_succ_self i)))
    · apply iSup_le
      intro n
      exact Finset.sup_le (fun j _ => le_iSup (fun j => ENNReal.ofReal ((stableLevyCenteredCompoundPath μ rate ω (u j))^2)) j)
  rw [he,lintegral_iSup (fun n => stableLevyCenteredCompoundFiniteMaximum_measurable μ rate u (Finset.range n))
    (fun i j hij ω => by
      change (Finset.range i).sup (fun l => ENNReal.ofReal ((stableLevyCenteredCompoundPath μ rate ω (u l))^2)) ≤
        (Finset.range j).sup (fun l => ENNReal.ofReal ((stableLevyCenteredCompoundPath μ rate ω (u l))^2))
      exact Finset.sup_le (fun l hl => Finset.le_sup (f := fun l => ENNReal.ofReal ((stableLevyCenteredCompoundPath μ rate ω (u l))^2)) ((Finset.range_mono hij) hl)))]
  apply iSup_le
  intro n
  exact stableLevyCenteredCompound_finite_maximum_lintegral μ rate hr b hb T u (Finset.range n) (fun i _ => hT i)

end ProSto.Basics
