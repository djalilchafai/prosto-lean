import ProSto.Brownian.SourceLevyLocalBracketCharacterization
import ProSto.Martingales.ContinuousLocalOriginalActualQVIntrinsicReverse

/-! Lévy's criterion stated with arbitrary original versions of the brackets.
Polarization gives ⟨X,Y⟩ = (⟨X+Y⟩−⟨X⟩−⟨Y⟩)/2. -/
open MeasureTheory ProbabilityTheory Set Filter ProSto.Martingales
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}

private theorem replace_clock {M A C : ℝ≥0 → Ω → ℝ}
    (hA : IsSourceContinuousBracket F P M A) (hC : StronglyAdapted F C)
    (he : ∀ᵐ ω ∂P, ∀ t, A t ω=C t ω) : IsSourceContinuousBracket F P M C := by
  apply continuousLocal_original_actualQV_intrinsic P F M C hA.local_martingale
  exact continuousLocal_quadraticVariation_of_indistinguishable
    (continuousLocal_intrinsicBracket_actualQV P F M A hA) hC (ae_of_all _ fun _ _ => rfl) he

theorem levy_filtered_brownian_iff_predictable_bracket_matrix :
    IsSourceFilteredBrownianFromStart d P F B ↔
    ∃ (A : Fin d → ℝ≥0 → Ω → ℝ) (C : Fin d → Fin d → ℝ≥0 → Ω → ℝ),
      (∀ i, IsSourceContinuousBracket F P (fun t ω => B t ω i) (A i)) ∧
      (∀ i j, IsSourceContinuousBracket F P (fun t ω => B t ω i+B t ω j) (C i j)) ∧
      (∀ᵐ ω ∂P, ∀ i t, A i t ω=(t:ℝ)) ∧
      ∀ᵐ ω ∂P, ∀ i j t, (C i j t ω-A i t ω-A j t ω)/2 = (t:ℝ)*(if i=j then 1 else 0) := by
  rw [levy_filtered_brownian_iff_local_coordinate_brackets]
  constructor
  · rintro ⟨hd,hs⟩
    refine ⟨_,_,hd,hs,ae_of_all _ (fun _ _ _ => rfl),ae_of_all _ (fun _ i j t => ?_)⟩
    ring
  · rintro ⟨A,C,hA,hC,heA,heC⟩
    constructor
    · intro i
      exact replace_clock (hA i) (fun _ => stronglyMeasurable_const) (heA.mono fun _ h t => h i t)
    · intro i j
      apply replace_clock (hC i j) (fun _ => stronglyMeasurable_const)
      filter_upwards [heA,heC] with ω hd hc t
      have he := hc i j t
      rw [hd i t,hd j t] at he
      linarith

end ProSto.Brownian
