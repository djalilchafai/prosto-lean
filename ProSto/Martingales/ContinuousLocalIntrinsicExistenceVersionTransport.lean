import ProSto.Martingales.ContinuousLocalOriginalProgressiveVersion

/-! Intrinsic bracket existence is invariant under simultaneous AE versions
of actual source-local processes when the clock is allowed its proper AE
representative. The new clock's null-branch values are explicitly constructed;
no stopped measurability is inferred from AE equality. This proves an exact
reduction to the derived original progressive version, not bracket existence. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

 theorem continuousLocal_intrinsic_exists_of_indistinguishable {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
    (M N C : ℝ≥0 → Ω → ℝ) (hM : IsSourceContinuousLocalMartingale F P M)
    (hC : IsSourceContinuousBracket F P N C)
    (he : ∀ᵐ ω ∂P, ∀ t, M t ω=N t ω) :
    ∃ A : ℝ≥0 → Ω → ℝ, IsSourceContinuousBracket F P M A ∧
      ∀ᵐ ω ∂P, ∀ t, A t ω=C t ω := by
  let A : ℝ≥0 → Ω → ℝ := fun t ω =>
    (M t ω-M 0 ω)^2-(N t ω-N 0 ω)^2+C t ω
  have ha : StronglyAdapted F A := by
    intro t
    exact (((hM.1 t).sub ((hM.1 0).mono (F.mono bot_le))).pow 2).sub
      (((hC.local_martingale.1 t).sub ((hC.local_martingale.1 0).mono (F.mono bot_le))).pow 2) |>.add (hC.adapted t)
  have heA : ∀ᵐ ω ∂P, ∀ t, A t ω=C t ω := by
    filter_upwards [he] with ω hω
    intro t
    simp [A,hω t,hω 0]
  refine ⟨A,⟨hM,ha,?_,?_,?_,?_⟩,heA⟩
  · filter_upwards [hC.continuous_ae,heA] with ω hc hω
    exact hc.congr (fun t => (hω t).symm)
  · exact hC.zero_ae.and heA |>.mono (fun ω hω => (hω.2 0).trans hω.1)
  · filter_upwards [hC.monotone_ae,heA] with ω hm hω
    intro s t hst
    change A s ω ≤ A t ω
    rw [hω s,hω t]
    exact hm hst
  · have hcomp : (fun t ω => (M t ω-M 0 ω)^2-A t ω)=
        (fun t ω => (N t ω-N 0 ω)^2-C t ω) := by
      funext t ω
      dsimp [A]
      ring
    rw [hcomp]
    exact hC.compensated_local

 theorem continuousLocal_intrinsic_existence_iff_of_indistinguishable {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
    (M N : ℝ≥0 → Ω → ℝ) (hM : IsSourceContinuousLocalMartingale F P M)
    (hN : IsSourceContinuousLocalMartingale F P N)
    (he : ∀ᵐ ω ∂P, ∀ t, M t ω=N t ω) :
    (∃ A, IsSourceContinuousBracket F P M A) ↔ ∃ C, IsSourceContinuousBracket F P N C := by
  constructor
  · rintro ⟨A,hA⟩
    obtain ⟨C,hC,_⟩ := continuousLocal_intrinsic_exists_of_indistinguishable N M A hN hA
      (he.mono (fun ω hω t => (hω t).symm))
    exact ⟨C,hC⟩
  · rintro ⟨C,hC⟩
    obtain ⟨A,hA,_⟩ := continuousLocal_intrinsic_exists_of_indistinguishable M N C hM hC he
    exact ⟨A,hA⟩

 theorem continuousLocal_progressive_intrinsic_existence_iff {Ω : Type*}
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) (F : Filtration ℝ≥0 mΩ)
    (M : ℝ≥0 → Ω → ℝ) (hM : IsSourceContinuousLocalMartingale F P M) :
    (∃ A, IsSourceContinuousBracket F P M A) ↔
      ∃ C, IsSourceContinuousBracket F P (continuousLocal_originalProgressiveVersion M) C := by
  have hv := continuousLocal_original_progressive_source_version P F M hM
  exact continuousLocal_intrinsic_existence_iff_of_indistinguishable M _ hM hv.2.1 hv.2.2.1

end
end ProSto.Martingales
