import ProSto.Martingales.SimpleWalkIncrementFiltration

/-!
# Assemble the source martingale representation over the whole process

Source: `ch-martingales.tex:martrepr`. The same predictable process H works
at every time. Sign support is almost sure; the original iid increment law
will supply centering and mutual independence. No auxiliary branch moment,
conditional-mean identity or predictable representation is assumed.
-/
open MeasureTheory ProbabilityTheory
noncomputable section
namespace ProSto.Martingales

theorem simpleWalk_incrementFiltration_representation
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : ℕ → Ω → ℝ) (hZ : ∀ n, Measurable (Z n))
    (hind : iIndepFun Z μ)
    (hsign : ∀ n, ∀ᵐ ω ∂μ, Z n ω = -1 ∨ Z n ω = 1)
    (hmean : ∀ n, ∫ ω, Z n ω ∂μ = 0)
    (M : ℕ → Ω → ℝ) (hM : Martingale M (simpleWalkIncrementFiltration Z hZ) μ) :
    ∃ (H : ℕ → Ω → ℝ) (c : ℝ),
      H 0 = 0 ∧
      (∀ n, StronglyMeasurable[simpleWalkIncrementFiltration Z hZ n] (H (n + 1))) ∧
      (∀ ω, M 0 ω = c) ∧
      (∀ n, (fun ω => M n ω - M 0 ω) =ᵐ[μ]
        fun ω => ∑ k ∈ Finset.range n, H (k + 1) ω * Z k ω) := by
  classical
  have hmPair (n : ℕ) : Measurable[
      (inferInstance : MeasurableSpace ((Fin n → ℝ) × ℝ)).comap
        (fun ω => (simpleWalkIncrementHistory Z n ω, Z n ω))] (M (n + 1)) := by
    rw [← simpleWalkIncrementFiltration_succ Z hZ n]
    exact (hM.stronglyMeasurable (n + 1)).measurable
  have hone (n : ℕ) : ∃ Hn : Ω → ℝ,
      StronglyMeasurable[simpleWalkIncrementFiltration Z hZ n] Hn ∧
      (fun ω => M (n + 1) ω - M n ω) =ᵐ[μ] fun ω => Hn ω * Z n ω := by
    have hpast : Measurable (simpleWalkIncrementHistory Z n) :=
      measurable_pi_iff.mpr (fun i => hZ i.val)
    have hs : ∀ᵐ ω ∂μ, ∀ i : Fin n,
        simpleWalkIncrementHistory Z n ω i = -1 ∨
          simpleWalkIncrementHistory Z n ω i = 1 := by
      filter_upwards [ae_all_iff.mpr hsign] with ω hω
      exact fun i => hω i.val
    exact ⟨_, simpleWalk_ae_one_step_representation μ (simpleWalkIncrementHistory Z n)
      (Z n) (M (n + 1)) (M n) hpast (hmPair n) hs (hsign n) (hZ n) (hmean n)
      (simpleWalkIncrement_independent_past μ Z hZ hind n)
      (hM.condExp_ae_eq (Nat.le_succ n)) (hM.integrable (n + 1))⟩
  choose Hnext hHp hinc using hone
  let H : ℕ → Ω → ℝ := fun n => n.casesOn 0 Hnext
  have hm0 : Measurable[
      (borel (Fin 0 → ℝ)).comap (simpleWalkIncrementHistory Z 0)] (M 0) :=
    (hM.stronglyMeasurable 0).measurable
  obtain ⟨f, _, hfac⟩ := Measurable.exists_eq_measurable_comp
    (mY := borel (Fin 0 → ℝ)) (f := simpleWalkIncrementHistory Z 0) hm0
  let c : ℝ := f (fun i => Fin.elim0 i)
  have hconst (ω : Ω) : M 0 ω = c := by
    have h := congrFun hfac ω
    have he : simpleWalkIncrementHistory Z 0 ω = (fun i => Fin.elim0 i) := by
      funext i
      exact Fin.elim0 i
    simpa only [Function.comp_def, he] using h
  refine ⟨H, c, rfl, hHp, hconst, ?_⟩
  intro n
  induction n with
  | zero => exact Filter.Eventually.of_forall (fun ω => by simp)
  | succ n ih =>
    filter_upwards [ih, hinc n] with ω hi hn
    change M n ω - M 0 ω = ∑ k ∈ Finset.range n, H (k + 1) ω * Z k ω at hi
    change M (n + 1) ω - M n ω = H (n + 1) ω * Z n ω at hn
    rw [Finset.sum_range_succ]
    linarith

end ProSto.Martingales
