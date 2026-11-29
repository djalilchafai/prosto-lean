import ProSto.Martingales.UpcrossingSourceTheorem
import ProSto.Martingales.ClosedMartingaleUniformIntegrability

/-! Source `cvmarenv`, ch-martingales.tex:2498–2590. These are exactly the
reverse-martingale assumptions from the source definition. Iteration of the
one-step conditional identity gives the closed representation, and reversal
of a finite horizon gives an ordinary martingale. -/
open MeasureTheory
namespace ProSto.Martingales

structure SourceReverseMartingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (G : ℕ → MeasurableSpace Ω) (X : ℕ → Ω → ℝ) (μ : Measure Ω) : Prop where
  decreasing : Antitone G
  le_ambient : ∀ n, G n ≤ mΩ
  measurable : ∀ n, StronglyMeasurable[G n] (X n)
  integrable : ∀ n, Integrable (X n) μ
  step : ∀ n, μ[X n | G (n+1)] =ᵐ[μ] X (n+1)

theorem SourceReverseMartingale.conditional_iterate
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → ℝ}
    (hX : SourceReverseMartingale G X μ) {i j : ℕ} (hij : i ≤ j) :
    μ[X i | G j] =ᵐ[μ] X j := by
  induction j, hij using Nat.le_induction with
  | base =>
    exact Filter.Eventually.of_forall (congrFun
      (condExp_of_stronglyMeasurable (hX.le_ambient i) (hX.measurable i) (hX.integrable i)))
  | succ j hij ih =>
    have hce : μ[μ[X i | G j] | G (j+1)] =ᵐ[μ] μ[X j | G (j+1)] :=
      condExp_congr_ae ih
    have ht := condExp_condExp_of_le (hX.decreasing (Nat.le_succ j)) (hX.le_ambient j) (f := X i) (μ := μ)
    exact ht.symm.trans (hce.trans (hX.step j))

theorem SourceReverseMartingale.closed
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → ℝ}
    (hX : SourceReverseMartingale G X μ) (n : ℕ) :
    μ[X 0 | G n] =ᵐ[μ] X n := hX.conditional_iterate (Nat.zero_le n)

theorem SourceReverseMartingale.uniformIntegrable
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → ℝ}
    (hX : SourceReverseMartingale G X μ) : UniformIntegrable X 1 μ :=
  (closedMartingale_uniformIntegrable_condExp μ G hX.le_ambient (X 0) (hX.integrable 0)).ae_eq hX.closed

def sourceReverseHorizonFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {G : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → ℝ} {μ : Measure Ω}
    (hX : SourceReverseMartingale G X μ) (K : ℕ) : Filtration ℕ mΩ where
  seq n := G (K-n)
  mono' _i _j hij := hX.decreasing (Nat.sub_le_sub_left hij K)
  le' n := hX.le_ambient (K-n)

theorem SourceReverseMartingale.finite_horizon
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → ℝ}
    (hX : SourceReverseMartingale G X μ) (K : ℕ) :
    Martingale (fun n => X (K-n)) (sourceReverseHorizonFiltration hX K) μ := by
  refine ⟨fun n => hX.measurable (K-n), ?_⟩
  intro i j hij
  exact hX.conditional_iterate (Nat.sub_le_sub_left hij K)

end ProSto.Martingales
