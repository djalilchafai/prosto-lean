import ProSto.Markov.DirichletSourcePathControl
import ProSto.Martingales.DoobStoppingFullSourceTheorem

/-! Source dirich uniqueness: generator cancellation is required only on the
full-measure set derived from the primitive chain, not on all paths. Stop
the actual generator martingale at the original WithTop time and pass by DCT. -/
open MeasureTheory Filter ProSto.Martingales
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Markov

/-- The source first entrance is stopping for the actual natural filtration. -/
theorem sourceMarkovProcess_firstHit_stopping
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]
    (S : SourceMarkovProcess Ω E) (F : Set E) :
    IsStoppingTime (sourceMarkovProcessFiltration S) (fun ω=>sourcePathFirstHit F (S.trajectory ω)) := by
  intro n
  have he : {ω | sourcePathFirstHit F (S.trajectory ω) ≤ (n : WithTop ℕ)} =
      ⋃ j : Fin (n+1), {ω | S.trajectory ω j.val∈F} := by
    ext ω
    simp only [Set.mem_iUnion,Set.mem_ofPred_eq]
    rw [← not_lt,sourcePathFirstHit_survival,not_not]
    constructor
    · rintro ⟨j,hj,hF⟩
      exact ⟨⟨j,by omega⟩,hF⟩
    · rintro ⟨j,hF⟩
      exact ⟨j.val,by omega,hF⟩
  have hm : MeasurableSet[sourceMarkovProcessFiltration S n]
      (⋃ j : Fin (n+1), {ω | S.trajectory ω j.val∈F}) := by
    apply MeasurableSet.iUnion
    intro j
    exact (sourceMarkovProcessFiltration S).mono (by omega : j.val≤n) _
      ((Set.to_countable F).measurableSet.preimage (sourceMarkovProcess_coordinate_adapted S j.val))
  convert hm using 1

/-- Pointwise finite-prefix cancellation is transported only on the derived
AE set of harmonic-before-exit paths. -/
theorem sourceStoppedGenerator_cancel_ae
    {Ω E : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ→Ω→E) (f Pf : E→ℝ) (T : Ω→WithTop ℕ)
    (hh : ∀ᵐ ω ∂μ, ∀ (k : ℕ), (k : WithTop ℕ)<T ω → Pf (X k ω)=f (X k ω)) :
    ∀ n, stoppedProcess (markovGeneratorCompensated X f Pf) T n =ᵐ[μ]
      fun ω=>stoppedProcess (fun k ω=>f (X k ω)) T n ω-f (X 0 ω) := by
  intro n
  filter_upwards [hh] with ω hω
  cases ht : T ω with
  | top =>
    rw [stoppedProcess_eq_of_le (by simp [ht]),stoppedProcess_eq_of_le (by simp [ht])]
    have hs : (∑ k∈Finset.range n,markovGenerator f Pf (X k ω))=0 := by
      apply Finset.sum_eq_zero
      intro k hk
      simp [markovGenerator,hω k (by simp [ht])]
    simp [markovGeneratorCompensated,hs]
  | coe t =>
    rw [sourceStoppedProcess_of_finite_value (markovGeneratorCompensated X f Pf) T n ω t ht,
      sourceStoppedProcess_of_finite_value (fun k ω=>f (X k ω)) T n ω t ht]
    change markovGeneratorCompensated X f Pf (min n t) ω=f (X (min n t) ω)-f (X 0 ω)
    have hs : (∑ k∈Finset.range (min n t),markovGenerator f Pf (X k ω))=0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hk' : k<t := (Finset.mem_range.mp hk).trans_le (Nat.min_le_right n t)
      simp [markovGenerator,hω k (by simpa [ht] using hk')]
    simp [markovGeneratorCompensated,hs]

/-- The actual stopped value at an AE-finite time has the harmonic initial
expectation. No globally finite modification is asserted to be stopping. -/
theorem source_kakutani_exit_expectation_ae
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ→Ω→E) (f Pf : E→ℝ)
    (T : Ω→WithTop ℕ) (hT : IsStoppingTime ℱ T)
    (hM : Martingale (markovGeneratorCompensated X f Pf) ℱ μ)
    (hinit : Integrable (fun ω=>f (X 0 ω)) μ)
    (hh : ∀ᵐ ω ∂μ, ∀ (k : ℕ), (k : WithTop ℕ)<T ω → Pf (X k ω)=f (X k ω))
    (hfinite : ∀ᵐ ω ∂μ,T ω≠⊤) (C : ℝ) (hbound : ∀ x, ‖f x‖≤C) :
    Integrable (stoppedValue (fun n ω=>f (X n ω)) T) μ ∧
      (∫ ω,stoppedValue (fun n ω=>f (X n ω)) T ω ∂μ)=∫ ω,f (X 0 ω) ∂μ := by
  let Y := fun n ω=>f (X n ω)
  let M := markovGeneratorCompensated X f Pf
  have hstop := (doobStopping_full_source_theorem μ ℱ M T hT).1 hM
  have hcancel := sourceStoppedGenerator_cancel_ae μ X f Pf T hh
  have hinitM : M 0=0 := by funext ω; simp [M,markovGeneratorCompensated]
  have hsi (n : ℕ) : Integrable (stoppedProcess Y T n) μ := by
    have he : (fun ω=>stoppedProcess M T n ω+f (X 0 ω)) =ᵐ[μ] stoppedProcess Y T n := by
      filter_upwards [hcancel n] with ω hω
      dsimp [M,Y] at *
      linarith
    exact ((hstop.1.integrable n).add hinit).congr he
  have hse (n : ℕ) : (∫ ω,stoppedProcess Y T n ω ∂μ)=∫ ω,f (X 0 ω) ∂μ := by
    have he := (hstop.2.1 n).2
    rw [hinitM] at he
    simp only [Pi.zero_apply,integral_zero] at he
    have hce := integral_congr_ae (hcancel n)
    rw [integral_sub (hsi n) hinit] at hce
    change (∫ ω,stoppedProcess M T n ω ∂μ)=_ at hce
    linarith
  have hb (n : ℕ) : ∀ᵐ ω ∂μ, ‖stoppedProcess Y T n ω‖≤C := by
    exact ae_of_all μ fun ω=>hbound _
  obtain ⟨hi,hl⟩ := source_stopping_dominated_limit μ Y T hfinite
    (fun n=>(hsi n).aestronglyMeasurable) (fun _=>C) (integrable_const C) hb
  refine ⟨hi,?_⟩
  apply tendsto_nhds_unique hl
  simpa only [hse] using (tendsto_const_nhds : Tendsto (fun _ : ℕ=>∫ ω,f (X 0 ω) ∂μ)
    atTop (𝓝 (∫ ω,f (X 0 ω) ∂μ)))

end ProSto.Markov
