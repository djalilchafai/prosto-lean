import ProSto.Brownian.BmFourierLaplaceStrictGridBridge
import ProSto.Brownian.BmFourierLaplaceFiniteIncrementEquivalence
import ProSto.Brownian.BmFourierLaplaceMartingaleForward
import ProSto.Brownian.BmFourierLaplaceFourierMartingaleReverse
import ProSto.Brownian.BmFourierLaplaceLaplaceMartingaleReverse
import ProSto.Brownian.BmFourierLaplaceConditionalFourierLaw
import ProSto.Brownian.BmFourierLaplaceConditionalLaplaceLaw
import Mathlib.Tactic.TFAE

/-! All five original clauses of bmfourierlaplace, for a measurable,
zero-start, AE continuous finite-dimensional process and its natural filtration. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

def sourceBrownianFiniteIncrementCondition {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (B : ℝ≥0 → Ω → Fin d → ℝ) : Prop :=
  (∀ n : ℕ, ∀ u : Fin (n+1) → ℝ≥0, u 0=0 → StrictMono u →
    iIndepFun (fun i : Fin n => fun ω => B (u i.succ) ω-B (u i.castSucc) ω) P) ∧
  (∀ s t : ℝ≥0, s ≤ t →
    HasLaw (fun ω => B t ω-B s ω) (sourceBrownianGaussian d (t-s)) P) ∧
  (∀ n : ℕ, ∀ u : Fin n → ℝ≥0,
    IndepFun (B 0) (fun ω i => B (u i) ω-B 0 ω) P)

def sourceBrownianPastIncrementCondition {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → Fin d → ℝ) : Prop :=
  ∀ s t : ℝ≥0, s < t →
    HasLaw (fun ω => B t ω-B s ω) (sourceBrownianGaussian d (t-s)) P ∧
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (F s) P

def sourceBrownianConditionalFourierCondition {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → Fin d → ℝ) : Prop :=
  ∀ s t : ℝ≥0, s < t → ∀ freq : Fin d → ℝ,
    P[(fun ω => Complex.exp ((sourceBrownianDot freq (B t ω-B s ω) : ℂ)*Complex.I)) | F s] =ᵐ[P]
      fun _ => Complex.exp (-((((t : ℝ)-(s : ℝ))*sourceBrownianFrequencySquare freq/2 : ℝ) : ℂ))

theorem bmfourierlaplace_full_source_theorem
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → Fin d → ℝ)
    (hm : ∀ t, Measurable (B t)) (h0 : ∀ᵐ ω ∂P, B 0 ω=0)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω)) :
    let F := Filtration.natural B (fun r => (hm r).stronglyMeasurable)
    List.TFAE [sourceBrownianFiniteIncrementCondition P B,
      sourceBrownianPastIncrementCondition P F B,
      sourceBrownianConditionalFourierCondition P F B,
      ∀ freq : Fin d → ℝ, Martingale (sourceBrownianFourierExponential B freq) F P,
      ∀ freq : Fin d → ℝ, Martingale (sourceBrownianLaplaceExponential B freq) F P] := by
  let F := Filtration.natural B (fun r => (hm r).stronglyMeasurable)
  have ha (r : ℝ≥0) : Measurable[F r] (B r) :=
    (Filtration.stronglyAdapted_natural (fun r => (hm r).stronglyMeasurable) r).measurable
  have hdata (h : sourceBrownianPastIncrementCondition P F B) :
      IsSourceFilteredBrownianFromStart d P F B :=
    ⟨ha, hc, fun s t hst => (h s t hst).1, fun s t hst => (h s t hst).2⟩
  have h32 : sourceBrownianConditionalFourierCondition P F B → sourceBrownianPastIncrementCondition P F B := by
    intro h s t hst
    apply source_conditional_fourier_law_independent P (F s) (F.le s)
      (fun ω => B t ω-B s ω) ((hm t).sub (hm s)) (t-s)
    intro freq
    simpa only [NNReal.coe_sub hst.le] using h s t hst freq
  tfae_have 1 → 2 := by
    intro h
    have hi := source_strict_zero_grids_hasIndepIncrements P B hm hc h.1
    have hd := sourceBrownian_natural_from_finite hm h0 hc hi h.2.1
    exact fun s t hst => ⟨hd.increment_law s t hst, hd.increment_indep s t hst⟩
  tfae_have 2 → 1 := by
    intro h
    refine ⟨fun n u _ hu => sourceBrownian_filtered_hasIndepIncrements (hdata h) n u hu.monotone,
      (hdata h).increment_law_le, ?_⟩
    intro n u
    have hh : IndepFun (fun _ : Ω => (0 : Fin d → ℝ)) (fun ω i => B (u i) ω-B 0 ω) P :=
      indepFun_const_left 0 _
    have he : (fun _ : Ω => (0 : Fin d → ℝ)) =ᵐ[P] B 0 := by
      filter_upwards [h0] with ω hω
      exact hω.symm
    exact hh.congr he Filter.EventuallyEq.rfl
  tfae_have 2 → 3 := by
    intro h s t hst freq
    simpa only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_ofNat]
      using sourceBrownian_conditional_fourier (hdata h) s t hst.le freq
  tfae_have 3 → 2 := h32
  tfae_have 2 → 4 := by
    intro h freq
    exact sourceBrownian_fourier_exponential_martingale (hdata h) freq
  tfae_have 4 → 3 := by
    intro h s t hst freq
    exact source_fourier_martingale_conditional P F B ha freq (h freq) s t hst.le
  tfae_have 2 → 5 := by
    intro h freq
    exact sourceBrownian_laplace_exponential_martingale (hdata h) h0 freq
  tfae_have 5 → 2 := by
    intro h s t hst
    have hr (freq : Fin d → ℝ) := source_laplace_martingale_conditional P F B ha h freq s t hst.le
    apply source_conditional_laplace_law_independent P (F s) (F.le s)
      (fun ω => B t ω-B s ω) ((hm t).sub (hm s)) (t-s) (fun freq => (hr freq).1)
    intro freq
    simpa only [NNReal.coe_sub hst.le] using (hr freq).2
  tfae_finish

end ProSto.Brownian
