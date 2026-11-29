import ProSto.Brownian.RegbmFullSourceTheorem
import ProSto.Brownian.BrownianIndependentUnitBlocks

/-! Fixed shifts, the Hölder footnote and simultaneous critical regularity. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

private theorem holder_positive_constant_iff {T : Type*} [PseudoMetricSpace T]
    (f : T → ℝ) (I : Set T) (γ : ℝ≥0) :
    (∃ C : ℝ≥0, HolderOnWith C γ f I) ↔
      ∃ c : ℝ, 0 < c ∧ ∀ s ∈ I, ∀ t ∈ I, |f t-f s| ≤ c*(dist t s)^(γ : ℝ) := by
  constructor
  · rintro ⟨C,hC⟩
    refine ⟨(C : ℝ)+1,by positivity,?_⟩
    intro s hs t ht
    have h := hC.dist_le ht hs
    rw [Real.dist_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg _))
  · rintro ⟨c,hc,h⟩
    let C : ℝ≥0 := ⟨c,hc.le⟩
    refine ⟨C,?_⟩
    intro s hs t ht
    have hγ : 0 ≤ (γ : ℝ) := γ.property
    have hC : ENNReal.ofReal c = (C : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal (p := C)
    calc
      edist (f s) (f t) = ENNReal.ofReal |f s-f t| := by rw [edist_dist,Real.dist_eq]
      _ ≤ ENNReal.ofReal (c * dist s t ^ (γ : ℝ)) := ENNReal.ofReal_le_ofReal (h t ht s hs)
      _ = ENNReal.ofReal c * ENNReal.ofReal (dist s t ^ (γ : ℝ)) := ENNReal.ofReal_mul hc.le
      _ = (C : ℝ≥0∞) * (ENNReal.ofReal (dist s t))^(γ : ℝ) :=
        congrArg₂ (· * ·) hC (ENNReal.ofReal_rpow_of_nonneg (x := dist s t) dist_nonneg hγ).symm
      _ = _ := by rw [edist_dist]

/-- Literal positive-constant definition in the footnote, for an arbitrary
real set I and the restriction of f to it. -/
theorem source_holder_real_interval_iff (I : Set ℝ) (f : ℝ → ℝ) (γ : ℝ≥0) :
    (∃ C : ℝ≥0, HolderOnWith C γ f I) ↔
      ∃ c : ℝ, 0 < c ∧ ∀ s ∈ I, ∀ t ∈ I, |f t-f s| ≤ c*|t-s|^(γ : ℝ) := by
  simpa only [Real.dist_eq] using holder_positive_constant_iff f I γ

/-- For a prescribed shift the two complete increment processes have equal
path laws. The fixed-time almost-sure LIL follows on the given process space. -/
theorem source_shifted_lil_and_centered_law {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hm : ∀ t, Measurable (B t)) (hi : HasIndepIncrements B P)
    (hl : ∀ s t : ℝ≥0, s ≤ t → HasLaw (fun ω => B t ω-B s ω) (gaussianReal 0 (t-s)) P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω)) (s : ℝ≥0) :
    P.map (fun ω t => B (s+t) ω-B s ω) = P.map (fun ω t => B t ω-B 0 ω) ∧
    ∀ᵐ ω ∂P,
      liminf (fun t => (((B (s+t) ω-B s ω)/lliSmallTimeScale t : ℝ) : EReal)) (𝓝[>] 0) = -1 ∧
      limsup (fun t => (((B (s+t) ω-B s ω)/lliSmallTimeScale t : ℝ) : EReal)) (𝓝[>] 0) = 1 := by
  have hC := lli_center_isBrownian hi hl hc
  have hS : IsBrownianReal (fun t ω => B (s+t) ω-B s ω) P := by
    convert hC.shift s using 1
    funext t ω
    ring
  have hmS (t) : Measurable (fun ω => B (s+t) ω-B s ω) := (hm _).sub (hm _)
  exact ⟨brownian_preBrownian_path_law_eq P _ _ hS.toIsPreBrownianReal hC.toIsPreBrownianReal
    hmS (fun t => (hm t).sub (hm 0)),lli_small_time_standard P _ hS hmS⟩

/-- On one event, every nontrivial interval fails the exact positive-constant
criterion in the source footnote, with any combination of open endpoints. -/
theorem source_no_half_holder_all_intervals {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hm : ∀ t, Measurable (B t)) (hi : HasIndepIncrements B P)
    (hl : ∀ s t : ℝ≥0, s ≤ t → HasLaw (fun ω => B t ω-B s ω) (gaussianReal 0 (t-s)) P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω)) :
    ∀ᵐ ω ∂P, ∀ I : Set ℝ≥0, I.OrdConnected → (∃ a ∈ I, ∃ b ∈ I, a < b) →
      ¬∃ c : ℝ, 0 < c ∧ ∀ s ∈ I, ∀ t ∈ I, |B t ω-B s ω| ≤ c*Real.sqrt |(t:ℝ)-(s:ℝ)| := by
  filter_upwards [regbm_no_half_holder_any_interval P B hm hi hl hc] with ω hw
  rintro I hI hn ⟨c,hc',hh⟩
  obtain ⟨C,hC⟩ := (holder_positive_constant_iff (fun t => B t ω) I (1/2)).mpr
    ⟨c,hc',by simpa only [NNReal.dist_eq,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat,
      ← Real.sqrt_eq_rpow] using hh⟩
  exact hw I hI hn C hC

end ProSto.Brownian
