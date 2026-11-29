import ProSto.Brownian.BrownianNowhereDifferentiableDerivative

/-! English D28atomic1 (ch-brownien-en.tex1764–1770), and the French
mathematical archive ch-brownien.tex1793–1795: scalar Brownian paths are almost
surely nowhere differentiable on R+. This does not infer differentiability
failure at random points from fixed-time LIL, or from failure of half-Hölder
regularity on intervals. The common event is proved by three-increment grids.
The literal source specifies Brownian motion ON R: no d=0 vector assertion is
made. No initial law, independence of the initial value, or moment is needed.
At zero we exclude the finite right derivative; at positive times we also
state the usual two-sided real differentiability exclusion. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem brownianNowhere_right_lipschitz_add_constant_iff
    (f : ℝ≥0 → ℝ) (a : ℝ) (s : ℝ≥0) :
    BrownianNowhereRightLipschitzAt (fun t => f t+a) s ↔
      BrownianNowhereRightLipschitzAt f s := by
  simp only [BrownianNowhereRightLipschitzAt,add_sub_add_right_eq_sub]

/-- One common event, before all times. The measurable/continuous premises
are the original source Brownian model; the stronger grid theorem only uses
the derived independent Gaussian increment ingredients. -/
theorem brownian_nowhere_differentiable_full_source_theorem
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (_hm : ∀ t, Measurable (B t))
    (hi : HasIndepIncrements B P)
    (hl : ∀ s t : ℝ≥0, s≤t → HasLaw (fun ω => B t ω-B s ω) (gaussianReal 0 (t-s)) P)
    (_hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω)) :
    ∀ᵐ ω ∂P,
      (∀ s : ℝ≥0, ¬BrownianNowhereRightLipschitzAt (fun t => B t ω) s) ∧
      (∀ s : ℝ≥0, ¬DifferentiableWithinAt ℝ
        (brownianNowhereRealExtension (fun t => B t ω)) (Ici 0) (s : ℝ)) ∧
      (¬DifferentiableWithinAt ℝ (brownianNowhereRealExtension (fun t => B t ω)) (Ici 0) 0) ∧
      (∀ s : ℝ≥0, 0<s → ¬DifferentiableAt ℝ
        (brownianNowhereRealExtension (fun t => B t ω)) (s : ℝ)) := by
  filter_upwards [brownianNowhere_no_right_lipschitz_all_times P B hi hl,
    brownian_nowhere_differentiable_simultaneously P B hi hl] with ω hω hd
  exact ⟨hω,hd,hd 0,fun s _ hs => hd s hs.differentiableWithinAt⟩

/-- Arbitrary, even anticipating, initial values cancel path by path. -/
theorem brownian_nowhere_differentiable_add_arbitrary_start
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (hi : HasIndepIncrements B P)
    (hl : ∀ s t : ℝ≥0, s≤t → HasLaw (fun ω => B t ω-B s ω) (gaussianReal 0 (t-s)) P)
    (A : Ω → ℝ) :
    ∀ᵐ ω ∂P, ∀ s : ℝ≥0, ¬DifferentiableWithinAt ℝ
      (brownianNowhereRealExtension (fun t => B t ω+A ω)) (Ici 0) (s : ℝ) := by
  filter_upwards [brownianNowhere_no_right_lipschitz_all_times P B hi hl] with ω hω
  intro s hs
  exact hω s ((brownianNowhere_right_lipschitz_add_constant_iff _ _ s).mp
    (brownianNowhere_differentiable_implies_right_lipschitz _ s hs))

end ProSto.Brownian
