import ProSto.Brownian.BmFourierLaplaceStrictGridBridge
import ProSto.Brownian.SourceFilteredBrownian

/-! Literal English bm (116–133) omits the French initial independence clause
(118–139). These definitions keep that distinction. Finite strict grids are
exactly the printed convention; equality-time laws include the zero case. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

def sourceCenteredProcess {Ω V : Type*} [Sub V] (B : ℝ≥0 → Ω → V) :=
  fun t ω => B t ω - B 0 ω

structure IsEnglishSourceBrownian {Ω : Type*} [MeasurableSpace Ω]
    (d : ℕ) (P : Measure Ω) (B : ℝ≥0 → Ω → Fin d → ℝ) : Prop where
  measurable : ∀ t, Measurable (B t)
  continuous_ae : ∀ᵐ ω ∂P, Continuous (fun t => B t ω)
  independent : ∀ n : ℕ, ∀ u : Fin (n+1) → ℝ≥0, u 0 = 0 → StrictMono u →
    iIndepFun (fun i : Fin n => fun ω => B (u i.succ) ω-B (u i.castSucc) ω) P
  increment_law : ∀ s t : ℝ≥0, s ≤ t →
    HasLaw (fun ω => B t ω-B s ω) (sourceBrownianGaussian d (t-s)) P

def SourceInitialCenteredIndependent {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (P : Measure Ω) (B : ℝ≥0 → Ω → Fin d → ℝ) : Prop :=
  ∀ n : ℕ, ∀ u : Fin n → ℝ≥0,
    IndepFun (B 0) (fun ω i => sourceCenteredProcess B (u i) ω) P

structure IsFrenchSourceBrownian {Ω : Type*} [MeasurableSpace Ω]
    (d : ℕ) (P : Measure Ω) (B : ℝ≥0 → Ω → Fin d → ℝ) : Prop extends
    IsEnglishSourceBrownian d P B where
  initial_independent : SourceInitialCenteredIndependent P B

theorem IsEnglishSourceBrownian.add_random_start
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
    {B : ℝ≥0 → Ω → Fin d → ℝ} (hB : IsEnglishSourceBrownian d P B)
    (A : Ω → Fin d → ℝ) (hA : Measurable A) :
    IsEnglishSourceBrownian d P (fun t ω => B t ω + A ω) := by
  have he (s t : ℝ≥0) : (fun ω => (B t ω+A ω)-(B s ω+A ω)) =
      (fun ω => B t ω-B s ω) := by funext ω; abel
  refine ⟨fun t => (hB.measurable t).add hA, ?_, ?_, ?_⟩
  · filter_upwards [hB.continuous_ae] with ω hω
    exact hω.add continuous_const
  · intro n u hu hs
    convert hB.independent n u hu hs using 1
    congr 1
    funext i ω
    abel
  · intro s t hst
    simpa only [he] using hB.increment_law s t hst

theorem IsEnglishSourceBrownian.center
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
    {B : ℝ≥0 → Ω → Fin d → ℝ} (hB : IsEnglishSourceBrownian d P B) :
    IsEnglishSourceBrownian d P (sourceCenteredProcess B) := by
  have he : sourceCenteredProcess B = (fun t ω => B t ω + -B 0 ω) := by
    funext t ω
    exact sub_eq_add_neg _ _
  rw [he]
  exact hB.add_random_start (fun ω => -B 0 ω) (hB.measurable 0).neg

theorem englishBrownian_centering_iff
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
    (B : ℝ≥0 → Ω → Fin d → ℝ) (hm : ∀ t, Measurable (B t)) :
    IsEnglishSourceBrownian d P B ↔
      IsEnglishSourceBrownian d P (sourceCenteredProcess B) ∧
      (∀ ω, sourceCenteredProcess B 0 ω = 0) := by
  constructor
  · intro h
    exact ⟨h.center, fun ω => sub_self _⟩
  · rintro ⟨h,_⟩
    simpa only [sourceCenteredProcess, sub_add_cancel] using h.add_random_start (B 0) (hm 0)

theorem frenchBrownian_centering_iff
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
    (B : ℝ≥0 → Ω → Fin d → ℝ) (hm : ∀ t, Measurable (B t)) :
    IsFrenchSourceBrownian d P B ↔
      IsEnglishSourceBrownian d P (sourceCenteredProcess B) ∧
      (∀ ω, sourceCenteredProcess B 0 ω = 0) ∧ SourceInitialCenteredIndependent P B := by
  constructor
  · intro h
    exact ⟨h.toIsEnglishSourceBrownian.center, fun ω => sub_self _, h.initial_independent⟩
  · rintro ⟨h,h0,hi⟩
    exact ⟨(englishBrownian_centering_iff B hm).mpr ⟨h,h0⟩, hi⟩

theorem IsEnglishSourceBrownian.hasIndepIncrements
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → Fin d → ℝ} (hB : IsEnglishSourceBrownian d P B) :
    HasIndepIncrements B P :=
  source_strict_zero_grids_hasIndepIncrements P B hB.measurable hB.continuous_ae hB.independent

end ProSto.Brownian
