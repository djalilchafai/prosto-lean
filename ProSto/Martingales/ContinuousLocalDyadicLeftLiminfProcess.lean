import ProSto.Martingales.ContinuousLocalGlobalDyadicLeftProcess
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! An actual original-filtration adapted candidate, formed from the
actual raw finite sums by EReal liminf and finite-value totalization. Its
adaptation does not rely on AE equality with a chosen path representative. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

def continuousLocal_dyadicLeftLiminf {Ω : Type*} (M : ℝ≥0 → Ω → ℝ) (u : ℕ → ℕ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  (liminf (fun k => (continuousLocal_globalDyadicLeft M (u k) t ω : EReal)) atTop).toReal

lemma continuousLocal_real_liminf_toReal {f : ℕ → ℝ} {x : ℝ}
    (hf : Tendsto f atTop (𝓝 x)) :
    (liminf (fun k => (f k : EReal)) atTop).toReal=x := by
  have hh := (continuous_coe_real_ereal.tendsto x).comp hf
  change Tendsto (fun k => (f k : EReal)) atTop (𝓝 (x : EReal)) at hh
  rw [hh.liminf_eq,EReal.toReal_coe]

lemma continuousLocal_dyadicLeftLiminf_zero {Ω : Type*} (M : ℝ≥0 → Ω → ℝ)
    (u : ℕ → ℕ) (ω : Ω) : continuousLocal_dyadicLeftLiminf M u 0 ω=0 := by
  unfold continuousLocal_dyadicLeftLiminf
  simp only [continuousLocal_globalDyadicLeft_zero,EReal.coe_zero]
  simp

/-- Original raw adaptation is proved pointwise by measurable finite sums
and measurable EReal liminf, even on incomplete original filtrations. -/
theorem continuousLocal_dyadicLeftLiminf_stronglyAdapted {Ω : Type*}
    [mΩ : MeasurableSpace Ω] (F : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ)
    (hm : StronglyAdapted F M) (u : ℕ → ℕ) :
    StronglyAdapted F (continuousLocal_dyadicLeftLiminf M u) := by
  intro t
  have hs (k : ℕ) : StronglyMeasurable[F t] (continuousLocal_globalDyadicLeft M (u k) t) :=
    (continuousLocal_globalDyadicLeft_stronglyAdapted F M hm (u k)) t
  letI : MeasurableSpace Ω := F t
  have hk (k : ℕ) : Measurable (fun ω => (continuousLocal_globalDyadicLeft M (u k) t ω : EReal)) :=
    (hs k).measurable.coe_real_ereal
  exact ((Measurable.liminf hk).ereal_toReal).stronglyMeasurable

end
end ProSto.Martingales
