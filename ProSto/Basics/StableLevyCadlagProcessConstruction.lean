import ProSto.Basics.StableLevyCountableRegularGoodSet
import ProSto.Basics.StableLevyDenseCadlagExtension

/-! Actual total càdlàg process constructed from the stable countable
model: use its derived right limits on a measurable probability-one
regular set and the zero path outside it. Measurability and finite laws
are proved in subsequent isolated stages. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal Classical
noncomputable section
namespace ProSto.Basics

def stableLevyCadlagProcess (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : ℕ → ℝ≥0) (hu0 : u 0 = 0) (t : ℝ≥0) (z : ℕ → ℝ) : ℝ :=
  if hz : z ∈ stableLevyCountableRegularGoodSet α p hα hα2 hp0 hp1 u hu0 then
    stableLevyDenseRightExtension u z
      (fun s => ((stableLevyCountableRegularGoodSet_spec α p hα hα2 hp0 hp1 u hu0).2.2 z hz s).1) t
  else 0

theorem stableLevyCadlagProcess_isCadlag (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : ℕ → ℝ≥0) (hu0 : u 0 = 0) (hu : DenseRange u) (z : ℕ → ℝ) :
    IsCadlag (fun t => stableLevyCadlagProcess α p hα hα2 hp0 hp1 u hu0 t z) := by
  by_cases hz : z ∈ stableLevyCountableRegularGoodSet α p hα hα2 hp0 hp1 u hu0
  · have hreg := (stableLevyCountableRegularGoodSet_spec α p hα hα2 hp0 hp1 u hu0).2.2 z hz
    have he : (fun t => stableLevyCadlagProcess α p hα hα2 hp0 hp1 u hu0 t z) =
        stableLevyDenseRightExtension u z (fun t => (hreg t).1) := by
      funext t
      rw [stableLevyCadlagProcess,dite_eq_left hz]
    rw [he]
    exact stableLevy_dense_right_extension_isCadlag u hu z (fun t => (hreg t).1) (fun t => (hreg t).2)
  · have he : (fun t => stableLevyCadlagProcess α p hα hα2 hp0 hp1 u hu0 t z) = fun _ => 0 := by
      funext t
      rw [stableLevyCadlagProcess,dite_eq_right hz]
    rw [he]
    exact continuous_const.isCadlag

theorem stableLevyCadlagProcess_dense_right_limit (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : ℕ → ℝ≥0) (hu0 : u 0 = 0) (t : ℝ≥0) (z : ℕ → ℝ)
    (hz : z ∈ stableLevyCountableRegularGoodSet α p hα hα2 hp0 hp1 u hu0) :
    Tendsto z (stableLevyRightTimeFilter u t)
      (𝓝 (stableLevyCadlagProcess α p hα hα2 hp0 hp1 u hu0 t z)) := by
  rw [stableLevyCadlagProcess,dite_eq_left hz]
  exact stableLevyDenseRightExtension_limit u z _ t

end ProSto.Basics
