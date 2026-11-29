import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! ch-rappels.tex:15–18: constants and the Lp hierarchy on a probability
space, including the infinity exponent. -/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Basics

theorem rappels_probability_Lp_constants {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : ℝ≥0∞) (c : E) : MemLp (fun _ : Ω => c) p P := memLp_const c

theorem rappels_probability_Lp_embedding {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : Ω → E) {p q : ℝ≥0∞} (hpq : p ≤ q) (hf : MemLp f q P) : MemLp f p P :=
  hf.mono_exponent hpq

theorem rappels_probability_Lp_norm_hierarchy {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : Ω → E) {p q : ℝ≥0∞} (hpq : p ≤ q)
    (_hf : AEStronglyMeasurable f P) : eLpNorm f p P ≤ eLpNorm f q P :=
  eLpNorm_le_eLpNorm_of_exponent_le hpq

end ProSto.Basics
