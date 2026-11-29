import ProSto.Brownian.QuadraticVariationPoissonFiniteMoments
import ProSto.Poisson.SourcePoissonGoodClockModel
import ProSto.Poisson.PpsCharacterizationCountingIndependence
import ProSto.Poisson.PpsCharacterizationCountingIncrementLaw

/-! Genuine compensated unit-rate Poisson process, built on the actual
positive nonexplosive exponential-clock space. This targets only the literal
increment-only English QV remark, not a reading that retains continuous paths. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian
open ProSto.Poisson

def qvPoissonProbability : Measure SourcePoissonGoodClock := sourcePoissonGoodClockLaw 1
instance qvPoissonProbability_probability : IsProbabilityMeasure qvPoissonProbability :=
  sourcePoissonGoodClockLaw_probability 1 (by norm_num)

def qvPoissonCount (t : ℝ≥0) (ω : SourcePoissonGoodClock) : ℕ := sourcePoissonCount ω.val t

def qvCompensatedPoisson (t : ℝ≥0) (ω : SourcePoissonGoodClock) : ℝ :=
  (qvPoissonCount t ω : ℝ)-(t : ℝ)

def qvCenteredPoissonLaw (h : ℝ≥0) : Measure ℝ :=
  (realPoissonUnitLaw h).map (fun x : ℝ => x-(h : ℝ))

theorem qvPoissonCount_measurable (t : ℝ≥0) : Measurable (qvPoissonCount t) :=
  (measurable_sourcePoissonCount t).comp measurable_subtype_coe

theorem qvCompensatedPoisson_measurable (t : ℝ≥0) : Measurable (qvCompensatedPoisson t) :=
  (show Measurable (fun ω => (qvPoissonCount t ω : ℝ)) from
    (show Measurable (Nat.cast : ℕ → ℝ) from by fun_prop).comp (qvPoissonCount_measurable t)).sub_const _

theorem qvPoissonCount_mono (ω : SourcePoissonGoodClock) : Monotone (fun t : ℝ≥0 => qvPoissonCount t ω) := by
  intro s t hst
  exact sourcePoissonCount_mono ω.val s t s.property hst ω.property.1 ω.property.2

theorem qvPoissonCount_hasLaw (t : ℝ≥0) : HasLaw (qvPoissonCount t) (poissonMeasure t) qvPoissonProbability := by
  have hh := sourcePoisson_count_has_poisson_law qvPoissonProbability
    (fun j w => w.val j) (fun j => (measurable_pi_apply j).comp measurable_subtype_coe)
    1 (by norm_num) (sourcePoissonGoodClockLaw_coordinate_law 1 (by norm_num))
    (sourcePoissonGoodClockLaw_independent 1 (by norm_num)) t t.property
  have he : (⟨1*(t:ℝ),mul_nonneg (by norm_num : (0:ℝ) ≤ 1) t.property⟩ : ℝ≥0)=t := by
    apply NNReal.eq
    exact one_mul _
  rw [he] at hh
  exact hh

theorem qvPoissonCount_increment_hasLaw (s t : ℝ≥0) (hst : s ≤ t) :
    HasLaw (fun ω => qvPoissonCount t ω-qvPoissonCount s ω) (poissonMeasure (t-s)) qvPoissonProbability := by
  have hh := pps_counting_increment_poisson_law qvPoissonProbability
    (fun j w => w.val j) (fun j => (measurable_pi_apply j).comp measurable_subtype_coe)
    1 (by norm_num) (sourcePoissonGoodClockLaw_coordinate_law 1 (by norm_num))
    (sourcePoissonGoodClockLaw_independent 1 (by norm_num)) s t hst
  have he : Real.toNNReal (1*((t:ℝ)-(s:ℝ))) = t-s := by
    rw [one_mul,← NNReal.coe_sub hst,Real.toNNReal_coe]
  rw [he] at hh
  exact hh

theorem qvCompensatedPoisson_increment_hasLaw (s t : ℝ≥0) (hst : s ≤ t) :
    HasLaw (fun ω => qvCompensatedPoisson t ω-qvCompensatedPoisson s ω)
      (qvCenteredPoissonLaw (t-s)) qvPoissonProbability := by
  have hc : HasLaw (Nat.cast : ℕ → ℝ) (realPoissonUnitLaw (t-s)) (poissonMeasure (t-s)) :=
    ⟨by fun_prop,rfl⟩
  have hr := hc.comp (qvPoissonCount_increment_hasLaw s t hst)
  have hshift : HasLaw (fun x : ℝ => x-((t-s : ℝ≥0):ℝ)) (qvCenteredPoissonLaw (t-s))
      (realPoissonUnitLaw (t-s)) := ⟨by fun_prop,rfl⟩
  apply (hshift.comp hr).congr
  apply Eventually.of_forall
  intro ω
  dsimp only [Function.comp_def,qvCompensatedPoisson]
  rw [Nat.cast_sub (qvPoissonCount_mono ω hst),NNReal.coe_sub hst]
  ring

theorem qvCompensatedPoisson_hasIndepIncrements : HasIndepIncrements qvCompensatedPoisson qvPoissonProbability := by
  intro n u hu
  have hi := pps_counting_increment_families_independent qvPoissonProbability
    (fun j w => w.val j) (fun j => (measurable_pi_apply j).comp measurable_subtype_coe)
    1 (by norm_num) (sourcePoissonGoodClockLaw_coordinate_law 1 (by norm_num))
    (sourcePoissonGoodClockLaw_independent 1 (by norm_num)) n u hu
  have hh := hi.comp (fun j (m : ℕ) => (m:ℝ)-((u j.succ : ℝ)-(u j.castSucc : ℝ))) (fun _ => by fun_prop)
  convert hh using 1
  funext j ω
  dsimp only [qvCompensatedPoisson,Function.comp_def]
  change (qvPoissonCount (u j.succ) ω : ℝ)-(u j.succ : ℝ)-
    ((qvPoissonCount (u j.castSucc) ω : ℝ)-(u j.castSucc : ℝ)) =
    ((qvPoissonCount (u j.succ) ω-qvPoissonCount (u j.castSucc) ω : ℕ):ℝ)-
      ((u j.succ : ℝ)-(u j.castSucc : ℝ))
  rw [Nat.cast_sub (qvPoissonCount_mono ω (hu (Fin.castSucc_le_succ j)))]
  ring

end ProSto.Brownian
