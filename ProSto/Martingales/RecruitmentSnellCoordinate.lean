import ProSto.Martingales.RecruitmentActualConditionalGain
import ProSto.Martingales.RecruitmentDeterministicContinuation

/-! Expectation of one explicit Snell coordinate under the derived uniform
relative-rank law. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace ProSto.Martingales

def recruitmentRankSnellValue {Ω : Type*} {N : ℕ} (Z : Fin N → Ω → ℝ)
    (j : Fin N) (c : ℝ) : Ω → ℝ :=
  fun ω => max (((j.val+1 : ℝ)/N)*{ω | recruitmentRelativeRank Z j ω=0}.indicator (fun _ => (1 : ℝ)) ω) c

theorem recruitment_record_probability
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (Z : Fin N → Ω → ℝ) (hZ : ∀ i, Measurable (Z i))
    (hl : ∀ i, HasLaw (Z i) μ P) (hi : iIndepFun Z P) (j : Fin N) :
    P.real {ω | recruitmentRelativeRank Z j ω=0}=1/(j.val+1) := by
  have hh := (recruitment_relative_rank_marginal_law P μ Z hZ hl hi j).measureReal_eq
    (p := fun x => x=0) (measurableSet_eq_fun measurable_id measurable_const)
  change P.real {ω | recruitmentRelativeRank Z j ω=0} =
    ((Measure.uniformOfFinset (Finset.univ : Finset (Fin (j.val+1)))) {0}).toReal at hh
  simpa [Measure.real, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _),
    Finset.card_univ, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_add, ENNReal.toReal_one,
    Fintype.card_fin, Nat.cast_add, Nat.cast_one, one_div] using hh

theorem recruitmentRankSnellValue_decomposition {Ω : Type*} {N : ℕ}
    (Z : Fin N → Ω → ℝ) (j : Fin N) (c : ℝ) (hc : 0≤c) :
    recruitmentRankSnellValue Z j c = fun ω => c+
      {ω | recruitmentRelativeRank Z j ω=0}.indicator
        (fun _ => max ((j.val+1 : ℝ)/N) c-c) ω := by
  classical
  funext ω
  by_cases hr : recruitmentRelativeRank Z j ω=0
  · simp [recruitmentRankSnellValue,hr]
  · simp [recruitmentRankSnellValue,hr,max_eq_right hc]

theorem recruitmentRankSnellValue_integrable
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Fin N → Ω → ℝ) (hZ : ∀ i, Measurable (Z i)) (j : Fin N) (c : ℝ) (hc : 0≤c) :
    Integrable (recruitmentRankSnellValue Z j c) P := by
  rw [recruitmentRankSnellValue_decomposition Z j c hc]
  exact (integrable_const c).add ((integrable_const _).indicator
    (measurableSet_eq_fun (recruitmentRelativeRank_measurable Z hZ j) (measurable_const (a := (0 : Fin (j.val+1))))))

theorem recruitmentRankSnellValue_integral
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (Z : Fin N → Ω → ℝ) (hZ : ∀ i, Measurable (Z i))
    (hl : ∀ i, HasLaw (Z i) μ P) (hi : iIndepFun Z P) (j : Fin N) (c : ℝ) (hc : 0≤c) :
    (∫ ω, recruitmentRankSnellValue Z j c ω ∂P)=
      (max ((j.val+1 : ℝ)/N) c + j.val*c)/(j.val+1) := by
  have hrec := measurableSet_eq_fun (recruitmentRelativeRank_measurable Z hZ j)
    (measurable_const (a := (0 : Fin (j.val+1))))
  rw [recruitmentRankSnellValue_decomposition Z j c hc,
    integral_add (integrable_const c) ((integrable_const _).indicator hrec),
    integral_indicator hrec]
  simp only [integral_const, probReal_univ, measureReal_restrict_apply_univ, smul_eq_mul, one_mul]
  rw [recruitment_record_probability P μ Z hZ hl hi j]
  have hpos : (0 : ℝ)<j.val+1 := by positivity
  field_simp
  <;> ring

end ProSto.Martingales
