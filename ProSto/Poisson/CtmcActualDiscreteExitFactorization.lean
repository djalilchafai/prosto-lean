import ProSto.Poisson.CtmcActualDiscreteExitLaw

/-! The actual discrete exit pair has the product of the failure-geometric
law and the normalized off-diagonal row. This proves count/exit independence. -/
open MeasureTheory ProbabilityTheory Set Classical
open scoped ENNReal
set_option autoImplicit false
noncomputable section
namespace ProSto.Poisson
open ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

def sourceCtmcExitSuccess (K : E → E → ℝ≥0∞)
    (hK : ∀ x, ∑' y, K x y = 1) (x : E) : unitInterval := by
  have hle : K x x ≤ 1 := by rw [← hK x]; exact ENNReal.le_tsum x
  have htop : K x x ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hle
  exact ⟨1 - (K x x).toReal, by
    constructor
    · exact sub_nonneg.mpr ((ENNReal.toReal_le_toReal htop ENNReal.one_ne_top).mpr hle)
    · exact sub_le_self _ ENNReal.toReal_nonneg⟩

theorem sourceCtmcExitSuccess_ofReal (K : E → E → ℝ≥0∞)
    (hK : ∀ x, ∑' y, K x y = 1) (x : E) :
    ENNReal.ofReal (sourceCtmcExitSuccess K hK x : ℝ) = 1 - K x x := by
  have hle : K x x ≤ 1 := by rw [← hK x]; exact ENNReal.le_tsum x
  have htop := ne_top_of_le_ne_top ENNReal.one_ne_top hle
  change ENNReal.ofReal (1 - (K x x).toReal) = _
  rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one, ENNReal.ofReal_toReal htop]

theorem sourceCtmcExitSuccess_ne_zero (K : E → E → ℝ≥0∞)
    (hK : ∀ x, ∑' y, K x y = 1) (x : E) (hx : K x x < 1) :
    sourceCtmcExitSuccess K hK x ≠ 0 := by
  intro he
  have hp := sourceCtmcExitSuccess_ofReal K hK x
  rw [he] at hp
  have hz : 1 - K x x = 0 := by simpa using hp.symm
  exact (ne_of_gt (tsub_pos_iff_lt.mpr hx)) hz

def sourceCtmcDiscreteExitMeasure (K : E → E → ℝ≥0∞) (x : E) : Measure E :=
  Measure.sum (fun y => sourceCtmcDiscreteExitRow K x y • Measure.dirac y)

theorem sourceCtmcDiscreteExitMeasure_singleton (K : E → E → ℝ≥0∞) (x y : E) :
    sourceCtmcDiscreteExitMeasure K x {y} = sourceCtmcDiscreteExitRow K x y :=
  Measure.sum_smul_dirac_singleton

theorem sourceCtmcDiscreteExitMeasure_probability (K : E → E → ℝ≥0∞)
    (hK : ∀ x, ∑' y, K x y = 1) (x : E) (hx : K x x < 1) :
    IsProbabilityMeasure (sourceCtmcDiscreteExitMeasure K x) := by
  constructor
  unfold sourceCtmcDiscreteExitMeasure
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  exact sourceCtmcDiscreteExitRow_sum K hK x hx

theorem sourceCtmc_geometric_exit_atom_factor (K : E → E → ℝ≥0∞)
    (hK : ∀ x, ∑' y, K x y = 1) (x : E) (hx : K x x < 1) (m : ℕ) (y : E) :
    geometricMeasure (sourceCtmcExitSuccess K hK x) {m} * sourceCtmcDiscreteExitRow K x y =
      K x x ^ m * (if y = x then 0 else K x y) := by
  let p := sourceCtmcExitSuccess K hK x
  have hp := sourceCtmcExitSuccess_ne_zero K hK x hx
  have hle : K x x ≤ 1 := hx.le
  have htop := ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have hr : ENNReal.ofReal (1 - (p : ℝ)) = K x x := by
    change ENNReal.ofReal (1 - (1 - (K x x).toReal)) = _
    rw [sub_sub_cancel, ENNReal.ofReal_toReal htop]
  have hg : geometricMeasure p {m} = K x x ^ m * (1 - K x x) := by
    rw [geometricMeasure_singleton hp,
      ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr p.prop.2) _),
      ENNReal.ofReal_pow (sub_nonneg.mpr p.prop.2), hr, sourceCtmcExitSuccess_ofReal]
  rw [hg]
  by_cases hy : y = x
  · simp [sourceCtmcDiscreteExitRow, hy]
  · simp only [sourceCtmcDiscreteExitRow, if_neg hy]
    rw [mul_assoc, ENNReal.mul_div_cancel
      (ne_of_gt (tsub_pos_iff_lt.mpr hx))
      (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)]

/-- Product-law factorization for the actual first-exit pair. The first
coordinate is failures; adding one gives the printed Geo(N*) holding count. -/
theorem sourceCtmc_actual_exit_pair_law (K : E → E → ℝ≥0∞)
    (hK : ∀ x, ∑' y, K x y = 1) (x : E) (hx : K x x < 1) :
    HasLaw (fun z => ((sourceCtmcFirstExitCount z).pred, sourceCtmcFirstExitDestination z))
      ((geometricMeasure (sourceCtmcExitSuccess K hK x)).prod (sourceCtmcDiscreteExitMeasure K x))
      (canonicalSourceLawFrom K hK x).measure := by
  have hpair : Measurable (fun z : ℕ → E =>
      ((sourceCtmcFirstExitCount z).pred, sourceCtmcFirstExitDestination z)) :=
    ((measurable_of_countable Nat.pred).comp sourceCtmcFirstExitCount_measurable).prodMk
      sourceCtmcFirstExitDestination_measurable
  letI := sourceCtmcDiscreteExitMeasure_probability K hK x hx
  refine ⟨hpair.aemeasurable, ?_⟩
  apply Measure.ext_of_singleton
  intro ⟨m, y⟩
  rw [Measure.map_apply hpair (measurableSet_singleton _)]
  change (canonicalSourceLawFrom K hK x).measure
      {z | ((sourceCtmcFirstExitCount z).pred, sourceCtmcFirstExitDestination z) = (m, y)} = _
  have he : {z : ℕ → E | ((sourceCtmcFirstExitCount z).pred, sourceCtmcFirstExitDestination z) = (m, y)} =
      {z | (sourceCtmcFirstExitCount z).pred = m ∧ sourceCtmcFirstExitDestination z = y} := by
    ext z
    simp only [mem_setOf_eq, Prod.mk.injEq]
  rw [he, sourceCtmc_actual_exit_pair_atom K hK x hx m y]
  have hs : ({(m,y)} : Set (ℕ × E)) = {m} ×ˢ {y} := by ext p; simp
  rw [hs, Measure.prod_prod, sourceCtmcDiscreteExitMeasure_singleton]
  exact (sourceCtmc_geometric_exit_atom_factor K hK x hx m y).symm

end ProSto.Poisson
