import ProSto.Brownian.SourcePoissonLevyCadlag
import ProSto.Poisson.InsuranceFortuneJumpContainment
import ProSto.Poisson.PoissonStereographicArcMean
import ProSto.Poisson.SourceArrivalCountDisplays

/-! Counts on the original exponential clock have unit jumps exactly at the positive
arrival times. Their intensity is the mean number of points per unit time. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
noncomputable section
namespace ProSto.Poisson

private theorem count_continuous_off_arrivals (w : ℕ → ℝ) (hw : ∀ i, 0<w i)
    (hu : ∀ x : ℝ, ∃ n, x<sourcePoissonArrival w n) (t : ℝ≥0)
    (hoff : ∀ n, (t:ℝ) ≠ sourcePoissonArrival w (n+1)) :
    ContinuousAt (sourcePoissonPath w) t := by
  by_cases ht : t=0
  · subst t
    have r := sourcePoissonPath_rightContinuous w hw hu 0
    have he : Ici (0:ℝ≥0)=univ := by ext u; simp
    rw [he] at r
    exact r.continuousAt Filter.univ_mem
  let n := sourcePoissonCount w t
  have hb := (sourcePoissonCount_eq_iff_bracket w _ t.prop hw hu n).mp rfl
  have hlt : sourcePoissonArrival w n < (t:ℝ) := by
    refine lt_of_le_of_ne hb.1 ?_
    intro eq
    cases hn : n with
    | zero => exact ht (Subtype.ext (by simpa [hn,sourcePoissonArrival] using eq.symm))
    | succ k => exact hoff k (hn ▸ eq.symm)
  have hU := continuous_subtype_val.continuousAt (x:=t) |>.preimage_mem_nhds (Ioo_mem_nhds hlt hb.2)
  apply tendsto_const_nhds.congr'
  filter_upwards [hU] with u hu'
  exact ((sourcePoissonCount_eq_iff_bracket w _ u.prop hw hu n).mpr ⟨hu'.1.le,hu'.2⟩).symm

theorem source_poisson_unit_jump_paths {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (E : ℕ → Ω → ℝ)
    (hE : ∀ i, Measurable (E i)) (r : ℝ) (hr : 0<r)
    (hl : ∀ i, HasLaw (E i) (expMeasure r) P) (hi : iIndepFun E P) :
    ∀ᵐ ω ∂P, let w := fun i => E i ω
      let A := sourcePoissonArrival w
      let N := sourcePoissonIidPath E ω
      StrictMono A ∧ Tendsto A atTop atTop ∧ N 0=0 ∧ Monotone N ∧ IsCadlag N ∧
      (∀ n (t : ℝ≥0), N t=n ↔ A n≤t ∧ (t:ℝ)<A (n+1)) ∧
      (∀ t : ℝ≥0, ¬ContinuousAt N t ↔ ∃ n, (t:ℝ)=A (n+1)) ∧
      ∀ n, let T := (A (n+1)).toNNReal
        N T=n+1 ∧ Tendsto N (𝓝[Iio T] T) (𝓝 n) := by
  filter_upwards [sourcePoisson_clock_good_ae P E r hr hl hi,
    (ProSto.Brownian.source_poisson_levy_piecewise_cadlag P E hE r hr hl hi).2,
    exponentialClock_source_constant_rate_nonexplosion P E r hr hl hi] with ω good cad grow
  intro w A N
  have nn (n) : 0 ≤ A n := Finset.sum_nonneg (fun i _ => (good.1 i).le)
  refine ⟨cad.1,grow.2,sourcePoissonCount_zero _ good.1 good.2,
    fun s t h => sourcePoissonCount_mono w s t s.prop h good.1 good.2,
    cad.2.2.2,cad.2.2.1,?_,?_⟩
  · intro t
    constructor
    · intro hn
      by_contra! no
      exact hn (count_continuous_off_arrivals w good.1 good.2 t no)
    · rintro ⟨n,hn⟩
      have he : t=(⟨A (n+1),nn _⟩ : ℝ≥0) := Subtype.ext hn
      rw [he]
      exact insuranceCount_discontinuous_at_arrival w good.1 good.2 n
  · intro n T
    have he : T=(⟨A (n+1),nn _⟩ : ℝ≥0) := Subtype.ext (Real.coe_toNNReal _ (nn _))
    rw [he]
    exact ⟨sourcePoissonCount_at_arrival w good.1 good.2 _,insuranceCount_leftLimit_at_arrival w good.1 good.2 n⟩

theorem source_poisson_intensity {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (E : ℕ → Ω → ℝ)
    (hE : ∀ i, Measurable (E i)) (r : ℝ) (hr : 0<r)
    (hl : ∀ i, HasLaw (E i) (expMeasure r) P) (hi : iIndepFun E P) :
    (∀ i, Integrable (E i) P ∧ ∫ ω, E i ω ∂P=1/r) ∧
    (∀ t : ℝ≥0, Integrable (fun ω => (sourcePoissonIidPath E ω t:ℝ)) P ∧
      ∫ ω, (sourcePoissonIidPath E ω t:ℝ) ∂P = r*t) ∧
    ∀ s : ℝ, r<s → 1/s < 1/r ∧
      (∀ t : ℝ, 0<t → expMeasure s (Ioi t)<expMeasure r (Ioi t)) ∧
      ∀ t : ℝ, 0<t → r*t<s*t := by
  refine ⟨fun i => ⟨(hl i).integrable (integrable_id_expMeasure hr),
    ((hl i).integral_comp (f:=fun x : ℝ => x) (by fun_prop)).trans (integral_id_expMeasure hr)⟩,
    fun t => poissonStereographic_count_mean P E hE r hr hl hi t t.prop,?_⟩
  intro s hs
  refine ⟨one_div_lt_one_div_of_lt hr hs,?_,fun t ht => mul_lt_mul_of_pos_right hs ht⟩
  intro t ht
  rw [ExponentialMeasureMemoryless.expMeasure_tail_formula s (hr.trans hs) t ht.le,
    ExponentialMeasureMemoryless.expMeasure_tail_formula r hr t ht.le]
  apply (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr
  exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right (neg_lt_neg hs) ht)

end ProSto.Poisson
