import ProSto.Poisson.CtmcActualEmbeddedStopping
import ProSto.Poisson.CtmcSourceAllTimesClock
import ProSto.Poisson.SourcePoissonFinitePast

/-! Actual S_n=T_(U_n), using the original state/global-step waiting array.
Infinity is preserved at a missing discrete change. The source's assumed
nonexplosion gives the limiting clock; actual first-change identification is
proved separately before using these times in the full characterization. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false
noncomputable section
namespace ProSto.Poisson
open ProSto.Markov

def sourceCtmcClockAt (w : ℕ → ℝ) (u : WithTop ℕ) : ℝ≥0∞ :=
  match u with
  | ⊤ => ∞
  | (m : ℕ) => ENNReal.ofReal (sourcePoissonArrival w m)

def sourceCtmcEmbeddedClock {E : Type*} (z : ℕ → E) (w : ℕ → ℝ) (n : ℕ) : ℝ≥0∞ :=
  sourceCtmcClockAt w (sourceCtmcEmbeddedIndex z n)

@[simp] theorem sourceCtmcEmbeddedClock_zero {E : Type*} (z : ℕ → E) (w : ℕ → ℝ) :
    sourceCtmcEmbeddedClock z w 0=0 := by
  simp [sourceCtmcEmbeddedClock,sourceCtmcClockAt,sourcePoissonArrival]

theorem sourceCtmcClockAt_monotone (w : ℕ → ℝ) (hp : ∀ k, 0 < w k) :
    Monotone (sourceCtmcClockAt w) := by
  intro i j hij
  cases j with
  | top => exact le_top
  | coe v =>
    cases i with
    | top => simp at hij
    | coe u =>
      exact ENNReal.ofReal_le_ofReal ((sourcePoissonArrival_strictMono w hp).monotone
        (WithTop.coe_le_coe.mp hij))

theorem sourceCtmcEmbeddedClock_monotone {E : Type*} (z : ℕ → E) (w : ℕ → ℝ)
    (hp : ∀ k, 0 < w k) : Monotone (sourceCtmcEmbeddedClock z w) :=
  (sourceCtmcClockAt_monotone w hp).comp (sourceCtmcEmbeddedIndex_monotone z)

theorem sourceCtmcEmbeddedClock_lower {E : Type*} (z : ℕ → E) (w : ℕ → ℝ)
    (hp : ∀ k, 0 < w k) (n : ℕ) :
    ENNReal.ofReal (sourcePoissonArrival w n) ≤ sourceCtmcEmbeddedClock z w n :=
  sourceCtmcClockAt_monotone w hp (sourceCtmcEmbeddedIndex_lower z n)

theorem sourceCtmcEmbeddedClock_tendsto_infinity {E : Type*} (z : ℕ → E) (w : ℕ → ℝ)
    (hp : ∀ k, 0 < w k) (hu : ∀ x : ℝ,∃ n,x < sourcePoissonArrival w n) :
    Tendsto (sourceCtmcEmbeddedClock z w) atTop (𝓝 ∞) := by
  rw [ENNReal.tendsto_nhds_top_iff_nat]
  intro b
  obtain ⟨N,hN⟩ := hu (b : ℝ)
  filter_upwards [eventually_ge_atTop N] with n hn
  have ht : (b : ℝ) < sourcePoissonArrival w n :=
    hN.trans_le ((sourcePoissonArrival_strictMono w hp).monotone hn)
  have hpos : 0 < sourcePoissonArrival w n := (Nat.cast_nonneg b).trans_lt ht
  have he : (b : ℝ≥0∞) < ENNReal.ofReal (sourcePoissonArrival w n) := by
    rw [← ENNReal.ofReal_natCast]
    exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr ht
  exact he.trans_le (sourceCtmcEmbeddedClock_lower z w hp n)

theorem sourceCtmcClockAt_ne_top_iff (w : ℕ → ℝ) (u : WithTop ℕ) :
    sourceCtmcClockAt w u ≠ ∞ ↔ u ≠ ⊤ := by
  cases u <;> simp [sourceCtmcClockAt]

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [Countable E] [MeasurableSingletonClass E]

def sourceCtmcActualEmbeddedTime (S : SourceMarkovProcess Ω E)
    (A : E × ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  sourceCtmcEmbeddedClock (S.trajectory ω)
    (fun k => sourceCtmcWait (fun k ω => S.trajectory ω k) A k ω) n

theorem sourceCtmcActualEmbeddedTime_measurable (S : SourceMarkovProcess Ω E)
    (A : E × ℕ → Ω → ℝ) (hA : ∀ q,Measurable (A q)) (n : ℕ) :
    Measurable (sourceCtmcActualEmbeddedTime S A n) := by
  have hm : Measurable (fun p : (ℕ → ℝ) × WithTop ℕ => sourceCtmcClockAt p.1 p.2) := by
    apply measurable_from_prod_countable_left
    intro u
    cases u with
    | top => exact measurable_const
    | coe m => exact ENNReal.measurable_ofReal.comp (measurable_sourcePoissonArrival m)
  exact hm.comp ((Measurable.of_eval fun k => sourceCtmcWait_measurable _
    (fun k => sourceMarkovProcess_coordinate_measurable S k) A hA k).prodMk
    (sourceCtmcEmbeddedIndex_measurable S n))

theorem sourceCtmcActualEmbeddedTime_limit (S : SourceMarkovProcess Ω E)
    (A : E × ℕ → Ω → ℝ) (rate : E → ℝ) (hr : ∀ x,0 < rate x)
    (hlaw : ∀ q,HasLaw (A q) (expMeasure (rate q.1)) S.measure)
    (hnonexplosion : ∀ᵐ ω ∂S.measure,
      nonExplosionTotalTime (sourceCtmcHolding (fun k ω => S.trajectory ω k) A) ω=∞) :
    ∀ᵐ ω ∂S.measure, Monotone (fun n => sourceCtmcActualEmbeddedTime S A n ω) ∧
      Tendsto (fun n => sourceCtmcActualEmbeddedTime S A n ω) atTop
        (𝓝 (nonExplosionTotalTime (sourceCtmcHolding (fun k ω => S.trajectory ω k) A) ω)) := by
  letI := S.probability
  have hpos := sourceCtmc_waits_positive_ae S.measure (fun k ω => S.trajectory ω k) A rate hr hlaw
  filter_upwards [hpos,hnonexplosion] with ω hp ht
  refine ⟨sourceCtmcEmbeddedClock_monotone _ _ hp,?_⟩
  rw [ht]
  exact sourceCtmcEmbeddedClock_tendsto_infinity _ _ hp
    (sourceCtmc_arrivals_unbounded _ _ ω hp ht)

end ProSto.Poisson
