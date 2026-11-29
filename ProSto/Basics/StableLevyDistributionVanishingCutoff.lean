import ProSto.Basics.StableLevyDistributionCoupledMetricTransfer

/-! A derived converging-together theorem for actual metric couplings.
Fixed-cutoff weak limits, the cutoff limit, and vanishing actual
approximation probabilities imply the original weak limit. This generic
lemma will be instantiated with all three facts already derived from the
primitive original stable-domain hypotheses. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevy_distribution_vanishing_cutoff {Ω Ξ A E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace A]
    [MetricSpace E] [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    (P : ℕ → Measure Ω) (Q : ℕ → Measure Ξ) (R : Measure A)
    [∀ n,IsProbabilityMeasure (P n)] [∀ k,IsProbabilityMeasure (Q k)] [IsProbabilityMeasure R]
    (X : ℕ → Ω → E) (Y : ℕ → ℕ → Ω → E) (Z : ℕ → Ξ → E) (W : A → E)
    (hX : ∀ n,Measurable (X n)) (hY : ∀ k n,Measurable (Y k n))
    (hEach : ∀ k,TendstoInDistribution (Y k) atTop (Z k) P (Q k))
    (hTarget : TendstoInDistribution Z atTop W Q R)
    (hApprox : ∀ r : ℝ,0 < r → ∃ K : ℕ,∀ k : ℕ,K ≤ k →
      ∀ᶠ n : ℕ in atTop,(P n) {ω | r < dist (X n ω) (Y k n ω)} ≤ ENNReal.ofReal r) :
    TendstoInDistribution X atTop W P R := by
  let LPX : ℕ → LevyProkhorov (ProbabilityMeasure E) :=
    fun n => LevyProkhorov.ofMeasure ⟨(P n).map (X n),inferInstance⟩
  let LPY : ℕ → ℕ → LevyProkhorov (ProbabilityMeasure E) :=
    fun k n => LevyProkhorov.ofMeasure ⟨(P n).map (Y k n),inferInstance⟩
  let LPZ : ℕ → LevyProkhorov (ProbabilityMeasure E) :=
    fun k => LevyProkhorov.ofMeasure ⟨(Q k).map (Z k),inferInstance⟩
  let LPW : LevyProkhorov (ProbabilityMeasure E) := LevyProkhorov.ofMeasure ⟨R.map W,inferInstance⟩
  have hEachLP (k : ℕ) : Tendsto (LPY k) atTop (𝓝 (LPZ k)) :=
    LevyProkhorov.continuous_ofMeasure_probabilityMeasure.continuousAt.tendsto.comp (hEach k).tendsto
  have hTargetLP : Tendsto LPZ atTop (𝓝 LPW) :=
    LevyProkhorov.continuous_ofMeasure_probabilityMeasure.continuousAt.tendsto.comp hTarget.tendsto
  have hx : Tendsto LPX atTop (𝓝 LPW) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨K,hK⟩ := hApprox (ε/4) (by positivity)
    obtain ⟨k,hkK,hk⟩ := ((eventually_ge_atTop K).and
      ((Metric.tendsto_nhds.mp hTargetLP) (ε/4) (by positivity))).exists
    have hclose : ∀ᶠ n : ℕ in atTop,dist (LPX n) (LPY k n) ≤ ε/4 := by
      filter_upwards [hK k hkK] with n hn
      exact stableLevy_coupled_levyProkhorovDist_le (P n) (X n) (Y k n) (hX n) (hY k n) (ε/4) (by positivity) hn
    filter_upwards [hclose,(Metric.tendsto_nhds.mp (hEachLP k)) (ε/4) (by positivity)] with n hnX hnY
    have h₁ := dist_triangle (LPX n) (LPY k n) LPW
    have h₂ := dist_triangle (LPY k n) (LPZ k) LPW
    linarith
  constructor
  · intro n
    exact (hX n).aemeasurable
  · exact hTarget.aemeasurable_limit
  · exact LevyProkhorov.continuous_toMeasure_probabilityMeasure.continuousAt.tendsto.comp hx

end ProSto.Basics
