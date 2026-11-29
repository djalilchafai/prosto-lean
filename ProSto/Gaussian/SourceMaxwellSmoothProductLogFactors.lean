import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Factorization of a smooth positive product density and its partial
derivatives in French lines 415–419. -/
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff BigOperators
noncomputable section
namespace ProSto.Gaussian

/-- The average of a continuous function on shrinking coordinate boxes
converges to its value at every center. -/
private theorem ball_average_continuous {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hc : Continuous f) (x : Fin n → ℝ) :
    Tendsto (fun r : ℝ => ⨍ y in closedBall x r, f y) (𝓝[>] 0) (𝓝 (f x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := x)) ε hε
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds] with r hr hrδ
  have hr' : 0 < r := hr
  have hpos := measure_closedBall_pos (μ := (volume : Measure (Fin n → ℝ))) x hr'
  have hfin := measure_closedBall_lt_top (μ := (volume : Measure (Fin n → ℝ))) (x := x) (r := r)
  have hi := hc.continuousOn.integrableOn_compact (μ := volume) (isCompact_closedBall x r)
  obtain ⟨y,hy,hlo⟩ := exists_le_setAverage hpos.ne' hfin.ne hi
  obtain ⟨z,hz,hhi⟩ := exists_setAverage_le hpos.ne' hfin.ne hi
  have hly := hd ((mem_closedBall.mp hy).trans_lt hrδ)
  have hlz := hd ((mem_closedBall.mp hz).trans_lt hrδ)
  rw [Real.dist_eq,abs_lt] at hly hlz ⊢
  constructor <;> linarith

private theorem ball_average_product {n : ℕ} (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (f : (Fin n → ℝ) → ℝ) (hc : Continuous f) (hp : ∀ x, 0 < f x)
    (hμ : Measure.pi μ = volume.withDensity (fun x => ENNReal.ofReal (f x))) (x : Fin n → ℝ)
    (r : ℝ) (hr : 0 < r) :
    (⨍ y in closedBall x r, f y) = (2*r)^(-(n:ℤ)) * ∏ i, (μ i).real (closedBall (x i) r) := by
  let S := closedBall x r
  have hi := hc.continuousOn.integrableOn_compact (μ := volume) (isCompact_closedBall x r)
  have hmass : (Measure.pi μ).real S = ∫ y in S, f y := by
    rw [Measure.real_def,hμ,withDensity_apply _ isClosed_closedBall.measurableSet,
      ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun y => (hp y).le),ENNReal.toReal_ofReal]
    exact integral_nonneg fun y => (hp y).le
  have hpi : (Measure.pi μ).real S = ∏ i, (μ i).real (closedBall (x i) r) := by
    simp [Measure.real_def,S,closedBall_pi x hr.le,Measure.pi_pi,ENNReal.toReal_prod]
  rw [setAverage_eq,←hmass,hpi]
  simp [Measure.real_def,Real.volume_pi_closedBall x hr.le,ENNReal.toReal_ofReal (by positivity : 0 ≤ (2*r)^n)]

/-- The product identity for two boxes differing in one coordinate survives
the limit from local averages to pointwise density values. -/
private theorem density_coordinate_swap {n : ℕ} (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (f : (Fin n → ℝ) → ℝ) (hc : Continuous f) (hp : ∀ x, 0 < f x)
    (hμ : Measure.pi μ = volume.withDensity (fun x => ENNReal.ofReal (f x)))
    (x : Fin n → ℝ) (i : Fin n) (u : ℝ) :
    f (Function.update x i u) * f 0 = f (Function.update x i 0) * f (Pi.single i u) := by
  classical
  let A := fun (x : Fin n → ℝ) (r : ℝ) => ⨍ y in closedBall x r, f y
  have he : (fun r => A (Function.update x i u) r * A 0 r) =ᶠ[𝓝[>] 0]
      (fun r => A (Function.update x i 0) r * A (Pi.single i u) r) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    simp only [A,ball_average_product μ f hc hp hμ _ r hr]
    let c := (2*r)^(-(n:ℤ))
    have rearr (a b : ℝ) : (c*a)*(c*b) = c^2*(a*b) := by ring
    simp only [← show c = (2*r)^(-(n:ℤ)) from rfl,rearr]
    apply congrArg (c^2 * ·)
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj : j = i
    · subst j
      simp [mul_comm]
    · simp [Function.update_of_ne hj,Pi.single_eq_of_ne hj]
  exact tendsto_nhds_unique_of_eventuallyEq
    ((ball_average_continuous f hc _).mul (ball_average_continuous f hc _))
    ((ball_average_continuous f hc _).mul (ball_average_continuous f hc _)) he

/-- Every strictly positive smooth density of a product law has smooth
one-coordinate log factors, with the corresponding partial derivatives.
The product structure alone suffices. -/
theorem source_maxwell_smooth_product_log_factors {n : ℕ} (hn : 2 ≤ n)
    (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f) (hp : ∀ x, 0 < f x)
    (hμ : Measure.pi μ = volume.withDensity (fun x => ENNReal.ofReal (f x))) :
    ∃ h : Fin n → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (h i)) ∧
      (∀ x, Real.log (f x) = ∑ i, h i (x i)) ∧
      ∀ x i, HasDerivAt (fun u => Real.log (f (Function.update x i u))) (deriv (h i) (x i)) (x i) := by
  classical
  let g := fun x => Real.log (f x)
  let h := fun (i : Fin n) (u : ℝ) => g (Pi.single i u) - g 0 + g 0 / n
  have hg : ContDiff ℝ ∞ g := hf.log (fun x => (hp x).ne')
  have hh (i : Fin n) : ContDiff ℝ ∞ (h i) := by
    have hsingle : ContDiff ℝ ∞ (fun u : ℝ => (Pi.single i u : Fin n → ℝ)) :=
      by
        apply contDiff_pi.mpr
        intro j
        by_cases hj : j=i
        · subst j
          simp only [Pi.single_eq_same]; fun_prop
        · simpa [Pi.single_eq_of_ne hj] using (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => (0:ℝ)))
    exact ((hg.comp hsingle).sub contDiff_const).add contDiff_const
  have hup (x : Fin n → ℝ) (i : Fin n) (u : ℝ) :
      g (Function.update x i u) = g (Function.update x i 0) + g (Pi.single i u) - g 0 := by
    have hz := congrArg Real.log (density_coordinate_swap μ f hf.continuous hp hμ x i u)
    rw [Real.log_mul (hp _).ne' (hp _).ne',Real.log_mul (hp _).ne' (hp _).ne'] at hz
    exact eq_sub_of_add_eq hz
  have hsum (x : Fin n → ℝ) : g x = ∑ i, h i (x i) := by
    have hpart (s : Finset (Fin n)) : g (s.piecewise x 0) = g 0 + ∑ i ∈ s, (g (Pi.single i (x i))-g 0) := by
      induction s using Finset.induction with
      | empty => simp
      | insert i s hi ih =>
        rw [Finset.piecewise_insert, hup, Finset.sum_insert hi]
        have hsame : Function.update (s.piecewise x 0) i 0 = s.piecewise x 0 := by
          ext j
          by_cases hj : j=i
          · subst j; simp [Finset.piecewise,hi]
          · simp [Function.update_of_ne hj]
        rw [hsame,ih]
        ring
    have hu := hpart Finset.univ
    simp only [Finset.piecewise_univ] at hu
    rw [hu]
    simp only [h,Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp
    ring
  refine ⟨h,hh,hsum,?_⟩
  intro x i
  have hfun : (fun u => Real.log (f (Function.update x i u))) =
      fun u => h i u + (g (Function.update x i 0) - g 0 / n) := by
    funext u
    change g _ = _
    rw [hup]
    dsimp only [h]
    ring
  rw [hfun]
  exact ((hh i).differentiable (by simp) (x i)).hasDerivAt.add_const _
end ProSto.Gaussian
