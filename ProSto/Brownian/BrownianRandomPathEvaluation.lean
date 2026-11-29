import Mathlib
import ProSto.Poisson.PoissonDyadicUpperApproximation

/-! Random evaluation of an AE-continuous path via countable dyadic
coordinates. This avoids assuming that joint evaluation on the uncountable
product path space is measurable. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian
open ProSto.Poisson

lemma brownian_dyadic_path_evaluation_measurable (n : ℕ) :
    Measurable (fun p : ℝ≥0 × (ℝ≥0 → ℝ) => p.2 (poissonDyadicUpper n p.1)) := by
  have hk : Measurable (fun p : ℝ≥0 × (ℝ≥0 → ℝ) => Nat.floor (p.1 * (2 : ℝ≥0)^n)) := by
    fun_prop
  have he : Measurable (fun p : ℕ × (ℝ≥0 → ℝ) =>
      p.2 (((p.1+1 : ℕ) : ℝ≥0)/2^n)) :=
    measurable_from_prod_countable_right (fun k => by
      change Measurable (fun f : ℝ≥0 → ℝ => f (((k+1 : ℕ) : ℝ≥0)/2^n))
      exact measurable_pi_apply _)
  exact he.comp (hk.prodMk measurable_snd)

/-- Laws of AE limits agree if every approximating law agrees. -/
lemma brownian_map_eq_of_ae_limits {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℕ → Ω → ℝ≥0∞ × ℝ) (x y : Ω → ℝ≥0∞ × ℝ)
    (hX : ∀ n, AEMeasurable (X n) P) (hY : ∀ n, AEMeasurable (Y n) P)
    (hx : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (x ω)))
    (hy : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (y ω)))
    (hmap : ∀ n, P.map (X n) = P.map (Y n)) : P.map x = P.map y := by
  have hxm := aemeasurable_of_tendsto_metrizable_ae' hX hx
  have hym := aemeasurable_of_tendsto_metrizable_ae' hY hy
  have hcx := tendstoInDistribution_of_ae_tendsto hX hxm hx
  have hcy := tendstoInDistribution_of_ae_tendsto hY hym hy
  have hcxy : TendstoInDistribution X atTop y (fun _ => P) P := by
    refine ⟨hX, hym, ?_⟩
    have he (n : ℕ) : (⟨P.map (X n), inferInstance⟩ : ProbabilityMeasure (ℝ≥0∞ × ℝ)) =
        ⟨P.map (Y n), inferInstance⟩ := Subtype.ext (hmap n)
    simpa only [he] using hcy.tendsto
  exact tendstoInDistribution_unique X hcx hcxy

/-- Actual random evaluation is AE measurable, derived from countable dyadic
coordinates and AE path continuity. -/
theorem brownian_random_path_evaluation_aemeasurable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (T : Ω → ℝ≥0∞) (hT : Measurable T)
    (Y : Ω → ℝ≥0 → ℝ) (hY : AEMeasurable Y P)
    (hc : ∀ᵐ ω ∂P, Continuous (Y ω))
    (u : ℝ≥0∞ → ℝ≥0) (hu : Measurable u) :
    AEMeasurable (fun ω => (T ω, Y ω (u (T ω)))) P := by
  apply aemeasurable_of_tendsto_metrizable_ae'
    (f := fun n ω => (T ω, Y ω (poissonDyadicUpper n (u (T ω)))))
  · intro n
    have he : Measurable (fun p : ℝ≥0∞ × (ℝ≥0 → ℝ) =>
        (p.1, p.2 (poissonDyadicUpper n (u p.1)))) :=
      measurable_fst.prodMk ((brownian_dyadic_path_evaluation_measurable n).comp
        ((hu.comp measurable_fst).prodMk measurable_snd))
    exact he.comp_aemeasurable (hT.aemeasurable.prodMk hY)
  · filter_upwards [hc] with ω hω
    exact tendsto_const_nhds.prodMk_nhds
      (hω.continuousAt.tendsto.comp (poissonDyadicUpper_tendsto _))

/-- Joint symmetry of a time and a whole path implies symmetry after evaluating
that path at a time measurably determined by the first coordinate. -/
theorem brownian_random_path_evaluation_symmetry {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (T : Ω → ℝ≥0∞) (hT : Measurable T) (Y : Ω → ℝ≥0 → ℝ)
    (hY : AEMeasurable Y P) (hc : ∀ᵐ ω ∂P, Continuous (Y ω))
    (u : ℝ≥0∞ → ℝ≥0) (hu : Measurable u)
    (hsym : P.map (fun ω => (T ω, Y ω)) =
      P.map (fun ω => (T ω, fun r => -Y ω r))) :
    P.map (fun ω => (T ω, Y ω (u (T ω)))) =
      P.map (fun ω => (T ω, -Y ω (u (T ω)))) := by
  let X (n : ℕ) (ω : Ω) := (T ω, Y ω (poissonDyadicUpper n (u (T ω))))
  let Z (n : ℕ) (ω : Ω) := (T ω, -Y ω (poissonDyadicUpper n (u (T ω))))
  let e (n : ℕ) : (ℝ≥0∞ × (ℝ≥0 → ℝ)) → ℝ≥0∞ × ℝ :=
    fun p => (p.1, p.2 (poissonDyadicUpper n (u p.1)))
  have he (n : ℕ) : Measurable (e n) := measurable_fst.prodMk
    ((brownian_dyadic_path_evaluation_measurable n).comp
      ((hu.comp measurable_fst).prodMk measurable_snd))
  have hneg : AEMeasurable (fun ω r => -Y ω r) P :=
    (Measurable.of_eval (fun r => (measurable_pi_apply r).neg)).comp_aemeasurable hY
  have hX (n : ℕ) : AEMeasurable (X n) P :=
    (he n).comp_aemeasurable (hT.aemeasurable.prodMk hY)
  have hZ (n : ℕ) : AEMeasurable (Z n) P :=
    (he n).comp_aemeasurable (hT.aemeasurable.prodMk hneg)
  apply brownian_map_eq_of_ae_limits P X Z _ _ hX hZ
  · filter_upwards [hc] with ω hω
    exact tendsto_const_nhds.prodMk_nhds (hω.continuousAt.tendsto.comp (poissonDyadicUpper_tendsto _))
  · filter_upwards [hc] with ω hω
    exact tendsto_const_nhds.prodMk_nhds ((hω.neg).continuousAt.tendsto.comp (poissonDyadicUpper_tendsto _))
  · intro n
    have hh := congrArg (fun μ => μ.map (e n)) hsym
    simpa only [AEMeasurable.map_map_of_aemeasurable (he n).aemeasurable
      (hT.aemeasurable.prodMk hY), AEMeasurable.map_map_of_aemeasurable
      (he n).aemeasurable (hT.aemeasurable.prodMk hneg), Function.comp_def] using hh
end ProSto.Brownian
