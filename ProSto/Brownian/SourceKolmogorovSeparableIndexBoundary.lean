import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! A countable metric index space and a real-valued field satisfying the printed
moment exponents p=2, ε=1, with no continuous modification. This isolates the
missing geometric assumption in the metric-index footnote at lines 1490–1492. -/

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Brownian

private abbrev Mark (n : ℕ) := Fin ((n+1)^2)

/-- The center together with a finite collection of marks in each shrinking layer. -/
structure KolmogorovStarTime where
  code : Option ((n : ℕ) × Mark n)
  deriving DecidableEq

instance : Countable KolmogorovStarTime :=
  Function.Injective.countable (f := KolmogorovStarTime.code) fun ⟨_⟩ ⟨_⟩ h => by simpa using h

private def radius (a : KolmogorovStarTime) : ℝ :=
  match a.code with
  | none => 0
  | some ⟨n,_⟩ => 1/((n : ℝ)+1)

private theorem radius_nonneg (a : KolmogorovStarTime) : 0 ≤ radius a := by
  rcases a with ⟨_ | ⟨n,i⟩⟩
  · rfl
  · dsimp [radius]; positivity

instance : MetricSpace KolmogorovStarTime where
  dist a b := if a=b then 0 else radius a + radius b
  dist_self _ := by simp
  dist_comm a b := by
    by_cases h : a=b
    · subst b; rfl
    · simp [h, Ne.symm h, add_comm]
  dist_triangle a b c := by
    by_cases h : a=b
    · subst b; simp
    by_cases k : b=c
    · subst c; simp
    by_cases l : a=c
    · subst c; simp [h, k]; linarith [radius_nonneg a,radius_nonneg b]
    · simp [h,k,l]; linarith [radius_nonneg b]
  eq_of_dist_eq_zero := by
    intro a b hab
    by_contra h
    rw [ite_eq_right_iff.mpr (fun e => (h e).elim)] at hab
    obtain ⟨_ | ⟨n,i⟩⟩ := a <;> obtain ⟨_ | ⟨m,j⟩⟩ := b
    · exact h rfl
    all_goals dsimp [radius] at hab; exact (ne_of_gt (by positivity)) hab

abbrev KolmogorovStarSample := (n : ℕ) → Fin ((n+1)^2)

private def markLaw (n : ℕ) : Measure (Mark n) := Measure.uniformOfFinset Finset.univ
private instance (n : ℕ) : IsProbabilityMeasure (markLaw n) := by
  constructor
  classical
  rw [markLaw, Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true]
  exact ENNReal.div_self (by simp) (by simp)

def kolmogorovStarProbability : Measure KolmogorovStarSample := Measure.infinitePi markLaw
instance : IsProbabilityMeasure kolmogorovStarProbability :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi markLaw))

/-- Exactly one mark per layer is active on every sample. -/
def kolmogorovStarField (a : KolmogorovStarTime) (ω : KolmogorovStarSample) : ℝ :=
  match a.code with
  | none => 0
  | some ⟨n,i⟩ => if ω n=i then 1 else 0

private theorem measurable_star (a : KolmogorovStarTime) : Measurable (kolmogorovStarField a) := by
  rcases a with ⟨_ | ⟨n,i⟩⟩
  · exact measurable_const
  · exact Measurable.ite (((measurable_pi_apply n) (measurableSet_singleton i)) : MeasurableSet _)
      measurable_const measurable_const

private theorem star_values (a : KolmogorovStarTime) (ω : KolmogorovStarSample) :
    kolmogorovStarField a ω = 0 ∨ kolmogorovStarField a ω = 1 := by
  rcases a with ⟨_ | ⟨n,i⟩⟩
  · exact .inl rfl
  · dsimp [kolmogorovStarField]; split <;> simp

private theorem star_integrable (a : KolmogorovStarTime) :
    Integrable (kolmogorovStarField a) kolmogorovStarProbability := by
  apply (integrable_const (μ := kolmogorovStarProbability) (1 : ℝ)).mono' (measurable_star a).aestronglyMeasurable
  filter_upwards with ω
  rcases star_values a ω with h | h <;> simp [h]

private theorem star_mean (a : KolmogorovStarTime) :
    (∫ ω, kolmogorovStarField a ω ∂kolmogorovStarProbability) = radius a ^ 2 := by
  rcases a with ⟨_ | ⟨n,i⟩⟩
  · simp [kolmogorovStarField,radius]
  · have hl := (measurePreserving_eval_infinitePi markLaw n).hasLaw
    have eq : (∫ ω, kolmogorovStarField ⟨some ⟨n,i⟩⟩ ω ∂kolmogorovStarProbability) =
        ∫ x, ({i} : Set (Mark n)).indicator (fun _ => (1 : ℝ)) x ∂markLaw n :=
      by
        simpa only [kolmogorovStarField, kolmogorovStarProbability, Function.comp_def, Set.indicator_apply,
          Set.mem_singleton_iff, Function.eval] using
          hl.integral_comp (f := ({i} : Set (Mark n)).indicator (fun _ => (1:ℝ)))
            ((measurable_const.indicator (measurableSet_singleton i)).aestronglyMeasurable)
    rw [eq,integral_indicator_const _ (measurableSet_singleton i), smul_eq_mul, mul_one, Measure.real, markLaw,
      Measure.uniformOfFinset_apply_singleton]
    simp [Fintype.card_fin, radius, ENNReal.toReal_inv]
    rw [ENNReal.toReal_add (a := (n : ℝ≥0∞)) (b := 1) (by finiteness) (by simp)]
    simp

/-- All sections are measurable, the target is the real line, the index is a
separable metric space, and the original moment bound holds globally with c=1.
Every modification has discontinuous sample paths almost surely. -/
theorem kolmogorov_separable_index_counterexample :
    SeparableSpace KolmogorovStarTime ∧
    (∀ t, Measurable (kolmogorovStarField t)) ∧
    (∀ s t, Integrable (fun ω => ‖kolmogorovStarField s ω-kolmogorovStarField t ω‖^2)
        kolmogorovStarProbability ∧
      (∫ ω, ‖kolmogorovStarField s ω-kolmogorovStarField t ω‖^2 ∂kolmogorovStarProbability) ≤
        dist s t ^ 2) ∧
    ∀ Y : KolmogorovStarTime → KolmogorovStarSample → ℝ,
      (∀ t, Y t =ᵐ[kolmogorovStarProbability] kolmogorovStarField t) →
      ∀ᵐ ω ∂kolmogorovStarProbability, ¬ Continuous (fun t => Y t ω) := by
  refine ⟨inferInstance,measurable_star,fun s t => ?_,fun Y hY => ?_⟩
  · have hb (ω : KolmogorovStarSample) :
        ‖kolmogorovStarField s ω-kolmogorovStarField t ω‖^2 ≤
        kolmogorovStarField s ω + kolmogorovStarField t ω := by
      rcases star_values s ω with hs | hs <;> rcases star_values t ω with ht | ht <;> norm_num [hs,ht]
    have hi := (star_integrable s).add (star_integrable t)
    have hi' := hi.mono' (f := fun ω => ‖kolmogorovStarField s ω-kolmogorovStarField t ω‖^2)
      (by exact (((measurable_star s).sub (measurable_star t)).norm.pow_const 2).aestronglyMeasurable)
      (ae_of_all _ (fun ω => by simpa only [Pi.add_apply, Real.norm_eq_abs, abs_pow, abs_abs] using hb ω))
    refine ⟨hi', ?_⟩
    by_cases h : s=t
    · subst t; simp
    · have H := integral_mono hi' hi hb
      simp only [Pi.add_apply] at H
      rw [integral_add (star_integrable s) (star_integrable t), star_mean s, star_mean t] at H
      apply H.trans
      change _ ≤ (if s=t then 0 else radius s + radius t)^2
      rw [ite_eq_right_iff.mpr (fun e => (h e).elim)]
      nlinarith [mul_nonneg (radius_nonneg s) (radius_nonneg t)]
  · filter_upwards [ae_all_iff.mpr hY] with ω hω
    intro hcont
    let center : KolmogorovStarTime := ⟨none⟩
    let points (n : ℕ) : KolmogorovStarTime := ⟨some ⟨n,ω n⟩⟩
    have ht : Tendsto points atTop (𝓝 center) := by
      rw [tendsto_iff_dist_tendsto_zero]
      simpa [points,center,dist,radius] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hlim := (hcont.tendsto center).comp ht
    simp [Function.comp_def,hω,points,center,kolmogorovStarField] at hlim

end ProSto.Brownian
