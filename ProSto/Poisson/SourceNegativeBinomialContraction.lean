import ProSto.Poisson.GeoExpFullSourceTheorem
import ProSto.Poisson.GammaConvolutionLaw
import Mathlib.Probability.Independence.CharacteristicFunction

/-! Contraction of the positive-support negative-binomial laws. The index m
below represents m+1 independent summands and hence strictly positive shape. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section
namespace ProSto.Poisson

/-- The (m+1)-fold convolution of a probability on the real line. -/
def positiveConvolutionPower (μ : ProbabilityMeasure ℝ) : ℕ → ProbabilityMeasure ℝ
  | 0 => μ
  | m+1 => ⟨(positiveConvolutionPower μ m : Measure ℝ).conv μ,inferInstance⟩

theorem positiveConvolutionPower_charFun (μ : ProbabilityMeasure ℝ) (m : ℕ) (ξ : ℝ) :
    charFun (positiveConvolutionPower μ m : Measure ℝ) ξ = charFun (μ : Measure ℝ) ξ ^ (m+1) := by
  induction m with
  | zero => simp [positiveConvolutionPower]
  | succ m ih =>
    change charFun ((positiveConvolutionPower μ m : Measure ℝ).conv μ) ξ = _
    rw [charFun_conv,ih, pow_succ _ (m+1)]

theorem geoexp_gamma_convolution_power (rate : ℝ) (hr : 0<rate) (m : ℕ) :
    (positiveConvolutionPower (sourceExponentialProbabilityLaw rate hr) m : Measure ℝ) =
      gammaMeasure ((m:ℝ)+1) rate := by
  induction m with
  | zero => simp [positiveConvolutionPower,sourceExponentialProbabilityLaw,expMeasure]
  | succ m ih =>
    change (positiveConvolutionPower _ m : Measure ℝ).conv (expMeasure rate) = _
    rw [ih,gammaMeasure_conv_expMeasure m rate hr]
    congr 1
    push_cast
    ring

/-- Real representation of the source's positive-integer geometric law. -/
def geoexpPositiveGeometricLaw (p : unitInterval) : ProbabilityMeasure ℝ :=
  ⟨((geometricMeasure p).map Nat.succ).map (fun k : ℕ => (k:ℝ)),
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance⟩

private theorem positiveConvolutionPower_scale (μ : ProbabilityMeasure ℝ) (d : ℝ) (m : ℕ) :
    (positiveConvolutionPower μ m : Measure ℝ).map (fun x => x/d) =
      (positiveConvolutionPower (μ.map (fun x => x/d)) m : Measure ℝ) := by
  have hm : Measurable (fun x : ℝ => x/d) := measurable_id.div_const _
  have eq : ((μ.map (fun x => x/d)) : Measure ℝ) = (μ:Measure ℝ).map (fun x => x/d) :=
    rfl
  induction m with
  | zero => exact eq.symm
  | succ m ih =>
    let L : ℝ →+ ℝ := { toFun := fun x => x/d, map_zero' := zero_div _, map_add' := fun a b => add_div _ _ _ }
    change ((positiveConvolutionPower μ m : Measure ℝ).conv μ).map L =
      (positiveConvolutionPower _ m : Measure ℝ).conv _
    rw [Measure.map_conv_addMonoidHom L hm]
    change ((positiveConvolutionPower μ m : Measure ℝ).map (fun x => x/d)).conv _ = _
    rw [ih,eq]
    rfl

theorem geoexp_negative_binomial_contraction (p : ℕ → unitInterval)
    (hp : ∀ n, 0 < (p n:ℝ)) (hp' : ∀ n, (p n:ℝ)<1)
    (rate : ℝ) (hr : 0<rate)
    (hlim : Tendsto (fun n : ℕ => ((n:ℝ)+1)*(p n:ℝ)) atTop (𝓝 rate)) (m : ℕ) :
    Tendsto (fun n : ℕ => (positiveConvolutionPower (geoexpPositiveGeometricLaw (p n)) m).map
      (fun x => x/((n:ℝ)+1))) atTop (𝓝 (positiveConvolutionPower (sourceExponentialProbabilityLaw rate hr) m)) := by
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  intro ξ
  have he (n : ℕ) : (geoexpPositiveGeometricLaw (p n)).map (fun x => x/((n:ℝ)+1)) =
      (sourceScaledPositiveGeometric (p n) (n+1)).toProbabilityMeasure := by
    apply Subtype.ext
    change (((geometricMeasure (p n)).map Nat.succ).map (fun k : ℕ => (k:ℝ))).map _ = sourceScaledPositiveGeometric (p n) (n+1)
    rw [Measure.map_map (by fun_prop) (by fun_prop),sourceScaledPositiveGeometric_eq_positive_law]
    simp [Function.comp_def,Nat.cast_succ]
  have h := (sourceScaledPositiveGeometric_charFun_tendsto p hp hp' rate hr hlim ξ).pow (m+1)
  rw [positiveConvolutionPower_charFun]
  apply h.congr
  intro n
  rw [ProbabilityMeasure.toMeasure_map,positiveConvolutionPower_scale,he,
    positiveConvolutionPower_charFun,Measure.coe_toProbabilityMeasure]

/-- The rescaled sum of the original within-row independent positive geometric
waiting times has the (m+1)-fold negative-binomial law before scaling. -/
theorem geoexp_iid_sum_negative_binomial_limit {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (m : ℕ)
    (p : ℕ → unitInterval) (hp : ∀ n, 0 < (p n:ℝ)) (hp' : ∀ n, (p n:ℝ)<1)
    (rate : ℝ) (hr : 0<rate)
    (hlim : Tendsto (fun n : ℕ => ((n:ℝ)+1)*(p n:ℝ)) atTop (𝓝 rate))
    (X : ℕ → Fin (m+1) → Ω → ℕ) (hm : ∀ n i, Measurable (X n i))
    (hi : ∀ n, iIndepFun (X n) P)
    (hl : ∀ n i, P.map (X n i) = (geometricMeasure (p n)).map Nat.succ) :
    let S := fun n ω => ∑ i, (X n i ω : ℝ)
    (∀ n, P.map (S n) = (positiveConvolutionPower (geoexpPositiveGeometricLaw (p n)) m : Measure ℝ)) ∧
    (positiveConvolutionPower (sourceExponentialProbabilityLaw rate hr) m : Measure ℝ) =
      gammaMeasure ((m:ℝ)+1) rate ∧
    Tendsto (fun n : ℕ => (P.map (fun ω => S n ω/((n:ℝ)+1))).toProbabilityMeasure) atTop
      (𝓝 (positiveConvolutionPower (sourceExponentialProbabilityLaw rate hr) m)) := by
  intro S
  let Y := fun n i ω => (X n i ω : ℝ)
  have hY n i : Measurable (Y n i) := (measurable_of_countable (fun k : ℕ => (k:ℝ))).comp (hm n i)
  have hS n : Measurable (S n) := Finset.measurable_fun_sum _ (fun i _ => hY n i)
  have laws (n : ℕ) : P.map (S n) = (positiveConvolutionPower (geoexpPositiveGeometricLaw (p n)) m : Measure ℝ) := by
    have ind : iIndepFun (Y n) P := (hi n).comp (fun _ (k : ℕ) => (k:ℝ)) (fun _ => measurable_of_countable _)
    have he i : P.map (Y n i) = (geoexpPositiveGeometricLaw (p n) : Measure ℝ) := by
      change P.map ((fun k : ℕ => (k:ℝ)) ∘ X n i) = _
      rw [← Measure.map_map (measurable_of_countable _) (hm n i),hl]
      rfl
    apply Measure.ext_of_charFun
    funext ξ
    have hh := congrFun (ind.charFun_map_fun_sum_eq_prod (fun i => (hY n i).aemeasurable)) ξ
    simp only [he] at hh
    simpa [S,Y,positiveConvolutionPower_charFun] using hh
  refine ⟨laws,geoexp_gamma_convolution_power rate hr m,?_⟩
  apply (geoexp_negative_binomial_contraction p hp hp' rate hr hlim m).congr
  intro n
  apply Subtype.ext
  change (positiveConvolutionPower _ _ : Measure ℝ).map (fun x => x/((n:ℝ)+1)) = _
  rw [← laws n,Measure.map_map (by fun_prop) (hS n)]
  rfl

end ProSto.Poisson
