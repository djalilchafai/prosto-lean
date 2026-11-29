import ProSto.Poisson.InsuranceCompoundPoissonStrongLaw
import ProSto.Poisson.InsuranceCompoundPoissonCharacteristic
import ProSto.Poisson.PoissonCountMarginalFromArrivals

/-! Original insurance count/claim-array independence yields the actual
compound-sum characteristic function and its literal printed fluctuation.
The law, centering and characteristic exponent are derived from the source
model, not supplied as target contracts. -/
open MeasureTheory ProbabilityTheory Filter Complex
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Poisson

def insuranceCompoundPoissonFluctuation (E X : ℕ → Ω → ℝ)
    (rate mean : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.sqrt (t : ℝ) * (insuranceCompoundPoissonSum E X t ω / (t : ℝ) - mean * rate)

theorem insuranceCompoundPoissonFluctuation_measurable
    {Ω : Type*} [MeasurableSpace Ω] (E X : ℕ → Ω → ℝ)
    (hE : ∀ i, Measurable (E i)) (hX : ∀ i, Measurable (X i))
    (rate mean : ℝ) (t : ℝ≥0) :
    Measurable (insuranceCompoundPoissonFluctuation E X rate mean t) := by
  unfold insuranceCompoundPoissonFluctuation
  exact measurable_const.mul (((insuranceCompoundPoissonSum_measurable E X hE hX t).div_const t).sub_const _)

theorem InsurancePoissonRuinDriftModel.compound_sum_charFun
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E X : ℕ → Ω → ℝ} {rate mean second capital premium : ℝ}
    (h : InsurancePoissonRuinDriftModel P E X rate mean second capital premium)
    (t : ℝ≥0) (ξ : ℝ) :
    charFun (P.map (insuranceCompoundPoissonSum E X t)) ξ =
      Complex.exp ((rate * t : ℂ) * (charFun (P.map (X 0)) ξ - 1)) := by
  have hN : Measurable (fun ω => sourcePoissonCount (fun i => E i ω) t) :=
    (measurable_sourcePoissonCount t).comp (measurable_pi_iff.mpr h.wait_measurable)
  have hlaw := sourcePoisson_count_has_poisson_law P E h.wait_measurable rate h.rate_pos
    h.wait_law h.wait_independent t t.prop
  have hind : IndepFun (fun ω => sourcePoissonCount (fun i => E i ω) t)
      (fun ω i => X i ω) P :=
    (h.process_independent.comp measurable_id (measurable_pi_apply t)).symm
  convert! insuranceCompoundPoisson_charFun P _ hN _ hlaw X h.claim_measurable
    h.claim_independent h.claim_identical hind ξ using 1
  congr 1
  change (rate : ℂ) * (t : ℂ) * (charFun (P.map (X 0)) ξ - 1) =
    ((rate * (t : ℝ) : ℝ) : ℂ) * (charFun (P.map (X 0)) ξ - 1)
  rw [ofReal_mul]

theorem InsurancePoissonRuinDriftModel.compound_fluctuation_charFun
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E X : ℕ → Ω → ℝ} {rate mean second capital premium : ℝ}
    (h : InsurancePoissonRuinDriftModel P E X rate mean second capital premium)
    (t : ℝ≥0) (ht : 0 < t) (ξ : ℝ) :
    charFun (P.map (insuranceCompoundPoissonFluctuation E X rate mean t)) ξ =
      Complex.exp ((rate * t : ℂ) *
        (charFun (P.map (X 0)) (ξ / Real.sqrt t) - 1 -
          (mean : ℂ) * (ξ / Real.sqrt t) * I)) := by
  have hs : Real.sqrt (t : ℝ)^2 = (t : ℝ) := Real.sq_sqrt t.prop
  have hs0 : Real.sqrt (t : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ht)
  have ht0 : (t : ℝ) ≠ 0 := ne_of_gt ht
  let b : ℝ := -Real.sqrt (t : ℝ) * mean * rate
  have haff (z : ℝ) : Real.sqrt (t : ℝ) * (z/(t : ℝ) - mean*rate) =
      (Real.sqrt (t : ℝ))⁻¹ * z + b := by
    dsimp [b]
    field_simp [hs0, ht0]
    rw! [hs]
    ring
  have hmap : P.map (insuranceCompoundPoissonFluctuation E X rate mean t) =
      ((P.map (insuranceCompoundPoissonSum E X t)).map
        (fun z : ℝ => (Real.sqrt (t : ℝ))⁻¹ * z)).map (· + b) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop)
        (insuranceCompoundPoissonSum_measurable E X h.wait_measurable h.claim_measurable t)]
    congr 1
    funext ω
    exact haff _
  rw [hmap, charFun_map_add_const, charFun_map_mul, h.compound_sum_charFun,
    ← Complex.exp_add]
  have hu : (Real.sqrt (t : ℝ))⁻¹ * ξ = ξ / Real.sqrt t := by ring
  rw [hu]
  congr 1
  simp only [Real.inner_apply, ofReal_mul]
  dsimp [b]
  push_cast
  have hsC : (Real.sqrt (t : ℝ) : ℂ)^2 = (t : ℂ) := by exact_mod_cast hs
  have hsn : (Real.sqrt (t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs0
  field_simp
  <;> ring_nf
  <;> simp_all

end ProSto.Poisson
