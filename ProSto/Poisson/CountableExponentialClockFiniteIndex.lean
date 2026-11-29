import ProSto.Poisson.CountableExponentialClockArbitraryIndex
import ProSto.Poisson.ExponentialLawFromSurvival
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Finite exponential clock families

Source: `ch-poisson.tex`, Lemma `exp-compet`, lines 1832–1867. The section
calculation follows the density times product of survival tails in the source.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ProSto.Poisson

/-- A finite nonempty index type is canonically reindexed by `Fin |E|`. This
is the exact finite reduction; the arbitrary finite-cardinality competition
law remains a separate induction/assembly from the two-clock theorem. -/
noncomputable def finiteClockIndexEquivFin (E : Type*) [Fintype E] :
    Fin (Fintype.card E) ≃ E := (Fintype.equivFin E).symm

/-- A finite nonempty type is equivalent to `Fin (n+1)`, retaining its exact
cardinality. -/
noncomputable def finiteClockEquivFinSucc (E : Type*) [Fintype E] [Nonempty E] :
    E ≃ Fin (Fintype.card E - 1 + 1) := by
  have hcard : Fintype.card E - 1 + 1 = Fintype.card E :=
    Nat.sub_add_cancel (Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr ‹Nonempty E›))
  exact (Fintype.equivFin E).trans (Equiv.cast (congrArg Fin hcard.symm))

/-- The `Fin n` complement of a distinguished point in `Fin (n+1)`. -/
noncomputable def finiteClockOtherIndexEquiv {n : ℕ} (z : Fin (n + 1)) :
    Fin n ≃ {i : Fin (n + 1) // i ≠ z} :=
  Equiv.ofBijective (fun j => ⟨z.succAbove j, Fin.succAbove_ne z j⟩) ⟨
    (fun a b hab => (Fin.succAboveEmb z).injective (congrArg Subtype.val hab)),
    (fun ⟨i, hi⟩ => by
      obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hi
      exact ⟨j, Subtype.ext hj⟩)⟩

/-- Splitting off one coordinate rewrites the total finite rate as its rate
plus the sum over the remaining coordinates. -/
theorem finite_rates_sum_split {n : ℕ} (rates : Fin (n + 1) → ℝ)
    (z : Fin (n + 1)) :
    (∑ i, rates i) = rates z + ∑ j : Fin n, rates (z.succAbove j) := by
  have hOther :
      (∑ j : Fin n, rates (z.succAbove j)) =
        ∑ i ∈ Finset.univ.erase z, rates i := by
    calc
      (∑ j : Fin n, rates (z.succAbove j)) =
          ∑ i : {i : Fin (n + 1) // i ≠ z}, rates i.1 :=
        Fintype.sum_equiv (finiteClockOtherIndexEquiv z)
          (fun j => rates (z.succAbove j)) (fun i => rates i.1) (fun _ => rfl)
      _ = ∑ i ∈ Finset.univ.erase z, rates i := by
        symm
        exact Finset.sum_subtype (Finset.univ.erase z) (by
          intro i
          simp) rates
  calc
    (∑ i, rates i) = rates z + ∑ i ∈ Finset.univ.erase z, rates i :=
      (Finset.add_sum_erase Finset.univ rates (Finset.mem_univ z)).symm
    _ = rates z + ∑ j : Fin n, rates (z.succAbove j) := by rw [← hOther]

/-- The finite infimum is exactly the infimum after the canonical `Fin` list. -/
theorem finiteIndexedClockMinimumENNReal_eq_reindexed
    {E Ω : Type*} [Fintype E] (V : E → Ω → ℝ) (ω : Ω) :
    indexedClockMinimumENNReal V ω =
      ⨅ i : Fin (Fintype.card E), ENNReal.ofReal
        (V (finiteClockIndexEquivFin E i) ω) := by
  unfold indexedClockMinimumENNReal
  symm
  exact (finiteClockIndexEquivFin E).iInf_congr (fun i => rfl)

/-- A finite total rate is unchanged by reindexing the family by `Fin`. -/
theorem finiteClockRates_sum_eq_reindexed
    {E : Type*} [Fintype E] (rates : E → ℝ) :
    (∑ z, rates z) =
      ∑ i : Fin (Fintype.card E), rates (finiteClockIndexEquivFin E i) := by
  have h := (finiteClockIndexEquivFin E).tsum_eq rates
  simpa using h.symm

/-- The product of finite exponential survival tails is the survival tail at
the sum rate. This is the finite-product counterpart of the product-limit
calculation in the source proof. -/
theorem finite_exponential_survival_product
    {E : Type*} [Fintype E] (rates : E → ℝ)
    (hRates : ∀ z, 0 < rates z) {t : ℝ} (ht : 0 ≤ t) :
    (∏ z, ProbabilityTheory.expMeasure (rates z) (Ioi t)) =
      ENNReal.ofReal (Real.exp (-t * ∑ z, rates z)) := by
  have hprod : (∏ z, ProbabilityTheory.expMeasure (rates z) (Ioi t)) =
      ∏ z, ENNReal.ofReal (Real.exp (-(rates z * t))) := by
    apply Finset.prod_congr rfl
    intro z hz
    calc
      ProbabilityTheory.expMeasure (rates z) (Ioi t) =
          ENNReal.ofReal (Real.exp (-rates z * t)) :=
        ExponentialMeasureMemoryless.expMeasure_tail_formula (rates z)
          (hRates z) t ht
      _ = ENNReal.ofReal (Real.exp (-(rates z * t))) := by
        congr 2
        ring
  rw [hprod, ← ENNReal.ofReal_prod_of_nonneg]
  · congr 1
    rw [← Real.exp_sum]
    congr 1
    calc
      (∑ z, -(rates z * t)) = ∑ z, (-t) * rates z := by
        apply Finset.sum_congr rfl
        intro z hz
        ring
      _ = ∑ z, rates z * (-t) := by
        apply Finset.sum_congr rfl
        intro z hz
        ring
      _ = (∑ z, rates z) * (-t) := by rw [Finset.sum_mul]
      _ = -t * ∑ z, rates z := by ring
  · intro z hz
    exact Real.exp_nonneg _

/-- Section formula for the strict-winner event in a finite product law.
The distinguished coordinate is split off by Mathlib's `piFinSuccAbove`
measure-preserving equivalence; the remaining section is the finite product
of survival tails, as in the source proof. -/
theorem finite_clock_winner_section_lintegral
    {n : ℕ} (rates : Fin (n + 1) → ℝ)
    (hRates : ∀ i, 0 < rates i) (z : Fin (n + 1)) (t : ℝ) :
    (Measure.pi (fun i : Fin (n + 1) => expMeasure (rates i)))
      {v | t ≤ v z ∧ ∀ j : Fin n, v z < v (z.succAbove j)} =
      ∫⁻ x, (if t ≤ x then
        ∏ j : Fin n, expMeasure (rates (z.succAbove j)) (Ioi x) else 0)
        ∂expMeasure (rates z) := by
  let μ : Fin (n + 1) → Measure ℝ := fun i => expMeasure (rates i)
  let α : Fin (n + 1) → Type := fun _ => ℝ
  letI : ∀ i, IsProbabilityMeasure (μ i) := fun i =>
    ProbabilityTheory.isProbabilityMeasure_expMeasure (hRates i)
  letI : ∀ i, SigmaFinite (μ i) := fun i => inferInstance
  letI : SFinite (Measure.pi fun j : Fin n => μ (z.succAbove j)) := inferInstance
  let S : Set (ℝ × (Fin n → ℝ)) :=
    {p | t ≤ p.1 ∧ ∀ j : Fin n, p.1 < p.2 j}
  have hS : MeasurableSet S := by
    have hT : MeasurableSet {p : ℝ × (Fin n → ℝ) | t ≤ p.1} := by
      exact measurableSet_le measurable_const measurable_fst
    have hQ : MeasurableSet {p : ℝ × (Fin n → ℝ) | ∀ j : Fin n, p.1 < p.2 j} := by
      rw [Set.setOf_forall]
      exact MeasurableSet.iInter fun j =>
        measurableSet_lt measurable_fst ((measurable_pi_apply j).comp measurable_snd)
    change MeasurableSet
      ({p : ℝ × (Fin n → ℝ) | t ≤ p.1} ∩
        {p : ℝ × (Fin n → ℝ) | ∀ j : Fin n, p.1 < p.2 j})
    exact hT.inter hQ
  have hsection (x : ℝ) :
      (Measure.pi fun j : Fin n => μ (z.succAbove j)) (Prod.mk x ⁻¹' S) =
        if t ≤ x then ∏ j : Fin n, μ (z.succAbove j) (Ioi x) else 0 := by
    by_cases htx : t ≤ x
    · have hpre : Prod.mk x ⁻¹' S = Set.univ.pi (fun _ : Fin n => Ioi x) := by
        ext w
        simp [S, htx]
      rw [hpre, Measure.pi_pi]
      simp [htx]
    · have hpre : Prod.mk x ⁻¹' S = ∅ := by
        ext w
        simp [S, htx]
      rw [hpre]
      simp [htx]
  let e := MeasurableEquiv.piFinSuccAbove α z
  have hImage :
      (e ⁻¹' S) = {v : (i : Fin (n + 1)) → ℝ |
        t ≤ v z ∧ ∀ j : Fin n, v z < v (z.succAbove j)} := by
    change {v : (i : Fin (n + 1)) → ℝ | (v z, z.removeNth v) ∈ S} = _
    ext v
    simp [S, Fin.removeNth_apply]
  calc
    (Measure.pi μ) {v | t ≤ v z ∧ ∀ j : Fin n, v z < v (z.succAbove j)} =
        ((μ z).prod (Measure.pi fun j : Fin n => μ (z.succAbove j))) S := by
          rw [← (MeasureTheory.measurePreserving_piFinSuccAbove μ z).measure_preimage
            hS.nullMeasurableSet]
          rw [hImage]
    _ = ∫⁻ x, (Measure.pi fun j : Fin n => μ (z.succAbove j))
        (Prod.mk x ⁻¹' S) ∂μ z := Measure.prod_apply hS
    _ = ∫⁻ x, (if t ≤ x then
        ∏ j : Fin n, μ (z.succAbove j) (Ioi x) else 0) ∂μ z := by
          apply lintegral_congr_ae
          filter_upwards with x
          exact hsection x
    _ = ∫⁻ x, (if t ≤ x then
        ∏ j : Fin n, expMeasure (rates (z.succAbove j)) (Ioi x) else 0)
        ∂expMeasure (rates z) := by rfl

/-- The same finite section calculation applies to independent clocks on any
probability space, through the finite product law supplied by independence. -/
theorem finite_clock_winner_event_eq_section_lintegral
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (rates : Fin (n + 1) → ℝ)
    (hRates : ∀ i, 0 < rates i) (V : Fin (n + 1) → Ω → ℝ)
    (hLaw : ∀ i, HasLaw (V i) (expMeasure (rates i)) P)
    (hIndep : iIndepFun V P) (z : Fin (n + 1)) (t : ℝ) :
    P {ω | t ≤ V z ω ∧ ∀ j : Fin n, V z ω < V (z.succAbove j) ω} =
      ∫⁻ x, (if t ≤ x then
        ∏ j : Fin n, expMeasure (rates (z.succAbove j)) (Ioi x) else 0)
        ∂expMeasure (rates z) := by
  let μ : Fin (n + 1) → Measure ℝ := fun i => expMeasure (rates i)
  letI : ∀ i, IsProbabilityMeasure (μ i) := fun i =>
    ProbabilityTheory.isProbabilityMeasure_expMeasure (hRates i)
  have hJoint : HasLaw (fun ω i => V i ω) (Measure.pi μ) P :=
    hIndep.hasLaw_pi hLaw
  have hEvent : MeasurableSet
      {v : Fin (n + 1) → ℝ | t ≤ v z ∧ ∀ j : Fin n, v z < v (z.succAbove j)} := by
    have hFirst : MeasurableSet {v : Fin (n + 1) → ℝ | t ≤ v z} := by
      exact measurableSet_le measurable_const ((measurable_pi_apply z))
    have hRest : MeasurableSet
        {v : Fin (n + 1) → ℝ | ∀ j : Fin n, v z < v (z.succAbove j)} := by
      rw [Set.setOf_forall]
      exact MeasurableSet.iInter fun j =>
        measurableSet_lt (measurable_pi_apply z) (measurable_pi_apply (z.succAbove j))
    change MeasurableSet
      ({v : Fin (n + 1) → ℝ | t ≤ v z} ∩
        {v : Fin (n + 1) → ℝ | ∀ j : Fin n, v z < v (z.succAbove j)})
    exact hFirst.inter hRest
  calc
    P {ω | t ≤ V z ω ∧ ∀ j : Fin n, V z ω < V (z.succAbove j) ω} =
        (Measure.pi μ)
          {v : Fin (n + 1) → ℝ | t ≤ v z ∧ ∀ j : Fin n, v z < v (z.succAbove j)} := by
            exact hJoint.measure_eq hEvent
    _ = ∫⁻ x, (if t ≤ x then
        ∏ j : Fin n, expMeasure (rates (z.succAbove j)) (Ioi x) else 0)
        ∂expMeasure (rates z) :=
          finite_clock_winner_section_lintegral rates hRates z t

/-- Evaluation of the finite section integral by the density of the
exponential law. This is the finite-product instance of the density-times-tail
calculation in the course proof. -/
theorem finite_clock_section_lintegral_eq_ofReal
    (rate : ℝ) (otherRates : Fin n → ℝ) (t : ℝ)
    (hRate : 0 < rate) (hOther : ∀ j, 0 < otherRates j) (ht : 0 ≤ t) :
    (∫⁻ x, (if t ≤ x then
      ∏ j : Fin n, expMeasure (otherRates j) (Ioi x) else 0) ∂expMeasure rate) =
      ENNReal.ofReal (∫ x in Ioi t,
        rate * Real.exp (-(rate + ∑ j, otherRates j) * x)) := by
  let total : ℝ := rate + ∑ j, otherRates j
  let q : ℝ → ℝ≥0∞ := fun x =>
    if t ≤ x then ENNReal.ofReal (Real.exp (-(∑ j, otherRates j) * x)) else 0
  have hq : Measurable q := by
    dsimp [q]
    exact Measurable.ite (measurableSet_le measurable_const measurable_id)
      (by fun_prop) measurable_const
  have hq_eq (x : ℝ) :
      (if t ≤ x then ∏ j : Fin n, expMeasure (otherRates j) (Ioi x) else 0) = q x := by
    by_cases htx : t ≤ x
    · have hx : 0 ≤ x := le_trans ht htx
      have hprod := finite_exponential_survival_product otherRates hOther hx
      simp [q, htx, hprod, mul_comm]
    · simp [q, htx]
  have hpdf_meas : Measurable (ProbabilityTheory.gammaPDF 1 rate) := by
    change Measurable (fun x => ENNReal.ofReal
      (ProbabilityTheory.gammaPDFReal 1 rate x))
    exact ENNReal.measurable_ofReal.comp
      (ProbabilityTheory.measurable_gammaPDFReal 1 rate)
  have hpdf (x : ℝ) :
      ProbabilityTheory.gammaPDF 1 rate x = ENNReal.ofReal
        (if 0 ≤ x then rate * Real.exp (-(rate * x)) else 0) := by
    by_cases hx : 0 ≤ x
    · rw [ProbabilityTheory.gammaPDF_of_nonneg hx]
      simp [hx, Real.Gamma_one]
    · have hx' : x < 0 := lt_of_not_ge hx
      rw [ProbabilityTheory.gammaPDF_of_neg hx']
      simp [hx]
  let f : ℝ → ℝ := fun x => if t ≤ x then rate * Real.exp (-total * x) else 0
  have hfmeas : Measurable f := by
    dsimp [f]
    exact Measurable.ite (measurableSet_le measurable_const measurable_id)
      (by fun_prop) measurable_const
  have hprodPdf (x : ℝ) :
      ProbabilityTheory.gammaPDF 1 rate x * q x = ENNReal.ofReal (f x) := by
    by_cases htx : t ≤ x
    · have hx : 0 ≤ x := le_trans ht htx
      rw [hpdf x]
      simp only [if_pos hx, q, if_pos htx, f, if_pos htx]
      rw [← ENNReal.ofReal_mul'
        (show 0 ≤ Real.exp (-(∑ j, otherRates j) * x) from by positivity)]
      apply congrArg ENNReal.ofReal
      calc
        rate * Real.exp (-(rate * x)) * Real.exp (-(∑ j, otherRates j) * x) =
          rate * (Real.exp (-(rate * x)) * Real.exp (-(∑ j, otherRates j) * x)) := by ring
        _ = rate * Real.exp (-(rate * x) + (-(∑ j, otherRates j) * x)) := by
          rw [← Real.exp_add]
        _ = rate * Real.exp (-total * x) := by
          congr 2
          dsimp [total]
          ring
    · simp [q, f, htx]
  have hsumNonneg : 0 ≤ ∑ j, otherRates j := Finset.sum_nonneg fun j hj => (hOther j).le
  have htotalPos : 0 < total := by dsimp [total]; linarith
  have hfIntegrableOn :
      IntegrableOn (fun x : ℝ => rate * Real.exp (-total * x)) (Ioi t) := by
    have hExp : IntegrableOn (fun x : ℝ => Real.exp (-total * x)) (Ioi t) :=
      integrableOn_exp_mul_Ioi (a := -total) (by linarith) t
    simpa [IntegrableOn, mul_comm] using hExp.const_mul rate
  have hfIntegrable : Integrable f := by
    have hIci : IntegrableOn (fun x : ℝ => rate * Real.exp (-total * x)) (Ici t) :=
      (integrableOn_Ici_iff_integrableOn_Ioi).2 hfIntegrableOn
    have hind : f = (Ici t).indicator
        (fun x : ℝ => rate * Real.exp (-total * x)) := by
      funext x
      by_cases htx : t ≤ x <;> simp [f, htx, mem_Ici]
    rw [hind]
    exact (integrable_indicator_iff measurableSet_Ici).2 hIci
  have hfNonneg : 0 ≤ᵐ[volume] f := by
    filter_upwards with x
    dsimp [f]
    split_ifs <;> positivity
  rw [show (fun x => if t ≤ x then
      ∏ j : Fin n, expMeasure (otherRates j) (Ioi x) else 0) = q from by
        funext x
        exact hq_eq x]
  rw [ProbabilityTheory.expMeasure, ProbabilityTheory.gammaMeasure]
  rw [MeasureTheory.lintegral_withDensity_eq_lintegral_mul volume hpdf_meas hq]
  calc
    (∫⁻ x, ProbabilityTheory.gammaPDF 1 rate x * q x ∂volume) =
        ∫⁻ x, ENNReal.ofReal (f x) ∂volume := by
          apply lintegral_congr_ae
          exact Filter.Eventually.of_forall hprodPdf
    _ = ENNReal.ofReal (∫ x, f x ∂volume) :=
          (ofReal_integral_eq_lintegral_ofReal hfIntegrable hfNonneg).symm
    _ = ENNReal.ofReal (∫ x in Ioi t, rate * Real.exp (-total * x)) := by
          congr 1
          have hind : f = (Ici t).indicator
              (fun x : ℝ => rate * Real.exp (-total * x)) := by
            funext x
            by_cases htx : t ≤ x <;> simp [f, htx, mem_Ici]
          rw [hind, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]

/-- Closed form of the finite section: its total exponential rate is the
distinguished rate plus the finite sum of all remaining rates. -/
theorem finite_clock_section_lintegral_formula
    (rate : ℝ) (otherRates : Fin n → ℝ) (t : ℝ)
    (hRate : 0 < rate) (hOther : ∀ j, 0 < otherRates j) (ht : 0 ≤ t) :
    (∫⁻ x, (if t ≤ x then
      ∏ j : Fin n, expMeasure (otherRates j) (Ioi x) else 0) ∂expMeasure rate) =
      ENNReal.ofReal (Real.exp (-(rate + ∑ j, otherRates j) * t) *
        (rate / (rate + ∑ j, otherRates j))) := by
  rw [finite_clock_section_lintegral_eq_ofReal rate otherRates t hRate hOther ht]
  let total : ℝ := rate + ∑ j, otherRates j
  have htotal : 0 < total := by
    dsimp [total]
    have hsum : 0 ≤ ∑ j, otherRates j := Finset.sum_nonneg fun j hj => (hOther j).le
    linarith
  have hEval :
      (∫ x in Ioi t, rate * Real.exp (-total * x)) =
        Real.exp (-total * t) * (rate / total) := by
    rw [show (∫ x in Ioi t, rate * Real.exp (-total * x)) =
        rate * ∫ x in Ioi t, Real.exp (-total * x) by rw [integral_const_mul]]
    rw [integral_exp_mul_Ioi (a := -total) (by linarith) t]
    have htExp : Real.exp (-total * t) ≥ 0 := (Real.exp_pos _).le
    field_simp
    <;> ring
  rw [hEval]

/-- Joint tail and winner probability for a finite family, in the exact form
obtained by the source's density-times-survival section. -/
theorem finite_clock_winner_joint_formula
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (rates : Fin (n + 1) → ℝ)
    (hRates : ∀ i, 0 < rates i) (V : Fin (n + 1) → Ω → ℝ)
    (hLaw : ∀ i, HasLaw (V i) (expMeasure (rates i)) P)
    (hIndep : iIndepFun V P) (z : Fin (n + 1)) (t : ℝ) (ht : 0 ≤ t) :
    P {ω | t ≤ V z ω ∧ ∀ j : Fin n, V z ω < V (z.succAbove j) ω} =
      ENNReal.ofReal (Real.exp
        (-(∑ i, rates i) * t) * (rates z / ∑ i, rates i)) := by
  rw [finite_clock_winner_event_eq_section_lintegral P rates hRates V hLaw hIndep z t]
  rw [finite_rates_sum_split rates z]
  exact finite_clock_section_lintegral_formula (rates z)
    (fun j => rates (z.succAbove j)) t (hRates z) (fun j => hRates (z.succAbove j)) ht

/-- Strict-winner event for a finite family, phrased over its original index
type. -/
def finiteStrictWinnerEvent {n : ℕ} {Ω : Type*}
    (V : Fin (n + 1) → Ω → ℝ) (z : Fin (n + 1)) : Set Ω :=
  {ω | ∀ z', z' ≠ z → V z ω < V z' ω}

/-- A strict winner, when it exists, represented as an `Option` index. -/
noncomputable def finiteClockWinnerIndex {n : ℕ} {Ω : Type*}
    (V : Fin (n + 1) → Ω → ℝ) (ω : Ω) : Option (Fin (n + 1)) := by
  classical
  exact if h : ∃ z, ω ∈ finiteStrictWinnerEvent V z then some (Classical.choose h) else none

theorem finiteStrictWinner_unique {n : ℕ} {Ω : Type*}
    (V : Fin (n + 1) → Ω → ℝ) {ω : Ω} {z z' : Fin (n + 1)}
    (hz : ω ∈ finiteStrictWinnerEvent V z)
    (hz' : ω ∈ finiteStrictWinnerEvent V z') : z = z' := by
  by_contra hne
  have hlt := hz z' (Ne.symm hne)
  have hgt := hz' z hne
  exact (lt_asymm hlt hgt)

theorem finiteClockWinnerIndex_eq_some_iff {n : ℕ} {Ω : Type*}
    (V : Fin (n + 1) → Ω → ℝ) (ω : Ω) (z : Fin (n + 1)) :
    finiteClockWinnerIndex V ω = some z ↔ ω ∈ finiteStrictWinnerEvent V z := by
  classical
  by_cases h : ∃ z', ω ∈ finiteStrictWinnerEvent V z'
  · have hChoose := Classical.choose_spec h
    have hIndex : finiteClockWinnerIndex V ω = some (Classical.choose h) := by
      simp [finiteClockWinnerIndex, h]
    constructor
    · intro hz
      have heq : Classical.choose h = z := Option.some.inj (hIndex.symm.trans hz)
      exact heq ▸ hChoose
    · intro hz
      have heq := finiteStrictWinner_unique V hChoose hz
      rw [hIndex, heq]
  · constructor
    · intro hidx
      simp [finiteClockWinnerIndex, h] at hidx
    · intro hz
      exact False.elim (h ⟨z, hz⟩)

theorem measurableSet_finiteStrictWinnerEvent {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (V : Fin (n + 1) → Ω → ℝ)
    (hMeas : ∀ i, Measurable (V i)) (z : Fin (n + 1)) :
    MeasurableSet (finiteStrictWinnerEvent V z) := by
  change MeasurableSet {ω | ∀ z', z' ≠ z → V z ω < V z' ω}
  rw [Set.setOf_forall]
  exact MeasurableSet.iInter fun z' => by
    by_cases hz' : z' = z
    · simp [hz']
    · simpa [hz'] using measurableSet_lt (hMeas z) (hMeas z')

theorem finiteClockWinnerIndex_measurable {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] [MeasurableSpace (Option (Fin (n + 1)))]
    [MeasurableSingletonClass (Option (Fin (n + 1)))]
    (V : Fin (n + 1) → Ω → ℝ) (hMeas : ∀ i, Measurable (V i)) :
    Measurable (finiteClockWinnerIndex V) := by
  classical
  have hFiber : ∀ a, MeasurableSet ((finiteClockWinnerIndex V) ⁻¹' {a}) := by
    intro a
    cases a with
    | none =>
        have hNone : (finiteClockWinnerIndex V) ⁻¹' {none} =
            (⋃ z, finiteStrictWinnerEvent V z)ᶜ := by
          ext ω
          simp [finiteClockWinnerIndex]
        rw [hNone]
        exact (MeasurableSet.iUnion fun z =>
          measurableSet_finiteStrictWinnerEvent V hMeas z).compl
    | some z =>
        have hFiber : (finiteClockWinnerIndex V) ⁻¹' {some z} =
            finiteStrictWinnerEvent V z := by
          ext ω
          exact finiteClockWinnerIndex_eq_some_iff V ω z
        rw [hFiber]
        exact measurableSet_finiteStrictWinnerEvent V hMeas z
  intro B hB
  have hPre : (finiteClockWinnerIndex V) ⁻¹' B =
      ⋃ a ∈ B, (finiteClockWinnerIndex V) ⁻¹' {a} := by
    ext ω
    simp [Set.mem_preimage]
  rw [hPre]
  exact MeasurableSet.biUnion (to_countable B) fun a ha => hFiber a

/-- Probability of a specified strict winner, obtained from the source's
section formula at t=0 and the almost-sure nonnegativity of the winning clock. -/
theorem finite_strict_winner_probability
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (rates : Fin (n + 1) → ℝ)
    (hRates : ∀ i, 0 < rates i) (V : Fin (n + 1) → Ω → ℝ)
    (hLaw : ∀ i, HasLaw (V i) (expMeasure (rates i)) P)
    (hIndep : iIndepFun V P) (z : Fin (n + 1)) :
    P (finiteStrictWinnerEvent V z) =
      ENNReal.ofReal (rates z / ∑ i, rates i) := by
  have hNonneg := exponential_law_nonnegative_ae P (V z) (rates z) (hLaw z)
  have hEvent : finiteStrictWinnerEvent V z =ᵐ[P]
      {ω | 0 ≤ V z ω ∧ ∀ j : Fin n, V z ω < V (z.succAbove j) ω} := by
    filter_upwards [hNonneg] with ω hω
    apply propext
    constructor
    · intro hw
      refine ⟨hω, ?_⟩
      intro j
      exact hw (z.succAbove j) (Fin.succAbove_ne z j)
    · rintro ⟨_, hw⟩ z' hz'
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hz'
      exact hw j
  calc
    P (finiteStrictWinnerEvent V z) =
        P {ω | 0 ≤ V z ω ∧ ∀ j : Fin n, V z ω < V (z.succAbove j) ω} :=
          measure_congr hEvent
    _ = ENNReal.ofReal (rates z / ∑ i, rates i) := by
      simpa using finite_clock_winner_joint_formula P rates hRates V hLaw hIndep z 0 le_rfl

/-- Any two distinct clocks in the finite independent family tie with
probability zero. -/
theorem finite_pair_tie_zero
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (rates : Fin (n + 1) → ℝ)
    (hRates : ∀ i, 0 < rates i) (V : Fin (n + 1) → Ω → ℝ)
    (hLaw : ∀ i, HasLaw (V i) (expMeasure (rates i)) P)
    (hMeas : ∀ i, Measurable (V i)) (hIndep : iIndepFun V P)
    {i j : Fin (n + 1)} (hij : i ≠ j) : P {ω | V i ω = V j ω} = 0 := by
  have hTuple := hIndep.indepFun_finset {i} {j}
    (by simp [hij]) hMeas
  have hPair : V i ⟂ᵢ[P] V j := by
    have h := hTuple.comp
      (measurable_pi_apply (⟨i, Finset.mem_singleton_self i⟩ : {k // k ∈ ({i} : Finset _) }))
      (measurable_pi_apply (⟨j, Finset.mem_singleton_self j⟩ : {k // k ∈ ({j} : Finset _) }))
    simpa [Function.comp_def] using h
  exact measure_independent_exponential_tie_zero P (V i) (V j) (rates i) (rates j)
    (hLaw i) (hLaw j) hPair

/-- Almost surely, every pair of distinct clocks in the finite family has
different values. -/
theorem finite_clocks_pairwise_distinct_ae
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (rates : Fin (n + 1) → ℝ)
    (hRates : ∀ i, 0 < rates i) (V : Fin (n + 1) → Ω → ℝ)
    (hLaw : ∀ i, HasLaw (V i) (expMeasure (rates i)) P)
    (hMeas : ∀ i, Measurable (V i)) (hIndep : iIndepFun V P) :
    ∀ᵐ ω ∂P, Function.Injective (fun i => V i ω) := by
  have hPair (i j : Fin (n + 1)) :
      ∀ᵐ ω ∂P, i ≠ j → V i ω ≠ V j ω := by
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun ω h => False.elim (h hij)
    · have hzero := finite_pair_tie_zero P rates hRates V hLaw hMeas hIndep hij
      have hneq : ∀ᵐ ω ∂P, V i ω ≠ V j ω := by
        have hTieMeas : MeasurableSet {ω | V i ω = V j ω} :=
          measurableSet_eq_fun (hMeas i) (hMeas j)
        have hComplement : {ω | V i ω ≠ V j ω} = {ω | V i ω = V j ω}ᶜ := by
          ext ω
          simp
        rw [ae_iff_measure_eq (hComplement ▸ hTieMeas.compl).nullMeasurableSet]
        rw [hComplement, measure_compl hTieMeas (measure_ne_top P _), measure_univ, hzero]
        simp
      exact hneq.mono fun ω hω hij => hω
  have hAll : ∀ᵐ ω ∂P, ∀ i j, i ≠ j → V i ω ≠ V j ω := by
    apply ae_all_iff.2
    intro i
    apply ae_all_iff.2
    intro j
    exact hPair i j
  filter_upwards [hAll] with ω hω
  intro i j hval
  by_contra hij
  exact hω i j hij hval

/-- Every finite nonempty family has a unique strict winner almost surely.
Existence is the finite minimum principle; uniqueness follows from the
pairwise tie-null result. -/
theorem finite_strict_winner_exists_unique_ae
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (rates : Fin (n + 1) → ℝ)
    (hRates : ∀ i, 0 < rates i) (V : Fin (n + 1) → Ω → ℝ)
    (hLaw : ∀ i, HasLaw (V i) (expMeasure (rates i)) P)
    (hMeas : ∀ i, Measurable (V i)) (hIndep : iIndepFun V P) :
    ∀ᵐ ω ∂P, ∃! z, ω ∈ finiteStrictWinnerEvent V z := by
  filter_upwards [finite_clocks_pairwise_distinct_ae P rates hRates V hLaw hMeas hIndep]
    with ω hInjective
  obtain ⟨z, hzmin⟩ := Finite.exists_min (fun i : Fin (n + 1) => V i ω)
  refine ⟨z, ?_, ?_⟩
  · intro z' hz'
    have hle := hzmin z'
    have hne : V z ω ≠ V z' ω := by
      intro heq
      exact hz' (hInjective heq.symm)
    exact lt_of_le_of_ne hle hne
  · intro z' hz'
    by_contra hne
    have hlt := hz' z (Ne.symm hne)
    have hle := hzmin z'
    exact (not_le_of_gt hlt) hle

/-- The finite infimum is attained at the unique strict winner almost surely. -/
theorem finite_clock_minimumENNReal_attained_ae
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (rates : Fin (n + 1) → ℝ)
    (hRates : ∀ i, 0 < rates i) (V : Fin (n + 1) → Ω → ℝ)
    (hLaw : ∀ i, HasLaw (V i) (expMeasure (rates i)) P)
    (hMeas : ∀ i, Measurable (V i)) (hIndep : iIndepFun V P) :
    ∀ᵐ ω ∂P, ∃! z, ω ∈ finiteStrictWinnerEvent V z ∧
      indexedClockMinimumENNReal V ω = ENNReal.ofReal (V z ω) := by
  have hNonneg : ∀ᵐ ω ∂P, ∀ i, 0 ≤ V i ω := by
    apply ae_all_iff.2
    intro i
    exact exponential_law_nonnegative_ae P (V i) (rates i) (hLaw i)
  filter_upwards [finite_strict_winner_exists_unique_ae P rates hRates V hLaw hMeas hIndep,
    hNonneg] with ω hUnique hAllNonneg
  rcases hUnique with ⟨z, hz, hzUnique⟩
  refine ⟨z, ⟨hz, ?_⟩, ?_⟩
  · unfold indexedClockMinimumENNReal
    apply le_antisymm (iInf_le _ z) (le_iInf fun i => ?_)
    by_cases hiz : i = z
    · subst i
      rfl
    · exact ENNReal.ofReal_le_ofReal (le_of_lt (hz i hiz))
  · intro z' ⟨hz', hmin⟩
    exact hzUnique z' hz'

/-- Literal equality with a specified clock agrees almost surely with the
strict-winner event; the unique minimum and nonnegativity provide the bridge. -/
theorem finite_clock_minimum_eq_clock_ae
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (rates : Fin (n + 1) → ℝ)
    (hRates : ∀ i, 0 < rates i) (V : Fin (n + 1) → Ω → ℝ)
    (hLaw : ∀ i, HasLaw (V i) (expMeasure (rates i)) P)
    (hMeas : ∀ i, Measurable (V i)) (hIndep : iIndepFun V P)
    (z : Fin (n + 1)) :
    {ω | indexedClockMinimumReal V ω = V z ω} =ᵐ[P] finiteStrictWinnerEvent V z := by
  have hAttained := finite_clock_minimumENNReal_attained_ae P rates hRates V hLaw hMeas hIndep
  have hNonneg : ∀ᵐ ω ∂P, ∀ i, 0 ≤ V i ω := by
    apply ae_all_iff.2
    intro i
    exact exponential_law_nonnegative_ae P (V i) (rates i) (hLaw i)
  filter_upwards [hAttained, hNonneg] with ω hA hN
  rcases hA with ⟨w, hProp, hwUnique⟩
  rcases hProp with ⟨hw, hwmin⟩
  apply propext
  constructor
  · intro hEq
    have hMinReal : indexedClockMinimumReal V ω = V w ω := by
      unfold indexedClockMinimumReal
      rw [hwmin]
      exact ENNReal.toReal_ofReal (hN w)
    have hValue : V w ω = V z ω := hMinReal.symm.trans hEq
    have hwz : z = w := by
      by_contra hne
      have hlt := hw z hne
      rw [hValue] at hlt
      exact (lt_irrefl _) hlt
    subst z
    exact hw
  · intro hz
    have hwz : w = z := by
      by_contra hne
      have hlt1 := hw z (Ne.symm hne)
      have hlt2 := hz w hne
      exact (lt_asymm hlt1 hlt2)
    subst w
    have hMinReal : indexedClockMinimumReal V ω = V z ω := by
      unfold indexedClockMinimumReal
      rw [hwmin]
      exact ENNReal.toReal_ofReal (hN z)
    exact hMinReal

/-- Finite counterpart of the literal probability in `exp-compet`. -/
theorem finite_clock_minimum_eq_clock_probability
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (rates : Fin (n + 1) → ℝ)
    (hRates : ∀ i, 0 < rates i) (V : Fin (n + 1) → Ω → ℝ)
    (hLaw : ∀ i, HasLaw (V i) (expMeasure (rates i)) P)
    (hMeas : ∀ i, Measurable (V i)) (hIndep : iIndepFun V P)
    (z : Fin (n + 1)) :
    P {ω | indexedClockMinimumReal V ω = V z ω} =
      ENNReal.ofReal (rates z / ∑ i, rates i) := by
  calc
    P {ω | indexedClockMinimumReal V ω = V z ω} = P (finiteStrictWinnerEvent V z) :=
      measure_congr (finite_clock_minimum_eq_clock_ae P rates hRates V hLaw hMeas hIndep z)
    _ = ENNReal.ofReal (rates z / ∑ i, rates i) :=
      finite_strict_winner_probability P rates hRates V hLaw hIndep z

/-- Probability that every clock is strictly above a nonnegative threshold.
This is the finite product of the marginal survival tails. -/
theorem finite_clocks_all_above_probability
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (rates : Fin (n + 1) → ℝ)
    (hRates : ∀ i, 0 < rates i) (V : Fin (n + 1) → Ω → ℝ)
    (hLaw : ∀ i, HasLaw (V i) (expMeasure (rates i)) P)
    (hIndep : iIndepFun V P) (t : ℝ) (ht : 0 ≤ t) :
    P {ω | ∀ i, t < V i ω} =
      ENNReal.ofReal (Real.exp (-t * ∑ i, rates i)) := by
  let μ : Fin (n + 1) → Measure ℝ := fun i => expMeasure (rates i)
  letI : ∀ i, IsProbabilityMeasure (μ i) := fun i =>
    ProbabilityTheory.isProbabilityMeasure_expMeasure (hRates i)
  letI : ∀ i, SigmaFinite (μ i) := fun i => inferInstance
  have hJoint : HasLaw (fun ω i => V i ω) (Measure.pi μ) P := hIndep.hasLaw_pi hLaw
  let S : Set (Fin (n + 1) → ℝ) := {v | ∀ i, t < v i}
  have hS : MeasurableSet S := by
    change MeasurableSet {v : Fin (n + 1) → ℝ | ∀ i, t < v i}
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
  have hPre : {ω | ∀ i, t < V i ω} = (fun ω i => V i ω) ⁻¹' S := by
    ext ω
    rfl
  calc
    P {ω | ∀ i, t < V i ω} = (Measure.pi μ) S := by
      rw [hPre]
      exact hJoint.measure_eq hS
    _ = ∏ i, expMeasure (rates i) (Ioi t) := by
      have hS' : S = Set.univ.pi (fun _ : Fin (n + 1) => Ioi t) := by
        ext v
        simp [S]
      rw [hS', Measure.pi_pi]
    _ = ENNReal.ofReal (Real.exp (-t * ∑ i, rates i)) :=
      finite_exponential_survival_product rates hRates ht

/-- The real infimum of a finite family has the exponential law with rate
equal to the sum of the individual rates. -/
theorem finite_clock_minimumReal_hasLaw
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (rates : Fin (n + 1) → ℝ)
    (hRates : ∀ i, 0 < rates i) (V : Fin (n + 1) → Ω → ℝ)
    (hLaw : ∀ i, HasLaw (V i) (expMeasure (rates i)) P)
    (hMeas : ∀ i, Measurable (V i)) (hIndep : iIndepFun V P) :
    HasLaw (indexedClockMinimumReal V) (expMeasure (∑ i, rates i)) P := by
  let total : ℝ := ∑ i, rates i
  have htotal : 0 < total := by
    dsimp [total]
    exact Finset.sum_pos (fun i hi => hRates i) Finset.univ_nonempty
  have hMMeas : Measurable (indexedClockMinimumReal V) := by
    unfold indexedClockMinimumReal
    have hInf : Measurable (indexedClockMinimumENNReal V) := by
      change Measurable (fun ω => ⨅ i, ENNReal.ofReal (V i ω))
      exact Measurable.iInf fun i => ENNReal.measurable_ofReal.comp (hMeas i)
    exact hInf.ennreal_toReal
  have hNonneg : ∀ᵐ ω ∂P, ∀ i, 0 ≤ V i ω := by
    apply ae_all_iff.2
    intro i
    exact exponential_law_nonnegative_ae P (V i) (rates i) (hLaw i)
  let ν : Measure ℝ := P.map (indexedClockMinimumReal V)
  letI : IsProbabilityMeasure ν := by
    dsimp [ν]
    infer_instance
  have hPre (t : ℝ) : (indexedClockMinimumReal V) ⁻¹' Ici t =
      {ω | t ≤ indexedClockMinimumReal V ω} := by
    ext ω
    simp [mem_Ici]
  have hIci (t : ℝ) : ν (Ici t) = expMeasure total (Ici t) := by
    letI : IsProbabilityMeasure (expMeasure total) :=
      ProbabilityTheory.isProbabilityMeasure_expMeasure htotal
    rw [Measure.map_apply_of_aemeasurable hMMeas.aemeasurable measurableSet_Ici]
    rw [hPre]
    by_cases ht : 0 ≤ t
    · let tailWinner (z : Fin (n + 1)) : Set Ω :=
        {ω | t ≤ V z ω ∧ ω ∈ finiteStrictWinnerEvent V z}
      have hTailMeas (z : Fin (n + 1)) : MeasurableSet (tailWinner z) := by
        exact (measurableSet_le measurable_const (hMeas z)).inter
          (measurableSet_finiteStrictWinnerEvent V hMeas z)
      have hDisjoint : Pairwise (fun z z' => Disjoint (tailWinner z) (tailWinner z')) := by
        intro z z' hzz'
        apply Set.disjoint_left.2
        intro ω hz hz'
        exact (lt_asymm (hz.2 z' (Ne.symm hzz')) (hz'.2 z hzz'))
      have hUnion :
          {ω | t ≤ indexedClockMinimumReal V ω} =ᵐ[P] ⋃ z, tailWinner z := by
        filter_upwards [finite_clock_minimumENNReal_attained_ae P rates hRates V
          hLaw hMeas hIndep, hNonneg] with ω hAtt hN
        rcases hAtt with ⟨z, hz, hzUnique⟩
        have hMinReal : indexedClockMinimumReal V ω = V z ω := by
          unfold indexedClockMinimumReal
          rw [hz.2]
          exact ENNReal.toReal_ofReal (hN z)
        apply propext
        constructor
        · intro htMin
          exact Set.mem_iUnion.2 ⟨z, by
            change t ≤ V z ω ∧ ω ∈ finiteStrictWinnerEvent V z
            exact ⟨by simpa [hMinReal] using htMin, hz.1⟩⟩
        · intro hUnionω
          obtain ⟨z', hz'⟩ := Set.mem_iUnion.1 hUnionω
          change t ≤ V z' ω ∧ ω ∈ finiteStrictWinnerEvent V z' at hz'
          have hEq : z' = z := finiteStrictWinner_unique V hz'.2 hz.1
          subst z'
          simpa [hMinReal] using hz'.1
      have hTerm (z : Fin (n + 1)) :
          P (tailWinner z) = ENNReal.ofReal
            (Real.exp (-total * t) * (rates z / total)) := by
        have hStrictEq : finiteStrictWinnerEvent V z =
            {ω | ∀ j : Fin n, V z ω < V (z.succAbove j) ω} := by
          ext ω
          constructor
          · intro hz j
            exact hz (z.succAbove j) (Fin.succAbove_ne z j)
          · intro hz z' hz'
            obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hz'
            exact hz j
        have hSet : tailWinner z =
            {ω | t ≤ V z ω ∧ ∀ j : Fin n, V z ω < V (z.succAbove j) ω} := by
          ext ω
          simp [tailWinner, hStrictEq]
        rw [hSet]
        simpa [total, mul_comm] using
          finite_clock_winner_joint_formula P rates hRates V hLaw hIndep z t ht
      have hMass : P (⋃ z, tailWinner z) =
          ∑ z ∈ Finset.univ, P (tailWinner z) := by
        rw [MeasureTheory.measure_iUnion hDisjoint hTailMeas]
        simp
      rw [measure_congr hUnion, hMass]
      have hSum : ∑ z, ENNReal.ofReal
          (Real.exp (-total * t) * (rates z / total)) =
          ENNReal.ofReal (Real.exp (-total * t)) := by
        calc
          ∑ z, ENNReal.ofReal (Real.exp (-total * t) * (rates z / total)) =
              ∑ z, ENNReal.ofReal (Real.exp (-total * t)) *
                ENNReal.ofReal (rates z / total) := by
                  apply Finset.sum_congr rfl
                  intro z hz
                  rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
          _ = ENNReal.ofReal (Real.exp (-total * t)) *
                ∑ z, ENNReal.ofReal (rates z / total) := by rw [Finset.mul_sum]
          _ = ENNReal.ofReal (Real.exp (-total * t)) *
                ENNReal.ofReal (∑ z, rates z / total) := by
                  rw [← ENNReal.ofReal_sum_of_nonneg (fun z hz =>
                    div_nonneg (hRates z).le htotal.le)]
          _ = ENNReal.ofReal (Real.exp (-total * t)) := by
                congr 1
                have hRateSum : (∑ z, rates z / total) = 1 := by
                  rw [← Finset.sum_div]
                  simpa [total] using (div_self (ne_of_gt htotal))
                rw [hRateSum]
                simp
      have hIciFormula : expMeasure total (Ici t) =
          ENNReal.ofReal (Real.exp (-total * t)) := by
        have hUnionIci : Ici t = Ioi t ∪ {t} := by
          ext x
          simp [mem_Ici, mem_Ioi]
        rw [hUnionIci]
        calc
          expMeasure total (Ioi t ∪ {t}) =
              expMeasure total (Ioi t) + expMeasure total {t} :=
            measure_union (disjoint_left.mpr fun x hx hxt => (ne_of_gt hx) hxt)
              (measurableSet_singleton t)
          _ = ENNReal.ofReal (Real.exp (-total * t)) := by
            have hSingleton : expMeasure total {t} = 0 := by
              rw [ProbabilityTheory.expMeasure, ProbabilityTheory.gammaMeasure,
                withDensity_apply _ (measurableSet_singleton t)]
              simp
            rw [ExponentialMeasureMemoryless.expMeasure_tail_formula total htotal t ht,
              hSingleton]
            simp
      rw [hIciFormula]
      simpa [hTerm] using hSum
    · have hMinNonneg : ∀ ω, 0 ≤ indexedClockMinimumReal V ω := fun _ => ENNReal.toReal_nonneg
      have htNeg : t < 0 := lt_of_not_ge ht
      have hAll : {ω | t ≤ indexedClockMinimumReal V ω} = Set.univ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_univ, iff_true]
        exact le_trans (le_of_lt htNeg) (hMinNonneg ω)
      have hIic0 : expMeasure total (Iic 0) = 0 := by
        rw [← ProbabilityTheory.ofReal_cdf (expMeasure total) 0,
          ProbabilityTheory.cdf_expMeasure_eq htotal 0]
        simp
      have hIio0 : expMeasure total (Iio 0) = 0 :=
        measure_mono_null (by
          intro x hx
          exact le_of_lt (by simpa using hx)) hIic0
      have hIiot : expMeasure total (Iio t) = 0 :=
        measure_mono_null (by
          intro x hx
          exact lt_trans (by simpa using hx) htNeg) hIio0
      have hComplement : Ici t = (Iio t)ᶜ := by
        ext x
        simp [mem_Ici, mem_Iio]
      rw [hAll, measure_univ, hComplement,
        measure_compl measurableSet_Iio (measure_ne_top (expMeasure total) (Iio t)),
        hIiot, measure_univ]
      simp
  have hmap : ν = expMeasure total := Measure.ext_of_Ici ν (expMeasure total) hIci
  exact ⟨hMMeas.aemeasurable, by
    change P.map (indexedClockMinimumReal V) = expMeasure total
    exact hmap⟩

/-- The exponential measure of a closed upper ray, including its boundary
atom (which is zero). -/
theorem expMeasure_Ici_formula (rate t : ℝ) (hrate : 0 < rate) :
    expMeasure rate (Ici t) =
      if 0 ≤ t then ENNReal.ofReal (Real.exp (-rate * t)) else 1 := by
  letI : IsProbabilityMeasure (expMeasure rate) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hrate
  by_cases ht : 0 ≤ t
  · have hUnion : Ici t = Ioi t ∪ {t} := by
      ext x
      simp [mem_Ici, mem_Ioi]
    rw [if_pos ht, hUnion]
    calc
      expMeasure rate (Ioi t ∪ {t}) =
          expMeasure rate (Ioi t) + expMeasure rate {t} :=
        measure_union (disjoint_left.mpr fun x hx hxt => (ne_of_gt hx) hxt)
          (measurableSet_singleton t)
      _ = ENNReal.ofReal (Real.exp (-rate * t)) := by
        have hSingleton : expMeasure rate {t} = 0 := by
          rw [ProbabilityTheory.expMeasure, ProbabilityTheory.gammaMeasure,
            withDensity_apply _ (measurableSet_singleton t)]
          simp
        rw [ExponentialMeasureMemoryless.expMeasure_tail_formula rate hrate t ht,
          hSingleton]
        simp
  · have ht' : t < 0 := lt_of_not_ge ht
    have hIic0 : expMeasure rate (Iic 0) = 0 := by
      rw [← ProbabilityTheory.ofReal_cdf (expMeasure rate) 0,
        ProbabilityTheory.cdf_expMeasure_eq hrate 0]
      simp
    have hIio0 : expMeasure rate (Iio 0) = 0 :=
      measure_mono_null (by
        intro x hx
        exact le_of_lt (by simpa using hx)) hIic0
    have hIiot : expMeasure rate (Iio t) = 0 :=
      measure_mono_null (by
        intro x hx
        exact lt_trans (by simpa using hx) ht') hIio0
    have hComplement : Ici t = (Iio t)ᶜ := by
      ext x
      simp [mem_Ici, mem_Iio]
    rw [if_neg ht, hComplement, measure_compl measurableSet_Iio
      (measure_ne_top (expMeasure rate) (Iio t)), hIiot, measure_univ]
    simp

/-- Restricting the finite minimum to one winner and pushing it forward gives
the winner's normalized mass times the exponential minimum law. -/
theorem finite_clock_minimum_restrict_winner_map
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace (Option (Fin (n + 1)))]
    [MeasurableSingletonClass (Option (Fin (n + 1)))]
    (P : Measure Ω) [IsProbabilityMeasure P] (rates : Fin (n + 1) → ℝ)
    (hRates : ∀ i, 0 < rates i) (V : Fin (n + 1) → Ω → ℝ)
    (hLaw : ∀ i, HasLaw (V i) (expMeasure (rates i)) P)
    (hMeas : ∀ i, Measurable (V i)) (hIndep : iIndepFun V P)
    (z : Fin (n + 1)) :
    (P.restrict {ω | finiteClockWinnerIndex V ω = some z}).map
        (indexedClockMinimumReal V) =
      ENNReal.ofReal (rates z / ∑ i, rates i) • expMeasure (∑ i, rates i) := by
  let total : ℝ := ∑ i, rates i
  have htotal : 0 < total := by
    dsimp [total]
    exact Finset.sum_pos (fun i hi => hRates i) Finset.univ_nonempty
  have hMMeas : Measurable (indexedClockMinimumReal V) := by
    unfold indexedClockMinimumReal
    have hInf : Measurable (indexedClockMinimumENNReal V) := by
      change Measurable (fun ω => ⨅ i, ENNReal.ofReal (V i ω))
      exact Measurable.iInf fun i => ENNReal.measurable_ofReal.comp (hMeas i)
    exact hInf.ennreal_toReal
  have hFiberEq : {ω | finiteClockWinnerIndex V ω = some z} =
      finiteStrictWinnerEvent V z := by
    ext ω
    exact finiteClockWinnerIndex_eq_some_iff V ω z
  have hFiberMeas : MeasurableSet {ω | finiteClockWinnerIndex V ω = some z} := by
    rw [hFiberEq]
    exact measurableSet_finiteStrictWinnerEvent V hMeas z
  have hJointEvent (t : ℝ) :
      {ω | t ≤ indexedClockMinimumReal V ω ∧
        finiteClockWinnerIndex V ω = some z} =ᵐ[P]
      {ω | t ≤ V z ω ∧ ω ∈ finiteStrictWinnerEvent V z} := by
    have hLiteral := finite_clock_minimum_eq_clock_ae P rates hRates V hLaw hMeas hIndep z
    filter_upwards [hLiteral] with ω hEq
    apply propext
    rw [finiteClockWinnerIndex_eq_some_iff]
    constructor
    · rintro ⟨ht, hz⟩
      exact ⟨by simpa [hEq.mpr hz] using ht, hz⟩
    · rintro ⟨ht, hz⟩
      exact ⟨by simpa [hEq.mpr hz] using ht, hz⟩
  have hStrictEq : finiteStrictWinnerEvent V z =
      {ω | ∀ j : Fin n, V z ω < V (z.succAbove j) ω} := by
    ext ω
    constructor
    · intro hz j
      exact hz (z.succAbove j) (Fin.succAbove_ne z j)
    · intro hz z' hz'
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hz'
      exact hz j
  have hTail (t : ℝ) (ht : 0 ≤ t) :
      P {ω | t ≤ indexedClockMinimumReal V ω ∧
        finiteClockWinnerIndex V ω = some z} =
        ENNReal.ofReal (Real.exp (-total * t) * (rates z / total)) := by
    rw [measure_congr (hJointEvent t), hStrictEq]
    simpa [total, mul_comm] using
      finite_clock_winner_joint_formula P rates hRates V hLaw hIndep z t ht
  let fiber : Set Ω := {ω | finiteClockWinnerIndex V ω = some z}
  have hMapFinite : IsFiniteMeasure ((P.restrict fiber).map (indexedClockMinimumReal V)) :=
    inferInstance
  letI : IsFiniteMeasure ((P.restrict fiber).map (indexedClockMinimumReal V)) := hMapFinite
  apply Measure.ext_of_Ici
  intro t
  rw [Measure.map_apply_of_aemeasurable hMMeas.aemeasurable measurableSet_Ici,
    Measure.smul_apply, smul_eq_mul]
  rw [Measure.restrict_apply (hMMeas measurableSet_Ici)]
  have hLeftSet :
      (indexedClockMinimumReal V) ⁻¹' Ici t ∩ fiber =
        {ω | t ≤ indexedClockMinimumReal V ω ∧
          finiteClockWinnerIndex V ω = some z} := by
    ext ω
    simp [fiber, Set.mem_preimage]
  rw [hLeftSet]
  by_cases ht : 0 ≤ t
  · rw [hTail t ht, expMeasure_Ici_formula total t htotal, if_pos ht]
    calc
      ENNReal.ofReal (Real.exp (-total * t) * (rates z / total)) =
          ENNReal.ofReal ((rates z / total) * Real.exp (-total * t)) := by
            congr 1
            ring
      _ = ENNReal.ofReal (rates z / total) * ENNReal.ofReal (Real.exp (-total * t)) := by
        rw [← ENNReal.ofReal_mul (div_nonneg (hRates z).le (le_of_lt htotal))]
  · have ht' : t < 0 := lt_of_not_ge ht
    have hMinNonneg : ∀ ω, 0 ≤ indexedClockMinimumReal V ω := fun ω => ENNReal.toReal_nonneg
    have hEvent : {ω | t ≤ indexedClockMinimumReal V ω ∧
        finiteClockWinnerIndex V ω = some z} = fiber := by
      ext ω
      simp only [Set.mem_setOf_eq, fiber]
      constructor
      · exact And.right
      · intro hz
        exact ⟨le_trans (le_of_lt ht') (hMinNonneg ω), hz⟩
    rw [hEvent, expMeasure_Ici_formula total t htotal, if_neg ht]
    simpa [fiber, hFiberEq, smul_eq_mul] using
      finite_strict_winner_probability P rates hRates V hLaw hIndep z

/-- A measurable event of the minimum is independent of a specified winner
atom, by the restricted pushforward law. -/
theorem finite_clock_minimum_measurable_set_winner_atom_factorization
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace (Option (Fin (n + 1)))]
    [MeasurableSingletonClass (Option (Fin (n + 1)))]
    (P : Measure Ω) [IsProbabilityMeasure P] (rates : Fin (n + 1) → ℝ)
    (hRates : ∀ i, 0 < rates i) (V : Fin (n + 1) → Ω → ℝ)
    (hLaw : ∀ i, HasLaw (V i) (expMeasure (rates i)) P)
    (hMeas : ∀ i, Measurable (V i)) (hIndep : iIndepFun V P)
    (A : Set ℝ) (hA : MeasurableSet A) (z : Fin (n + 1)) :
    P ((indexedClockMinimumReal V) ⁻¹' A ∩
        {ω | finiteClockWinnerIndex V ω = some z}) =
      P ((indexedClockMinimumReal V) ⁻¹' A) *
        P {ω | finiteClockWinnerIndex V ω = some z} := by
  have hMMeas : Measurable (indexedClockMinimumReal V) := by
    unfold indexedClockMinimumReal
    have hInf : Measurable (indexedClockMinimumENNReal V) := by
      change Measurable (fun ω => ⨅ i, ENNReal.ofReal (V i ω))
      exact Measurable.iInf fun i => ENNReal.measurable_ofReal.comp (hMeas i)
    exact hInf.ennreal_toReal
  have hMinLaw := finite_clock_minimumReal_hasLaw P rates hRates V hLaw hMeas hIndep
  have hAtom : P {ω | finiteClockWinnerIndex V ω = some z} =
      ENNReal.ofReal (rates z / ∑ i, rates i) := by
    have hFiberEq : {ω | finiteClockWinnerIndex V ω = some z} =
        finiteStrictWinnerEvent V z := by
      ext ω
      exact finiteClockWinnerIndex_eq_some_iff V ω z
    calc
      P {ω | finiteClockWinnerIndex V ω = some z} = P (finiteStrictWinnerEvent V z) :=
        congrArg P hFiberEq
      _ = ENNReal.ofReal (rates z / ∑ i, rates i) :=
        finite_strict_winner_probability P rates hRates V hLaw hIndep z
  have hLeft : P ((indexedClockMinimumReal V) ⁻¹' A ∩
      {ω | finiteClockWinnerIndex V ω = some z}) =
      ((P.restrict {ω | finiteClockWinnerIndex V ω = some z}).map
        (indexedClockMinimumReal V)) A := by
    rw [Measure.map_apply_of_aemeasurable hMMeas.aemeasurable hA,
      Measure.restrict_apply (hMMeas hA)]
  rw [hLeft, finite_clock_minimum_restrict_winner_map P rates hRates V hLaw hMeas hIndep z,
    Measure.smul_apply, smul_eq_mul, ← hMinLaw.map_eq,
    Measure.map_apply_of_aemeasurable hMMeas.aemeasurable hA, hAtom]
  ring

/-- The finite minimum is independent of its `Option`-valued winner index.
The proof extends the joint-tail factorization from each index atom to every
measurable subset of the finite discrete index space. -/
theorem finite_clock_minimumReal_indep_winnerIndex
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace (Option (Fin (n + 1)))]
    [MeasurableSingletonClass (Option (Fin (n + 1)))]
    (P : Measure Ω) [IsProbabilityMeasure P] (rates : Fin (n + 1) → ℝ)
    (hRates : ∀ i, 0 < rates i) (V : Fin (n + 1) → Ω → ℝ)
    (hLaw : ∀ i, HasLaw (V i) (expMeasure (rates i)) P)
    (hMeas : ∀ i, Measurable (V i)) (hIndep : iIndepFun V P) :
    indexedClockMinimumReal V ⟂ᵢ[P] finiteClockWinnerIndex V := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro A B hA hB
  classical
  let mEvent : Set Ω := (indexedClockMinimumReal V) ⁻¹' A
  let indexFiber (a : Option (Fin (n + 1))) : Set Ω :=
    if a ∈ B then (finiteClockWinnerIndex V) ⁻¹' {a} else ∅
  have hMMeas : Measurable (indexedClockMinimumReal V) := by
    unfold indexedClockMinimumReal
    have hInf : Measurable (indexedClockMinimumENNReal V) := by
      change Measurable (fun ω => ⨅ i, ENNReal.ofReal (V i ω))
      exact Measurable.iInf fun i => ENNReal.measurable_ofReal.comp (hMeas i)
    exact hInf.ennreal_toReal
  have hmEvent : MeasurableSet mEvent := hMMeas hA
  have hIndexMeas := finiteClockWinnerIndex_measurable V hMeas
  have hFiberMeas (a : Option (Fin (n + 1))) : MeasurableSet (indexFiber a) := by
    by_cases ha : a ∈ B
    · simp [indexFiber, ha, hIndexMeas (measurableSet_singleton a)]
    · simp [indexFiber, ha]
  have hFiberDisjoint : Pairwise (fun a b => Disjoint (indexFiber a) (indexFiber b)) := by
    intro a b hab
    by_cases ha : a ∈ B <;> by_cases hb : b ∈ B
    · simp only [indexFiber, ha, hb, if_pos]
      apply Set.disjoint_left.2
      intro ω hωa hωb
      exact hab (hωa.symm.trans hωb)
    · simp [indexFiber, ha, hb]
    · simp [indexFiber, ha, hb]
    · simp [indexFiber, ha, hb]
  have hUnion : (finiteClockWinnerIndex V) ⁻¹' B = ⋃ a, indexFiber a := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, indexFiber]
    by_cases ha : finiteClockWinnerIndex V ω ∈ B
    · simp [ha]
    · simp [ha]
  have hIntersectMeas (a : Option (Fin (n + 1))) :
      MeasurableSet (mEvent ∩ indexFiber a) := hmEvent.inter (hFiberMeas a)
  have hIntersectDisjoint : Pairwise
      (fun a b => Disjoint (mEvent ∩ indexFiber a) (mEvent ∩ indexFiber b)) := by
    intro a b hab
    apply Set.disjoint_left.2
    intro ω hωa hωb
    by_cases ha : a ∈ B <;> by_cases hb : b ∈ B
    · have hZa : finiteClockWinnerIndex V ω = a := by
        simpa [indexFiber, ha] using hωa.2
      have hZb : finiteClockWinnerIndex V ω = b := by
        simpa [indexFiber, hb] using hωb.2
      exact hab (hZa.symm.trans hZb)
    · simp [indexFiber, ha, hb] at hωb
    · simp [indexFiber, ha, hb] at hωa
    · simp [indexFiber, ha, hb] at hωa
  have hMassExpansion : P ((finiteClockWinnerIndex V) ⁻¹' B) =
      ∑ a ∈ Finset.univ, P (indexFiber a) := by
    rw [hUnion]
    rw [MeasureTheory.measure_iUnion hFiberDisjoint hFiberMeas]
    simp
  have hJointExpansion : P (mEvent ∩ (finiteClockWinnerIndex V) ⁻¹' B) =
      ∑ a ∈ Finset.univ, P (mEvent ∩ indexFiber a) := by
    rw [hUnion, inter_iUnion]
    rw [MeasureTheory.measure_iUnion hIntersectDisjoint hIntersectMeas]
    simp
  have hTerm (a : Option (Fin (n + 1))) :
      P (mEvent ∩ indexFiber a) = P mEvent * P (indexFiber a) := by
    cases a with
    | none =>
        have hNone : P {ω | finiteClockWinnerIndex V ω = none} = 0 := by
          have hUnique := finite_strict_winner_exists_unique_ae P rates hRates V hLaw hMeas hIndep
          have hNull : {ω | finiteClockWinnerIndex V ω = none} =ᵐ[P] ∅ := by
            filter_upwards [hUnique] with ω hω
            rcases hω with ⟨z, hz, _⟩
            have hidx := (finiteClockWinnerIndex_eq_some_iff V ω z).2 hz
            simp [hidx]
          rw [measure_congr hNull]
          simp
        by_cases ha : none ∈ B
        · have hFiberNull : P (indexFiber none) = 0 := by
            simp only [indexFiber, if_pos ha]
            have hPre : (finiteClockWinnerIndex V) ⁻¹' {none} =
                {ω | finiteClockWinnerIndex V ω = none} := by
              ext ω
              simp
            rw [hPre]
            exact hNone
          have hJointNull : P (mEvent ∩ indexFiber none) = 0 := by
            apply le_antisymm
            · exact (measure_mono Set.inter_subset_right).trans_eq hFiberNull
            · exact bot_le
          simp [hJointNull, hFiberNull]
        · simp [indexFiber, ha]
    | some z =>
        by_cases ha : some z ∈ B
        · simpa [mEvent, indexFiber, ha, Set.inter_comm, Set.preimage] using
            finite_clock_minimum_measurable_set_winner_atom_factorization
              P rates hRates V hLaw hMeas hIndep A hA z
        · simp [indexFiber, ha]
  calc
    P (mEvent ∩ (finiteClockWinnerIndex V) ⁻¹' B) =
        ∑ a ∈ Finset.univ, P (mEvent ∩ indexFiber a) := hJointExpansion
    _ = ∑ a ∈ Finset.univ, P mEvent * P (indexFiber a) := by
      apply Finset.sum_congr rfl
      intro a ha
      exact hTerm a
    _ = P mEvent * (∑ a ∈ Finset.univ, P (indexFiber a)) := by rw [Finset.mul_sum]
    _ = P mEvent * P ((finiteClockWinnerIndex V) ⁻¹' B) := by rw [← hMassExpansion]

/-- A winner index on an arbitrary finite nonempty type, transported from its
explicit `Fin` enumeration. -/
noncomputable def finiteIndexedClockWinnerIndex {E Ω : Type*} [Fintype E]
    [Nonempty E] (V : E → Ω → ℝ) : Ω → Option E := by
  let e := finiteClockEquivFinSucc E
  exact fun ω => Option.map e.symm
    (finiteClockWinnerIndex (fun i => V (e.symm i)) ω)

/-- Strict winner event on an arbitrary finite index type. -/
def finiteIndexedStrictWinnerEvent {E Ω : Type*} (V : E → Ω → ℝ)
    (z : E) : Set Ω := {ω | ∀ z', z' ≠ z → V z ω < V z' ω}

/-- The `Option` winner transported to a finite type records exactly its
strict-winner event. -/
theorem finiteIndexedClockWinnerIndex_eq_some_iff
    {E Ω : Type*} [Fintype E] [Nonempty E]
    (V : E → Ω → ℝ) (ω : Ω) (z : E) :
    finiteIndexedClockWinnerIndex V ω = some z ↔
      ω ∈ finiteIndexedStrictWinnerEvent V z := by
  let e := finiteClockEquivFinSucc E
  let VFin : Fin (Fintype.card E - 1 + 1) → Ω → ℝ := fun i => V (e.symm i)
  change Option.map e.symm (finiteClockWinnerIndex VFin ω) = some z ↔
    ω ∈ finiteIndexedStrictWinnerEvent V z
  cases hidx : finiteClockWinnerIndex VFin ω with
  | none =>
      constructor
      · simp [hidx]
      · intro hz
        have hzFin : ω ∈ finiteStrictWinnerEvent VFin (e z) := by
          intro j hj
          have hz' := hz (e.symm j)
          simpa [VFin] using hz' (by
            intro heq
            exact hj (by simpa using congrArg e heq))
        have hsome := (finiteClockWinnerIndex_eq_some_iff VFin ω (e z)).2 (by
          exact hzFin)
        rw [hidx] at hsome
        contradiction
  | some i =>
      constructor
      · intro heq
        have hi : i = e z := e.symm.injective (by simpa [hidx] using heq)
        subst i
        have hzFin := (finiteClockWinnerIndex_eq_some_iff VFin ω (e z)).1 (by simp [hidx])
        intro z' hz'
        have hne : e z' ≠ e z := by
          intro heq'
          exact hz' (e.injective heq')
        simpa [VFin] using hzFin (e z') hne
      · intro hz
        have hi : finiteClockWinnerIndex VFin ω = some (e z) :=
          (finiteClockWinnerIndex_eq_some_iff VFin ω (e z)).2 (by
            intro j hj
            have hz' := hz (e.symm j)
            simpa [VFin] using hz' (by
              intro heq
              exact hj (by simpa using congrArg e heq)))
        rw [hidx] at hi
        have heq : i = e z := Option.some.inj hi
        simp [hidx, heq]

/-- The finite infimum is attained at a unique strict winner almost surely,
transported from the explicit `Fin (card E)` calculation. -/
theorem finite_indexedClockMinimumENNReal_attained_ae
    {E Ω : Type*} [Fintype E] [Nonempty E] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (rates : E → ℝ) (V : E → Ω → ℝ)
    (hRates : ∀ z, 0 < rates z)
    (hLaw : ∀ z, HasLaw (V z) (expMeasure (rates z)) P)
    (hMeas : ∀ z, Measurable (V z)) (hIndep : iIndepFun V P) :
    ∀ᵐ ω ∂P, ∃! z, ω ∈ finiteIndexedStrictWinnerEvent V z ∧
      indexedClockMinimumENNReal V ω = ENNReal.ofReal (V z ω) := by
  let e := finiteClockEquivFinSucc E
  let ratesFin : Fin (Fintype.card E - 1 + 1) → ℝ := fun i => rates (e.symm i)
  let VFin : Fin (Fintype.card E - 1 + 1) → Ω → ℝ := fun i => V (e.symm i)
  have hRatesFin : ∀ i, 0 < ratesFin i := fun i => hRates (e.symm i)
  have hLawFin : ∀ i, HasLaw (VFin i) (expMeasure (ratesFin i)) P := fun i => hLaw (e.symm i)
  have hMeasFin : ∀ i, Measurable (VFin i) := fun i => hMeas (e.symm i)
  have hIndepFin : iIndepFun VFin P := hIndep.precomp e.symm.injective
  have hMin : indexedClockMinimumENNReal V = indexedClockMinimumENNReal VFin := by
    funext ω
    unfold indexedClockMinimumENNReal
    exact e.iInf_congr fun i => by simp [VFin]
  filter_upwards [finite_clock_minimumENNReal_attained_ae P ratesFin hRatesFin
    VFin hLawFin hMeasFin hIndepFin] with ω hω
  rcases hω with ⟨i, hi, hiUnique⟩
  refine ⟨e.symm i, ?_, ?_⟩
  · constructor
    · intro z' hz'
      simpa [finiteIndexedStrictWinnerEvent, VFin] using hi.1 (e z') (by
        intro heq
        exact hz' (by simpa using congrArg e.symm heq))
    · simpa [hMin, VFin] using hi.2
  · intro z' hz'
    have hEq : e z' = i := hiUnique (e z') (by
      constructor
      · intro j hj
        simpa [finiteIndexedStrictWinnerEvent, VFin] using hz'.1 (e.symm j) (by
          intro heq
          exact hj (by simpa using congrArg e heq))
      · simpa [hMin, VFin] using hz'.2)
    exact e.injective (hEq.trans (e.apply_symm_apply i).symm)

/-- Probability that the transported winner on a finite nonempty type is a
specified index. -/
theorem finite_indexedClockWinner_probability
    {E Ω : Type*} [Fintype E] [Nonempty E] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (rates : E → ℝ) (V : E → Ω → ℝ)
    (hRates : ∀ z, 0 < rates z)
    (hLaw : ∀ z, HasLaw (V z) (expMeasure (rates z)) P)
    (hMeas : ∀ z, Measurable (V z)) (hIndep : iIndepFun V P) (z : E) :
    P {ω | finiteIndexedClockWinnerIndex V ω = some z} =
      ENNReal.ofReal (rates z / ∑ z', rates z') := by
  let e := finiteClockEquivFinSucc E
  let ratesFin : Fin (Fintype.card E - 1 + 1) → ℝ := fun i => rates (e.symm i)
  let VFin : Fin (Fintype.card E - 1 + 1) → Ω → ℝ := fun i => V (e.symm i)
  have hRatesFin : ∀ i, 0 < ratesFin i := fun i => hRates (e.symm i)
  have hLawFin : ∀ i, HasLaw (VFin i) (expMeasure (ratesFin i)) P := fun i => hLaw (e.symm i)
  have hIndepFin : iIndepFun VFin P := hIndep.precomp e.symm.injective
  have hRateSum : (∑ i, ratesFin i) = ∑ z', rates z' := e.symm.sum_comp rates
  have hEvent : {ω | finiteIndexedClockWinnerIndex V ω = some z} =
      finiteStrictWinnerEvent VFin (e z) := by
    ext ω
    change finiteIndexedClockWinnerIndex V ω = some z ↔
      ω ∈ finiteStrictWinnerEvent VFin (e z)
    have hStrict : ω ∈ finiteIndexedStrictWinnerEvent V z ↔
        ω ∈ finiteStrictWinnerEvent VFin (e z) := by
      constructor
      · intro hz j hj
        simpa [VFin] using hz (e.symm j) (by
          intro heq
          exact hj (by simpa using congrArg e heq))
      · intro hz z' hz'
        simpa [VFin] using hz (e z') (by
          intro heq
          exact hz' (e.injective heq))
    exact (finiteIndexedClockWinnerIndex_eq_some_iff V ω z).trans hStrict
  rw [hEvent, finite_strict_winner_probability P ratesFin hRatesFin VFin
    hLawFin hIndepFin (e z), hRateSum]
  simp [ratesFin]

/-- Source-facing joint tail and winner formula for every finite nonempty
index type, transported from the `Fin` section calculation. -/
theorem finite_indexedClockWinner_joint_formula
    {E Ω : Type*} [Fintype E] [Nonempty E] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (rates : E → ℝ) (V : E → Ω → ℝ)
    (hRates : ∀ z, 0 < rates z)
    (hLaw : ∀ z, HasLaw (V z) (expMeasure (rates z)) P)
    (hIndep : iIndepFun V P) (z : E) (t : ℝ) (ht : 0 ≤ t) :
    P {ω | t ≤ V z ω ∧ finiteIndexedClockWinnerIndex V ω = some z} =
      ENNReal.ofReal (Real.exp (-(∑ z', rates z') * t) *
        (rates z / ∑ z', rates z')) := by
  let e := finiteClockEquivFinSucc E
  let ratesFin : Fin (Fintype.card E - 1 + 1) → ℝ := fun i => rates (e.symm i)
  let VFin : Fin (Fintype.card E - 1 + 1) → Ω → ℝ := fun i => V (e.symm i)
  have hRatesFin : ∀ i, 0 < ratesFin i := fun i => hRates (e.symm i)
  have hLawFin : ∀ i, HasLaw (VFin i) (expMeasure (ratesFin i)) P := fun i => hLaw (e.symm i)
  have hIndepFin : iIndepFun VFin P := hIndep.precomp e.symm.injective
  have hRateSum : (∑ i, ratesFin i) = ∑ z', rates z' := e.symm.sum_comp rates
  have hStrict (ω : Ω) : ω ∈ finiteIndexedStrictWinnerEvent V z ↔
      ω ∈ finiteStrictWinnerEvent VFin (e z) := by
    constructor
    · intro hz j hj
      simpa [VFin] using hz (e.symm j) (by
        intro heq
        exact hj (by simpa using congrArg e heq))
    · intro hz z' hz'
      simpa [VFin] using hz (e z') (by
        intro heq
        exact hz' (e.injective heq))
  have hSucc (ω : Ω) : ω ∈ finiteStrictWinnerEvent VFin (e z) ↔
      ∀ j : Fin (Fintype.card E - 1), VFin (e z) ω < VFin ((e z).succAbove j) ω := by
    constructor
    · intro hz j
      exact hz ((e z).succAbove j) (Fin.succAbove_ne (e z) j)
    · intro hz i hi
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
      exact hz j
  have hEvent : {ω | t ≤ V z ω ∧ finiteIndexedClockWinnerIndex V ω = some z} =
      {ω | t ≤ VFin (e z) ω ∧
        ∀ j : Fin (Fintype.card E - 1),
          VFin (e z) ω < VFin ((e z).succAbove j) ω} := by
    ext ω
    change (t ≤ V z ω ∧ finiteIndexedClockWinnerIndex V ω = some z) ↔ _
    rw [finiteIndexedClockWinnerIndex_eq_some_iff]
    constructor
    · rintro ⟨htV, hw⟩
      refine ⟨by simpa [VFin] using htV, ?_⟩
      exact (hSucc ω).1 ((hStrict ω).mp hw)
    · rintro ⟨htV, hw⟩
      refine ⟨by simpa [VFin] using htV, ?_⟩
      exact (hStrict ω).mpr ((hSucc ω).2 hw)
  rw [hEvent, finite_clock_winner_joint_formula P ratesFin hRatesFin VFin
    hLawFin hIndepFin (e z) t ht, hRateSum]
  simp [ratesFin]

/-- The finite transported winner exists almost surely; in particular its
`Option` representation is never `none` almost surely. -/
theorem finite_indexedClockWinnerIndex_ne_none_ae
    {E Ω : Type*} [Fintype E] [Nonempty E] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (rates : E → ℝ) (V : E → Ω → ℝ)
    (hRates : ∀ z, 0 < rates z)
    (hLaw : ∀ z, HasLaw (V z) (expMeasure (rates z)) P)
    (hMeas : ∀ z, Measurable (V z)) (hIndep : iIndepFun V P) :
    ∀ᵐ ω ∂P, finiteIndexedClockWinnerIndex V ω ≠ none := by
  filter_upwards [finite_indexedClockMinimumENNReal_attained_ae P rates V hRates
    hLaw hMeas hIndep] with ω hω
  rcases hω with ⟨z, hz, _⟩
  have hWinner : finiteIndexedClockWinnerIndex V ω = some z :=
    (finiteIndexedClockWinnerIndex_eq_some_iff V ω z).2 hz.1
  rw [hWinner]
  simp

/-- Minimum law for any finite nonempty index type, by the source's finite
section calculation transported through an equivalence with `Fin`. -/
theorem finite_indexedClockMinimumReal_hasLaw
    {E Ω : Type*} [Fintype E] [Nonempty E] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (rates : E → ℝ) (V : E → Ω → ℝ)
    (hRates : ∀ z, 0 < rates z)
    (hLaw : ∀ z, HasLaw (V z) (expMeasure (rates z)) P)
    (hMeas : ∀ z, Measurable (V z)) (hIndep : iIndepFun V P) :
    HasLaw (indexedClockMinimumReal V) (expMeasure (∑ z, rates z)) P := by
  let e := finiteClockEquivFinSucc E
  let ratesFin : Fin (Fintype.card E - 1 + 1) → ℝ := fun i => rates (e.symm i)
  let VFin : Fin (Fintype.card E - 1 + 1) → Ω → ℝ := fun i => V (e.symm i)
  have hRatesFin : ∀ i, 0 < ratesFin i := fun i => hRates (e.symm i)
  have hLawFin : ∀ i, HasLaw (VFin i) (expMeasure (ratesFin i)) P := fun i => hLaw (e.symm i)
  have hMeasFin : ∀ i, Measurable (VFin i) := fun i => hMeas (e.symm i)
  have hIndepFin : iIndepFun VFin P := hIndep.precomp e.symm.injective
  have hRateSum : (∑ i, ratesFin i) = ∑ z, rates z := e.symm.sum_comp rates
  have hMin : indexedClockMinimumReal V = indexedClockMinimumReal VFin := by
    funext ω
    apply congrArg ENNReal.toReal
    unfold indexedClockMinimumENNReal
    exact e.iInf_congr fun i => by simp [VFin]
  rw [hMin, ← hRateSum]
  exact finite_clock_minimumReal_hasLaw P ratesFin hRatesFin VFin hLawFin hMeasFin hIndepFin

/-- Literal minimum-equals-clock probability for any finite nonempty index
type. -/
theorem finite_indexedClockMinimum_eq_clock_probability
    {E Ω : Type*} [Fintype E] [Nonempty E] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (rates : E → ℝ) (V : E → Ω → ℝ)
    (hRates : ∀ z, 0 < rates z)
    (hLaw : ∀ z, HasLaw (V z) (expMeasure (rates z)) P)
    (hMeas : ∀ z, Measurable (V z)) (hIndep : iIndepFun V P) (z : E) :
    P {ω | indexedClockMinimumReal V ω = V z ω} =
      ENNReal.ofReal (rates z / ∑ z', rates z') := by
  let e := finiteClockEquivFinSucc E
  let ratesFin : Fin (Fintype.card E - 1 + 1) → ℝ := fun i => rates (e.symm i)
  let VFin : Fin (Fintype.card E - 1 + 1) → Ω → ℝ := fun i => V (e.symm i)
  have hRatesFin : ∀ i, 0 < ratesFin i := fun i => hRates (e.symm i)
  have hLawFin : ∀ i, HasLaw (VFin i) (expMeasure (ratesFin i)) P := fun i => hLaw (e.symm i)
  have hMeasFin : ∀ i, Measurable (VFin i) := fun i => hMeas (e.symm i)
  have hIndepFin : iIndepFun VFin P := hIndep.precomp e.symm.injective
  have hRateSum : (∑ i, ratesFin i) = ∑ z', rates z' := e.symm.sum_comp rates
  have hMin : indexedClockMinimumReal V = indexedClockMinimumReal VFin := by
    funext ω
    apply congrArg ENNReal.toReal
    unfold indexedClockMinimumENNReal
    exact e.iInf_congr fun i => by simp [VFin]
  have hEvent : {ω | indexedClockMinimumReal V ω = V z ω} =
      {ω | indexedClockMinimumReal VFin ω = VFin (e z) ω} := by
    ext ω
    rw [hMin]
    simp [VFin]
  rw [hEvent, finite_clock_minimum_eq_clock_probability P ratesFin hRatesFin VFin
    hLawFin hMeasFin hIndepFin (e z), hRateSum]
  simp [ratesFin]

/-- Minimum–winner independence for any finite nonempty index type. -/
theorem finite_indexedClockMinimum_indep_winnerIndex
    {E Ω : Type*} [Fintype E] [Nonempty E] [MeasurableSpace Ω]
    [MeasurableSpace (Option E)] [DiscreteMeasurableSpace (Option E)]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (rates : E → ℝ) (V : E → Ω → ℝ)
    (hRates : ∀ z, 0 < rates z)
    (hLaw : ∀ z, HasLaw (V z) (expMeasure (rates z)) P)
    (hMeas : ∀ z, Measurable (V z)) (hIndep : iIndepFun V P) :
    indexedClockMinimumReal V ⟂ᵢ[P] finiteIndexedClockWinnerIndex V := by
  let e := finiteClockEquivFinSucc E
  let ratesFin : Fin (Fintype.card E - 1 + 1) → ℝ := fun i => rates (e.symm i)
  let VFin : Fin (Fintype.card E - 1 + 1) → Ω → ℝ := fun i => V (e.symm i)
  letI : MeasurableSpace (Option (Fin (Fintype.card E - 1 + 1))) := ⊤
  letI : DiscreteMeasurableSpace (Option (Fin (Fintype.card E - 1 + 1))) := ⟨fun _ => trivial⟩
  letI : MeasurableSingletonClass (Option (Fin (Fintype.card E - 1 + 1))) := inferInstance
  have hRatesFin : ∀ i, 0 < ratesFin i := fun i => hRates (e.symm i)
  have hLawFin : ∀ i, HasLaw (VFin i) (expMeasure (ratesFin i)) P := fun i => hLaw (e.symm i)
  have hMeasFin : ∀ i, Measurable (VFin i) := fun i => hMeas (e.symm i)
  have hIndepFin : iIndepFun VFin P := hIndep.precomp e.symm.injective
  have hMin : indexedClockMinimumReal V = indexedClockMinimumReal VFin := by
    funext ω
    apply congrArg ENNReal.toReal
    unfold indexedClockMinimumENNReal
    exact e.iInf_congr fun i => by simp [VFin]
  have hFinite := finite_clock_minimumReal_indep_winnerIndex P ratesFin hRatesFin VFin
    hLawFin hMeasFin hIndepFin
  have hMap : Measurable (Option.map e.symm) := Measurable.of_discrete
  have hMapped := hFinite.comp measurable_id hMap
  rw [hMin]
  change indexedClockMinimumReal VFin ⟂ᵢ[P]
    (fun ω => Option.map e.symm (finiteClockWinnerIndex VFin ω))
  exact hMapped


end ProSto.Poisson
