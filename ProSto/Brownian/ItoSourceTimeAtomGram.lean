import ProSto.Brownian.ItoSourceElementaryProductEnergy
import ProSto.Brownian.ItoSourceOverlappingIncrementCovariance

/-! Actual time×probability Gram identity for arbitrary finite interval
atoms. Overlaps and empty intervals are retained; no source second-moment
factorization or time-density contract is assumed. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section

def itoSourceTimeAtom {Ω : Type*} (U : Ω → ℝ) (s t : ℝ≥0) (p : ℝ × Ω) : ℝ :=
  if p.1∈Ioc (s : ℝ) (t : ℝ) then U p.2 else 0

lemma itoSourceTimeAtom_measurable {Ω : Type*} [MeasurableSpace Ω]
    (U : Ω → ℝ) (hU : Measurable U) (s t : ℝ≥0) : Measurable (itoSourceTimeAtom U s t) :=
  (hU.comp measurable_snd).ite (measurableSet_Ioc.preimage measurable_fst) measurable_const

lemma itoSourceTimeAtom_memLp {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (U : Ω → ℝ) (hU : Measurable U)
    (hU2 : MemLp U 2 P) {s t : ℝ≥0} (hst : s ≤ t) :
    MemLp (itoSourceTimeAtom U s t) 2 ((volume : Measure ℝ).prod P) := by
  let τ : ℕ → ℝ≥0 := fun i => if i=0 then s else t
  have hτ : Monotone τ := by
    intro i j hij
    by_cases hj : j=0
    · have hi : i=0 := Nat.eq_zero_of_le_zero (hij.trans_eq hj)
      simp [τ,hi,hj]
    · by_cases hi : i=0
      · simpa only [τ,ite_eq_left hi,ite_eq_right hj] using hst
      · simp [τ,hi,hj]
  have hh := itoSourceElementaryIntegrand_product_memLp τ hτ (fun _ => U) (fun _ => hU) (fun _ => hU2) 1
  convert hh using 1
  funext p
  simp [itoSourceTimeAtom,itoSourceElementaryIntegrand,itoSourceElementaryCell,τ]

lemma itoSource_nnreal_interval_real_volume (s t : ℝ≥0) :
    (volume : Measure ℝ).real (Ioc (s : ℝ) (t : ℝ))=((t-s : ℝ≥0) : ℝ) := by
  change ((volume : Measure ℝ) (Ioc (s : ℝ) (t : ℝ))).toReal=_
  rw [Real.volume_Ioc]
  by_cases hst : s ≤ t
  · rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (show (s : ℝ) ≤ t from hst)),NNReal.coe_sub hst]
  · have hts : t ≤ s := le_of_not_ge hst
    rw [tsub_eq_zero_of_le hts,NNReal.coe_zero]
    have hh : (t : ℝ)-(s : ℝ) ≤ 0 := sub_nonpos.mpr (show (t : ℝ) ≤ s from hts)
    rw [ENNReal.ofReal_eq_zero.mpr hh,ENNReal.toReal_zero]

/-- The actual product-measure inner product of two interval atoms is the
actual overlap length times the actual original-space coefficient product. -/
theorem itoSourceTimeAtom_product_integral {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (U V : Ω → ℝ)
    (hU : Measurable U) (hV : Measurable V) (hU2 : MemLp U 2 P) (hV2 : MemLp V 2 P)
    {s t u v : ℝ≥0} (hst : s ≤ t) (huv : u ≤ v) :
    (∫ p : ℝ × Ω, itoSourceTimeAtom U s t p*itoSourceTimeAtom V u v p ∂(volume : Measure ℝ).prod P)=
      (((min t v-max s u : ℝ≥0) : ℝ))*∫ ω, U ω*V ω ∂P := by
  have hi := (itoSourceTimeAtom_memLp P U hU hU2 hst).integrable_mul
    (itoSourceTimeAtom_memLp P V hV hV2 huv)
  rw [integral_prod (fun p : ℝ × Ω => itoSourceTimeAtom U s t p*itoSourceTimeAtom V u v p) hi]
  have he : (fun r : ℝ => ∫ ω, itoSourceTimeAtom U s t (r,ω)*itoSourceTimeAtom V u v (r,ω) ∂P)=
      (Ioc ((max s u : ℝ≥0) : ℝ) ((min t v : ℝ≥0) : ℝ)).indicator
        (fun _ : ℝ => ∫ ω, U ω*V ω ∂P) := by
    funext r
    have hmem : r∈Ioc ((max s u : ℝ≥0) : ℝ) ((min t v : ℝ≥0) : ℝ) ↔
        r∈Ioc (s : ℝ) (t : ℝ) ∧ r∈Ioc (u : ℝ) (v : ℝ) := by
      simp only [NNReal.coe_max,NNReal.coe_min,mem_Ioc,max_lt_iff,le_min_iff]
      tauto
    have hmem' : r∈Ioc (max (s : ℝ) (u : ℝ)) (min (t : ℝ) (v : ℝ)) ↔
        r∈Ioc (s : ℝ) (t : ℝ) ∧ r∈Ioc (u : ℝ) (v : ℝ) := by
      simpa only [NNReal.coe_max,NNReal.coe_min] using hmem
    by_cases h1 : r∈Ioc (s : ℝ) (t : ℝ) <;> by_cases h2 : r∈Ioc (u : ℝ) (v : ℝ) <;>
      simp [itoSourceTimeAtom,Set.indicator_apply,NNReal.coe_max,NNReal.coe_min,hmem',h1,h2]
  rw [he,integral_indicator_const _ measurableSet_Ioc,smul_eq_mul,
    itoSource_nnreal_interval_real_volume]

end
end ProSto.Brownian
