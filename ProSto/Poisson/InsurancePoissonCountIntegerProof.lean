import ProSto.Poisson.InsurancePoissonRuinDriftModel
import ProSto.Poisson.PpsCharacterizationCountingIndependence
import ProSto.Poisson.PpsCharacterizationCountingIncrementLaw
import ProSto.Poisson.PpsLongTimePoissonProcessBridge
import ProSto.Poisson.PpsCharacterizationCountingToIncrements
/-! Exam2025:377–388, printed Poisson-count unit-increment proof.
All stationary Poisson finite-increment properties and actual unit iidness
are derived from the original primitive insurance clock. The native strong
law uses the accepted telescoping/integer-part route after deriving every
interface. The explicit displayed squeeze is stated for t>=1, its large-time
domain with nonzero normalizers. No limit, increment-law or independence
target contract is supplied as a premise. Unimported pending distinct review. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology
noncomputable section
namespace ProSto.Poisson

def insurancePoissonUnitIncrementNat {Ω : Type*} (E : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℕ :=
  sourcePoissonCount (fun i => E i ω) ((n+1:ℕ):ℝ≥0) - sourcePoissonCount (fun i => E i ω) (n:ℝ≥0)

theorem insurancePoissonCount_monotone (w : ℕ → ℝ)
    (hw : ∀ i, 0 < w i) (hu : ∀ x : ℝ, ∃ n, x < sourcePoissonArrival w n) :
    Monotone (sourcePoissonPath w) := by
  intro s t hst
  have hs := (sourcePoissonCount_eq_iff_bracket w s s.prop hw hu _).mp rfl
  have ht := (sourcePoissonCount_eq_iff_bracket w t t.prop hw hu _).mp rfl
  by_contra hn
  have hi : sourcePoissonCount w t+1 ≤ sourcePoissonCount w s := by
    change ¬ sourcePoissonCount w s ≤ sourcePoissonCount w t at hn
    omega
  have ha := (sourcePoissonArrival_strictMono w hw).monotone hi
  have hstR : (s:ℝ) ≤ (t:ℝ) := hst
  linarith

theorem InsurancePoissonRuinDriftModel.actual_poisson_increments
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E X : ℕ → Ω → ℝ} {rate mean second capital premium : ℝ}
    (h : InsurancePoissonRuinDriftModel P E X rate mean second capital premium) :
    PpsSourcePoissonIncrements P (fun ω t => sourcePoissonCount (fun i => E i ω) t) rate := by
  apply pps_source_counting_implies_poisson_increments P _ rate h.rate_pos
  exact ⟨E,h.wait_measurable,h.wait_law,h.wait_independent,Filter.Eventually.of_forall (fun _ _ _ => rfl)⟩

theorem InsurancePoissonRuinDriftModel.unit_increment_independent
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E X : ℕ → Ω → ℝ} {rate mean second capital premium : ℝ}
    (h : InsurancePoissonRuinDriftModel P E X rate mean second capital premium) :
    iIndepFun (insurancePoissonUnitIncrementNat E) P := by
  rw [iIndepFun_iff_finset]
  intro s
  let M : ℕ := s.sup id+1
  let f : s → Fin M := fun i => ⟨i.val, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.prop)⟩
  have hf : Function.Injective f := by
    intro i j hij
    apply Subtype.ext
    exact congrArg Fin.val hij
  let time : Fin (M+1) → ℝ≥0 := fun i => (i.val:ℝ≥0)
  have ht : Monotone time := by
    intro i j hij
    change (i.val:ℝ≥0) ≤ (j.val:ℝ≥0)
    exact_mod_cast (show i.val ≤ j.val from hij)
  have hi := pps_counting_increment_families_independent P E h.wait_measurable rate h.rate_pos
    h.wait_law h.wait_independent M time ht
  change iIndepFun (fun i : s => insurancePoissonUnitIncrementNat E i.val) P
  apply (iIndepFun.precomp hf hi).congr
  intro i
  filter_upwards [] with ω
  rfl

theorem InsurancePoissonRuinDriftModel.unit_increment_law
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E X : ℕ → Ω → ℝ} {rate mean second capital premium : ℝ}
    (h : InsurancePoissonRuinDriftModel P E X rate mean second capital premium) (n : ℕ) :
    HasLaw (insurancePoissonUnitIncrementNat E n) (poissonMeasure (Real.toNNReal rate)) P := by
  have hh := pps_counting_increment_poisson_law P E h.wait_measurable rate h.rate_pos
    h.wait_law h.wait_independent (n:ℝ≥0) ((n+1:ℕ):ℝ≥0) (by exact_mod_cast Nat.le_succ n)
  change HasLaw (fun ω => sourcePoissonCount (fun i => E i ω) ((n+1:ℕ):ℝ≥0) -
    sourcePoissonCount (fun i => E i ω) (n:ℝ≥0)) _ P
  simpa [sourcePoissonIidPath,sourcePoissonPath,
    Nat.cast_add,show rate*((n:ℝ)+1-(n:ℝ))=rate by ring] using hh

theorem InsurancePoissonRuinDriftModel.count_strongLaw_via_unit_increments
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E X : ℕ → Ω → ℝ} {rate mean second capital premium : ℝ}
    (h : InsurancePoissonRuinDriftModel P E X rate mean second capital premium) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => (sourcePoissonCount (fun i => E i ω) t:ℝ)/(t:ℝ))
      atTop (𝓝 rate) := by
  let N : ℝ≥0 → Ω → ℕ := fun t ω => sourcePoissonCount (fun i => E i ω) t
  let Z : ℕ → Ω → ℝ := fun n ω => (N ((n+1:ℕ):ℝ≥0) ω:ℝ)-(N (n:ℝ≥0) ω:ℝ)
  have hg := sourcePoisson_clock_good_ae P E rate h.rate_pos h.wait_law h.wait_independent
  have hEq (n : ℕ) : (fun ω => (insurancePoissonUnitIncrementNat E n ω:ℝ)) =ᵐ[P] Z n := by
    filter_upwards [hg] with ω hw
    exact Nat.cast_sub (insurancePoissonCount_monotone _ hw.1 hw.2 (by exact_mod_cast Nat.le_succ n))
  have hZlaw (n : ℕ) : HasLaw (Z n) (realPoissonUnitLaw (Real.toNNReal rate)) P := by
    have hc : HasLaw (fun k : ℕ => (k:ℝ)) (realPoissonUnitLaw (Real.toNNReal rate))
        (poissonMeasure (Real.toNNReal rate)) := ⟨by fun_prop,rfl⟩
    exact (hc.comp (h.unit_increment_law n)).congr (hEq n).symm
  have hZi : iIndepFun Z P := by
    have hh : iIndepFun (fun n ω => (insurancePoissonUnitIncrementNat E n ω:ℝ)) P := h.unit_increment_independent.comp (fun (_ : ℕ) (n : ℕ) => (n:ℝ)) (fun _ => by fun_prop)
    exact hh.congr hEq
  apply ae_tendsto_count_ratio_of_poisson_unit_increments N rate h.rate_pos
  · filter_upwards [hg] with ω hw
    apply (sourcePoissonCount_eq_iff_bracket _ 0 (by norm_num) hw.1 hw.2 0).mpr
    constructor
    · simp [sourcePoissonArrival]
    · simpa [sourcePoissonArrival] using hw.1 0
  · filter_upwards [hg] with ω hw
    exact insurancePoissonCount_monotone _ hw.1 hw.2
  · exact hZlaw
  · exact fun i j hij => hZi.indepFun hij

def insurancePoissonRealUnitIncrement (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  (sourcePoissonCount w ((n+1:ℕ):ℝ≥0):ℝ)-(sourcePoissonCount w (n:ℝ≥0):ℝ)

theorem insurancePoisson_unit_increment_sum (w : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, insurancePoissonRealUnitIncrement w k) =
      (sourcePoissonCount w (n:ℝ≥0):ℝ)-(sourcePoissonCount w 0:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,ih]; dsimp only [insurancePoissonRealUnitIncrement]; ring

theorem insurancePoisson_count_floor_squeeze (w : ℕ → ℝ)
    (hw : ∀ i, 0 < w i) (hu : ∀ x : ℝ, ∃ n, x < sourcePoissonArrival w n)
    (t : ℝ≥0) (ht : 1 ≤ t) :
    let n := Nat.floor (t:ℝ)
    ((∑ k ∈ Finset.range n, insurancePoissonRealUnitIncrement w k)/(n:ℝ))*((n:ℝ)/(t:ℝ)) ≤
      (sourcePoissonCount w t:ℝ)/(t:ℝ) ∧
    (sourcePoissonCount w t:ℝ)/(t:ℝ) ≤
      ((∑ k ∈ Finset.range (n+1), insurancePoissonRealUnitIncrement w k)/((n+1:ℕ):ℝ))*(((n+1:ℕ):ℝ)/(t:ℝ)) := by
  dsimp only
  let n := Nat.floor (t:ℝ)
  have htR : (1:ℝ) ≤ (t:ℝ) := ht
  have ht0 : 0 < (t:ℝ) := by linarith
  have hnNat : 1 ≤ n := Nat.le_floor (by simpa only [Nat.cast_one] using htR)
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1 : 0 < ((n+1:ℕ):ℝ) := by positivity
  have hzero : sourcePoissonCount w 0 = 0 := by
    apply (sourcePoissonCount_eq_iff_bracket _ 0 (by norm_num) hw hu 0).mpr
    constructor
    · simp [sourcePoissonArrival]
    · simpa [sourcePoissonArrival] using hw 0
  have hle : (n:ℝ≥0) ≤ t := by exact_mod_cast (Nat.floor_le t.prop)
  have hge : t ≤ ((n+1:ℕ):ℝ≥0) := by exact_mod_cast (Nat.lt_floor_add_one (t:ℝ)).le
  have hlo : (sourcePoissonCount w (n:ℝ≥0):ℝ) ≤ (sourcePoissonCount w t:ℝ) := by
    exact_mod_cast (insurancePoissonCount_monotone w hw hu hle)
  have hhi : (sourcePoissonCount w t:ℝ) ≤ (sourcePoissonCount w ((n+1:ℕ):ℝ≥0):ℝ) := by
    exact_mod_cast (insurancePoissonCount_monotone w hw hu hge)
  have hLoEq : ((∑ k ∈ Finset.range n, insurancePoissonRealUnitIncrement w k)/(n:ℝ))*((n:ℝ)/(t:ℝ)) =
      (sourcePoissonCount w (n:ℝ≥0):ℝ)/(t:ℝ) := by
    rw [insurancePoisson_unit_increment_sum,hzero,Nat.cast_zero,sub_zero]
    field_simp [ne_of_gt hn0,ne_of_gt ht0]
  have hHiEq : ((∑ k ∈ Finset.range (n+1), insurancePoissonRealUnitIncrement w k)/((n+1:ℕ):ℝ))*(((n+1:ℕ):ℝ)/(t:ℝ)) =
      (sourcePoissonCount w ((n+1:ℕ):ℝ≥0):ℝ)/(t:ℝ) := by
    rw [insurancePoisson_unit_increment_sum,hzero,Nat.cast_zero,sub_zero]
    field_simp [ne_of_gt hn1,ne_of_gt ht0]
  change _ ≤ (sourcePoissonCount w t:ℝ)/(t:ℝ) ∧ (sourcePoissonCount w t:ℝ)/(t:ℝ) ≤ _
  rw [hLoEq,hHiEq]
  exact ⟨div_le_div_of_nonneg_right hlo ht0.le,div_le_div_of_nonneg_right hhi ht0.le⟩

end ProSto.Poisson
