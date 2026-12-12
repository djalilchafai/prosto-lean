import ProSto.Markov.SourceBoltzmannGibbsLaw
import ProSto.Appendices.SourceCountableProbabilityMeasures
import Mathlib.Analysis.Normed.Group.Tannery

/-! Concentration of the original countable Gibbs law at low temperature. -/
open Filter MeasureTheory ProSto.Appendices
open scoped Topology
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [Nonempty E]

/-- One finite partition function suffices for existence and finite multiplicity
of the minimum, also on a countably infinite configuration space. -/
theorem gibbs_finite_minimizers (V : E → ℝ) (b : ℝ) (hb : 0 < b)
    (finite : Summable fun x => Real.exp (-(b * V x))) :
    ∃ z : E, (∀ x, V z ≤ V x) ∧ {x | V x = V z}.Finite := by
  classical
  let a : E := Classical.choice ‹Nonempty E›
  have small := finite.tendsto_cofinite_zero.eventually_lt_const (Real.exp_pos (-(b*V a)))
  have sub x : ¬Real.exp (-(b*V x)) < Real.exp (-(b*V a)) ↔ V x ≤ V a := by
    rw [not_lt,Real.exp_le_exp,neg_le_neg_iff,mul_le_mul_iff_right₀ hb]
  have fs : {x | V x ≤ V a}.Finite := by simpa only [sub] using Filter.eventually_cofinite.mp small
  have mem : a ∈ fs.toFinset := fs.mem_toFinset.mpr (show V a ≤ V a from le_rfl)
  obtain ⟨z,hz,minimum⟩ := fs.toFinset.exists_min_image V ⟨a,mem⟩
  have least (x) : V z ≤ V x := by
    by_cases e : V x ≤ V a
    · exact minimum _ (fs.mem_toFinset.mpr e)
    · exact (minimum _ mem).trans (le_of_not_ge e)
  refine ⟨z,least,fs.subset ?_⟩
  intro x hx
  change V x ≤ V a
  rw [show V x = V z from hx]
  exact least a

/-- Eventwise convergence to the uniform law on all minimizers, and monotonicity
of the total probability assigned to those minimizers. -/
theorem gibbs_low_temperature_uniform_limit (V : E → ℝ) (b : ℝ) (hb : 0 < b)
    (finite : Summable fun x => Real.exp (-(b * V x))) :
    ∃ (z : E) (M : Finset E), M.Nonempty ∧ (∀ x, x ∈ M ↔ V x = V z) ∧
      (∀ x, V z ≤ V x) ∧
      (∀ t, b ≤ t → IsProbabilityMeasure (gibbsMeasure (fun x => t * V x))) ∧
      (∀ A : Set E, Tendsto (fun t : ℝ => (gibbsMeasure (fun x => t * V x)).real A)
          atTop (𝓝 (((A ∩ (M : Set E)).ncard : ℝ) / M.card))) ∧
      MonotoneOn (fun t => (gibbsMeasure (fun x => t * V x)).real M) (Set.Ici b) := by
  classical
  obtain ⟨z,least,fM⟩ := gibbs_finite_minimizers V b hb finite
  let M := fM.toFinset
  have mem (x) : x ∈ M ↔ V x = V z := fM.mem_toFinset
  have nz : M.Nonempty := ⟨z,(mem _).mpr rfl⟩
  let w (t : ℝ) (x : E) := Real.exp (t * (V z - V x))
  let raw (t : ℝ) (x : E) := Real.exp (-(t * V x))
  have weight t x : w t x = Real.exp (t * V z) * raw t x := by
    unfold w raw
    rw [←Real.exp_add];congr 1;ring
  have orig t x : raw t x = Real.exp (-(t * V z)) * w t x := by
    change Real.exp _ = Real.exp _ * Real.exp _
    rw [← Real.exp_add];congr 1;ring
  have swb : Summable (w b) := (finite.mul_left _).congr (fun x => (weight b x).symm)
  have point (t u : ℝ) (htu : t ≤ u) (x : E) : w u x ≤ w t x :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right htu (sub_nonpos.mpr (least x)))
  have sw t (ht : b ≤ t) := Summable.of_nonneg_of_le (fun x => (Real.exp_pos _).le : ∀ x, 0 ≤ w t x)
    (point _ _ ht) swb
  have sr t (ht : b ≤ t) : Summable (raw t) :=
    ((sw t ht).mul_left _).congr (fun x => (orig t x).symm)
  have pm t (ht : b ≤ t) := (gibbs_probability_and_atoms (fun x => t * V x) (sr t ht)).2.1
  have zp t (ht : b ≤ t) : 0 < ∑' x, w t x :=
    (sw t ht).tsum_pos (fun _ => (Real.exp_pos _).le) z (Real.exp_pos _)
  have measure t (ht : b ≤ t) (A : Set E) :
      (gibbsMeasure (fun x => t * V x)).real A = (∑' x : A, w t x) / ∑' x, w t x := by
    let := pm t ht
    rw [Measure.real,←sourceProbabilityMass_set]
    change (∑' x : A, (gibbsMeasure (fun x => t * V x)).real {x.val}) = _
    have scal : (∑' x, w t x) = Real.exp (t * V z) * gibbsPartitionSum (fun x => t * V x) := by
      simp only [gibbsPartitionSum,weight,tsum_mul_left,raw]
    rw [←tsum_div_const]
    apply tsum_congr;intro x
    rw [((gibbs_probability_and_atoms _ (sr t ht)).2.2 x.val).1,weight,scal]
    exact (mul_div_mul_left _ _ (Real.exp_ne_zero _)).symm
  let indicator (x : E) : ℝ := if x∈M then 1 else 0
  have lim x : Tendsto (fun t => w t x) atTop (𝓝 (indicator x)) := by
    by_cases h : x ∈ M
    · simp [w,indicator,h,(mem x).mp h]
    · have lt : V z < V x := lt_of_le_of_ne (least x) (Ne.symm (mt (mem x).mpr h))
      simp only [indicator,ite_eq_right h]
      exact Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg (sub_neg.mpr lt))
  have card (A : Set E) : (∑' x : A, indicator x.val) = ((A ∩ (M : Set E)).ncard : ℝ) := by
    let F := M.filter (· ∈ A)
    have seteq : (F : Set E) = A ∩ (M : Set E) := by ext; simp [F,and_comm]
    rw [←seteq,Set.ncard_coe_finset,tsum_subtype A]
    have off (x : E) (hx : x ∉ F) : A.indicator indicator x = 0 := by
      by_cases a : x ∈ A
      · have hm : x ∉ M := fun h => hx (Finset.mem_filter.mpr ⟨h,a⟩)
        simp [a,indicator,hm]
      · simp [a]
    rw [tsum_eq_sum (s:=F) off]
    trans ∑ _ ∈ F, (1 : ℝ)
    · apply Finset.sum_congr rfl;intro x hx
      obtain ⟨m,a⟩ := Finset.mem_filter.mp hx
      simp [indicator,m,a]
    · simp
  have denom : Tendsto (fun t => ∑' x, w t x) atTop (𝓝 (M.card : ℝ)) := by
    have eq : (∑' x, indicator x) = (M.card : ℝ) := by
      rw [tsum_eq_sum (s:=M) (fun x hx => by simp [indicator,hx])]
      simp [indicator]
    rw [←eq]
    apply tendsto_tsum_of_dominated_convergence swb lim
    filter_upwards [eventually_ge_atTop b] with t ht x
    exact (Real.norm_of_nonneg (show 0 ≤ w t x from (Real.exp_pos _).le)).trans_le (point _ _ ht x)
  refine ⟨z,M,nz,mem,least,pm,fun A => ?_,?_⟩
  · have num : Tendsto (fun t => ∑' x : A, w t x) atTop (𝓝 ((A ∩ (M : Set E)).ncard : ℝ)) := by
      rw [←card A]
      apply tendsto_tsum_of_dominated_convergence (swb.subtype _) (fun x => lim x.val)
      filter_upwards [eventually_ge_atTop b] with t ht x
      exact (Real.norm_of_nonneg (Real.exp_pos _).le).trans_le (point _ _ ht x)
    exact (num.div denom (Nat.cast_ne_zero.mpr nz.card_pos.ne')).congr' <|
      (eventually_ge_atTop b).mono fun t ht => (measure t ht A).symm
  · have mass t (ht : b ≤ t) : (gibbsMeasure (fun x => t * V x)).real M = M.card / ∑' x, w t x := by
      rw [measure t ht]
      congr 1
      simp [w,fun x : (M : Set E) => (mem _).mp x.property]
    intro t ht u hu htu
    change (gibbsMeasure (fun x => t * V x)).real M ≤ (gibbsMeasure (fun x => u * V x)).real M
    rw [mass t ht,mass u hu]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (zp _ hu)
      ((sw u hu).tsum_le_tsum (point _ _ htu) (sw t ht))
end ProSto.Markov
