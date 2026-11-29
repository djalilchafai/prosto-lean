import ProSto.Markov.CvAperExpFiniFullSourceTheorem
import Mathlib.Analysis.SpecificLimits.Normed

/-! The finite uniform return-moment interpretation of the archived mixing-rate display. -/
open MeasureTheory Filter ProSto.Appendices Set
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E]

def uniformReturnMoment (Q : E → E → ℝ≥0∞) (rows : ∀ x, ∑' y,Q x y=1) (k : ℕ) : ℝ≥0∞ :=
  ⨆ x, ∫⁻ ω, (optionNatToENNReal (actualFirstReturn x ω))^k ∂(canonicalSourceLawFrom Q rows x).measure

private lemma firstMoment_le_uniform (Q : E → E → ℝ≥0∞) (rows : ∀ x, ∑' y,Q x y=1)
    (k : ℕ) (hk : 0<k) (x : E) : canonicalMeanReturnTime Q rows x ≤ uniformReturnMoment Q rows k := by
  unfold uniformReturnMoment canonicalMeanReturnTime
  refine le_trans (lintegral_mono fun ω => le_self_pow₀ ?_ hk.ne') (le_iSup (fun y : E => ∫⁻ ω, (optionNatToENNReal (actualFirstReturn y ω))^k ∂(canonicalSourceLawFrom Q rows y).measure) x)
  have h := actualFirstReturn_isFirstHitFamily x ω
  cases e : actualFirstReturn x ω with
  | none => simp [optionNatToENNReal]
  | some t =>
    simp only [IsFirstHitTime,e] at h
    change (1 : ℝ≥0∞) ≤ (t : ℝ≥0∞)
    exact_mod_cast (show 1 ≤ t from h.1)

private lemma finite_of_uniform (μ : Measure E) [IsProbabilityMeasure μ] (M : ℝ≥0∞) (hM : M ≠ ⊤)
    (h : ∀ x, M⁻¹ ≤ μ {x}) : Finite E := by
  have f := ENNReal.finite_const_le_of_tsum_ne_top
    ((probabilityMeasure_atom_sum μ inferInstance).trans_ne ENNReal.one_ne_top) (ENNReal.inv_ne_zero.mpr hM)
  have all : (univ : Set E).Finite := f.subset (fun x _ => h x)
  exact finite_univ_iff.mp all

private lemma poly_geometric (r k : ℕ) (hr : 0<r) {ρ : ℝ} (hp : 0≤ρ) (hlt : ρ<1) :
    Tendsto (fun n : ℕ => (n:ℝ)^k*ρ^(n/r)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => n/r) atTop atTop := by
    apply tendsto_atTop.mpr
    intro N
    exact eventually_atTop.mpr ⟨N*r,fun _ h => (Nat.le_div_iff_mul_le hr).mpr h⟩
  have t := (tendsto_pow_const_mul_const_pow_of_lt_one k hp hlt).comp ht
  have upper := t.const_mul ((2*(r:ℝ))^k)
  simp only [mul_zero] at upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
  · exact Eventually.of_forall fun _ => by positivity
  · filter_upwards [eventually_ge_atTop r] with n hn
    have hq : 1≤n/r := (Nat.le_div_iff_mul_le hr).mpr (by simpa using hn)
    have hm : n ≤ (2*r)*(n/r) := by
      have bound := Nat.mod_lt n hr
      have eq := Nat.mod_add_div n r
      have pos : r ≤ r*(n/r) := by simpa using (Nat.mul_le_mul_left r hq)
      rw [Nat.mul_assoc,two_mul]
      omega
    have hreal : (n:ℝ) ≤ (2*(r:ℝ))*((n/r:ℕ):ℝ) := by exact_mod_cast hm
    change (n:ℝ)^k*ρ^(n/r) ≤ _ * (((n/r:ℕ):ℝ)^k*ρ^(n/r))
    rw [←mul_assoc,←mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hreal _) (by positivity)

theorem uniform_return_moment_implies_polynomial_mixing (K : E → E → ℝ) (hn : ∀ x y,0≤K x y)
    (hr : ∀ x,∑' y,K x y=1) (hi : RealKernelIrreducible K) (z : E)
    (aper : sourceKernelPeriod K z = 1) (μ : Measure E) [IsProbabilityMeasure μ]
    (inv : InvariantENNWeight (realKernelENN K) (fun x => μ {x})) (k : ℕ) (hk : 0<k) :
    let Q := realKernelENN K
    let rows := sourcePeriodENN_rows K hn hr
    let M := uniformReturnMoment Q rows k
    M ≠ ⊤ → Finite E ∧ ∀ ν : Measure E, IsProbabilityMeasure ν →
      let d := fun n => sourceTotalVariation (sourceKernelLawMeasure Q ν n) μ
      Tendsto (fun n : ℕ => (n:ℝ)^k*d n) atTop (𝓝 0) ∧
      Asymptotics.IsBigO atTop (fun n : ℕ => (n:ℝ)^k*d n) (fun _ => M.toReal) := by
  intro Q rows M hM
  have ir (a b : E) : sourceKernelLeads Q a b := by
    obtain ⟨n,h,hpos⟩ := hi a b
    exact ⟨n,h,(realKernelPower_pos_iff_countableKernelPower_pos K hn
      (realKernelPower_bounds_and_convolution_summable K hn hr).2 _ _ _).mp hpos⟩
  have kac := (irreducible_invariantProbability_positiveRecurrent Q rows _ inv
    (probabilityMeasure_atom_sum μ inferInstance) ir).2
  have bound (x : E) := firstMoment_le_uniform Q rows k hk x
  have fin := finite_of_uniform μ M hM fun x => (ENNReal.inv_le_inv.mpr (bound x)).trans_eq (kac x).2.symm
  refine ⟨fin,?_⟩
  letI := Fintype.ofFinite E
  obtain ⟨r,hp,ρ,hρ,hρ',_,rates⟩ := cv_aper_exp_fini_full_source_theorem K hn hr hi z aper
  intro ν hν d
  have speed : Tendsto (fun n : ℕ => (n:ℝ)^k*d n) atTop (𝓝 0) := by
    apply squeeze_zero _ _ (poly_geometric r k hp hρ.le hρ')
    · intro n
      apply mul_nonneg (by positivity)
      letI := sourceKernelLawMeasure_probability Q rows ν hν n
      change 0 ≤ sourceTotalVariation (sourceKernelLawMeasure Q ν n) μ
      rw [sourceTotalVariation_attained]
      exact abs_nonneg _
    · intro n
      exact mul_le_mul_of_nonneg_left ((rates μ inferInstance inv).1 ν hν n) (by positivity)
  refine ⟨speed,Asymptotics.isBigO_iff.mpr ⟨1,?_⟩⟩
  have one : 1 ≤ M := (one_le_canonicalMeanReturnTime Q rows z).trans (bound z)
  have pos : 0 < M.toReal := ENNReal.toReal_pos (one_pos.trans_le one).ne' hM
  filter_upwards [speed.norm.eventually_lt_const (by simpa using pos : ‖(0:ℝ)‖<M.toReal)] with n h
  simpa [Real.norm_eq_abs,abs_of_pos pos] using h.le

end ProSto.Markov
