import ProSto.Brownian.RegbmFixedTimeShift
import ProSto.Brownian.RegbmDeterministicCritical

/-! The full regbm conclusion. Fixed rational shifts suffice to exclude a
square-root Hölder bound on every nontrivial interval on a single event of
probability one. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem regbm_no_half_holder_interval {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0→Ω→ℝ)
    (hm : ∀t,Measurable (B t)) (hi : HasIndepIncrements B P)
    (hl : ∀s t : ℝ≥0,s≤t→HasLaw (fun ω=>B t ω-B s ω) (gaussianReal 0 (t-s)) P)
    (hc : ∀ᵐ ω ∂P,Continuous (fun t=>B t ω)) :
    ∀ᵐ ω ∂P,∀a b : ℝ≥0,a<b→¬∃c:ℝ,
      ∀u∈Icc a b,∀v∈Icc a b,
        |B v ω-B u ω| ≤ c*Real.sqrt |(v:ℝ)-(u:ℝ)| := by
  have hq (q:ℚ) := regbm_fixed_time P B hm hi hl hc (Real.toNNReal (q:ℝ))
  filter_upwards [ae_all_iff.mpr hq] with ω hω
  intro a b hab
  obtain ⟨q,haq,hqb⟩ := exists_rat_btwn (show (a:ℝ)<(b:ℝ) from hab)
  let s : ℝ≥0 := Real.toNNReal (q:ℝ)
  have hqpos : 0≤(q:ℝ) := a.property.trans haq.le
  have hscoe : (s:ℝ)=(q:ℝ) := Real.toNNReal_of_nonneg hqpos |> congrArg NNReal.toReal
  have has : a<s := by exact_mod_cast (show (a:ℝ)<(s:ℝ) by rw [hscoe];exact haq)
  have hsb : s<b := by exact_mod_cast (show (s:ℝ)<(b:ℝ) by rw [hscoe];exact hqb)
  rintro ⟨c,hc⟩
  apply lli_limsup_excludes_local_half_bound (fun t=>B (s+t) ω-B s ω) (hω q).2
  refine ⟨b-s,c,tsub_pos_of_lt hsb,?_⟩
  intro t _ ht
  have hst : s+t≤b := by
    calc s+t ≤ s+(b-s) := by gcongr
         _ = b := add_tsub_cancel_of_le hsb.le
  have hh := hc s ⟨has.le,hsb.le⟩ (s+t) ⟨has.le.trans (le_add_right le_rfl),hst⟩
  have he : |((s+t:ℝ≥0):ℝ)-(s:ℝ)|=(t:ℝ) := by
    simp only [NNReal.coe_add,add_sub_cancel_left]
    exact abs_of_nonneg (show (0:ℝ)≤(t:ℝ) from t.property)
  rw [he] at hh
  exact (le_abs_self _).trans hh

/-- The same literal half-Hölder exclusion in Mathlib's metric notation. -/
theorem regbm_no_holderOnWith_half {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0→Ω→ℝ)
    (hm : ∀t,Measurable (B t)) (hi : HasIndepIncrements B P)
    (hl : ∀s t : ℝ≥0,s≤t→HasLaw (fun ω=>B t ω-B s ω) (gaussianReal 0 (t-s)) P)
    (hc : ∀ᵐ ω ∂P,Continuous (fun t=>B t ω)) :
    ∀ᵐ ω ∂P,∀a b : ℝ≥0,a<b→∀C:ℝ≥0,
      ¬HolderOnWith C (1/2) (fun t=>B t ω) (Icc a b) := by
  filter_upwards [regbm_no_half_holder_interval P B hm hi hl hc] with ω hω
  intro a b hab C hC
  apply hω a b hab
  refine ⟨(C:ℝ),?_⟩
  intro u hu v hv
  have hh := hC.dist_le hv hu
  simpa only [Real.dist_eq,NNReal.dist_eq,NNReal.coe_div,NNReal.coe_one,
    NNReal.coe_ofNat,←Real.sqrt_eq_rpow] using hh

/-- Exclusion on every nontrivial interval, independently of its choice of
open or closed endpoints, and without needing that interval to be bounded. -/
theorem regbm_no_half_holder_any_interval {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0→Ω→ℝ)
    (hm : ∀t,Measurable (B t)) (hi : HasIndepIncrements B P)
    (hl : ∀s t : ℝ≥0,s≤t→HasLaw (fun ω=>B t ω-B s ω) (gaussianReal 0 (t-s)) P)
    (hc : ∀ᵐ ω ∂P,Continuous (fun t=>B t ω)) :
    ∀ᵐ ω ∂P,∀S:Set ℝ≥0,S.OrdConnected→
      (∃a∈S,∃b∈S,a<b)→∀C:ℝ≥0,
        ¬HolderOnWith C (1/2) (fun t=>B t ω) S := by
  filter_upwards [regbm_no_holderOnWith_half P B hm hi hl hc] with ω hω
  intro S hS ⟨a,ha,b,hb,hab⟩ C hC
  exact hω a b hab C (hC.mono (hS.out ha hb))

/-- The phrase “pas plus” also excludes every exponent above one half:
restrict to an interval of length at most one and decrease the exponent. -/
theorem regbm_no_holderOnWith_ge_half {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0→Ω→ℝ)
    (hm : ∀t,Measurable (B t)) (hi : HasIndepIncrements B P)
    (hl : ∀s t : ℝ≥0,s≤t→HasLaw (fun ω=>B t ω-B s ω) (gaussianReal 0 (t-s)) P)
    (hc : ∀ᵐ ω ∂P,Continuous (fun t=>B t ω)) :
    ∀ᵐ ω ∂P,∀a b:ℝ≥0,a<b→∀γ:ℝ≥0,1/2≤γ→∀C:ℝ≥0,
      ¬HolderOnWith C γ (fun t=>B t ω) (Icc a b) := by
  filter_upwards [regbm_no_half_holder_interval P B hm hi hl hc] with ω hω
  intro a b hab γ hγ C hC
  let b' := min b (a+1)
  have hab' : a<b' := lt_min hab (by simp)
  apply hω a b' hab'
  refine ⟨(C:ℝ),?_⟩
  intro u hu v hv
  have hub : u∈Icc a b := ⟨hu.1,hu.2.trans (min_le_left _ _)⟩
  have hvb : v∈Icc a b := ⟨hv.1,hv.2.trans (min_le_left _ _)⟩
  have hua : (a:ℝ)≤(u:ℝ) := hu.1
  have hva : (a:ℝ)≤(v:ℝ) := hv.1
  have hu1 : (u:ℝ)≤(a:ℝ)+1 := by exact_mod_cast hu.2.trans (min_le_right b (a+1))
  have hv1 : (v:ℝ)≤(a:ℝ)+1 := by exact_mod_cast hv.2.trans (min_le_right b (a+1))
  have hd : |(v:ℝ)-(u:ℝ)|≤1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hγR : (1:ℝ)/2≤(γ:ℝ) := by exact_mod_cast hγ
  have hp := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg ((v:ℝ)-(u:ℝ))) hd
    (by norm_num : (0:ℝ)≤1/2) hγR
  rw [←Real.sqrt_eq_rpow] at hp
  have hh := hC.dist_le hvb hub
  simp only [Real.dist_eq,NNReal.dist_eq] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hp C.property)

end ProSto.Brownian
