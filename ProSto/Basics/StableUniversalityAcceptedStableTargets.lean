import ProSto.Basics.StableUniversalityStableDomainExclusion
import ProSto.Basics.StableLevyNonGaussianLaw

/-! Compatibility with ALL actual accepted non-Gaussian stable laws, including
alpha1 and asymmetric/one-sided balances. Their power modulus and atomlessness
are derived from the accepted genuine exponent/scaling construction. -/
open MeasureTheory ProbabilityTheory Real
open scoped Topology
noncomputable section
namespace ProSto.Basics

lemma stableUniversality_accepted_stable_modulus (α p : ℝ)
    (hα : 0<α) (hα2 : α<2) (hp0 : 0≤p) (hp1 : p≤1) (t : ℝ) :
    ‖charFun (stableLevyContinuousExponentLaw α p hα hα2 hp0 hp1 : Measure ℝ) t‖=
      Real.exp (-(-(stableLevyContinuousCharacteristicExponent α p 1).re)*|t|^α) := by
  have hpos (u : ℝ) (hu : 0<u) :
      ‖charFun (stableLevyContinuousExponentLaw α p hα hα2 hp0 hp1 : Measure ℝ) u‖=
        Real.exp (-(-(stableLevyContinuousCharacteristicExponent α p 1).re)*u^α) := by
    rw [stableLevyContinuousExponentLaw_characteristic,Complex.norm_exp]
    have hs := stableLevy_exponent_real_scaling α p u 1 hα hα2 hp0 hp1 hu
    rw [mul_one] at hs
    rw [hs]
    congr 1
    ring
  rcases lt_trichotomy t 0 with ht | ht | ht
  · have hh := hpos (-t) (neg_pos.mpr ht)
    rw [charFun_neg] at hh
    simp only [Complex.norm_conj] at hh
    simpa only [abs_of_neg ht] using hh
  · subst t
    simp [Real.zero_rpow hα.ne']
  · simpa only [abs_of_pos ht] using hpos t ht

lemma stableUniversality_accepted_stable_noAtoms (α p : ℝ)
    (hα : 0<α) (hα2 : α<2) (hp0 : 0≤p) (hp1 : p≤1) :
    NullSingletonClass (stableLevyContinuousExponentLaw α p hα hα2 hp0 hp1 : Measure ℝ) :=
  stableUniversality_power_modulus_noAtoms _ hα
    (neg_pos.mpr (stableLevyContinuousCharacteristicExponent_real_one_neg α p hα hα2 hp0 hp1))
    (stableUniversality_accepted_stable_modulus α p hα hα2 hp0 hp1)

lemma stableUniversality_affine_noAtoms (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (σ m : ℝ) (hσ : σ≠0) : NullSingletonClass (μ.map (fun x : ℝ => σ*x+m)) := by
  constructor
  intro y
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton y)]
  have hs : (fun x : ℝ => σ*x+m) ⁻¹' {y}={(y-m)/σ} := by
    ext x
    simp only [Set.mem_preimage,Set.mem_singleton_iff]
    constructor
    · intro h
      apply (eq_div_iff hσ).mpr
      linarith
    · intro h
      have hh := (eq_div_iff hσ).mp h
      linarith
  rw [hs,measure_singleton]

/-- Actual full location/scale/skewness family from the accepted stable
construction. No characteristic-law or stable-limit contract is a premise. -/
def stableUniversalityAffineStableTarget (α p : ℝ) (hα : 0<α) (hα2 : α<2)
    (hp0 : 0≤p) (hp1 : p≤1) (σ m : ℝ) : ProbabilityMeasure ℝ :=
  (stableLevyContinuousExponentLaw α p hα hα2 hp0 hp1).map (fun x : ℝ => σ*x+m)

lemma stableUniversality_no_accepted_affine_stable_limit
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hl : ∀ i, HasLaw (X i) stableUniversalityLacunaryLaw P)
    (a b : ℕ → ℝ) (ha : ∀ n, 0<a n)
    (α p : ℝ) (hα : 0<α) (hα2 : α<2) (hp0 : 0≤p) (hp1 : p≤1)
    (σ m : ℝ) (hσ : σ≠0) :
    ¬ TendstoInDistribution (stableUniversalityNormalizedSum X a b) Filter.atTop id (fun _ => P)
      (stableUniversalityAffineStableTarget α p hα hα2 hp0 hp1 σ m : Measure ℝ) := by
  letI : NullSingletonClass (stableLevyContinuousExponentLaw α p hα hα2 hp0 hp1 : Measure ℝ) :=
    stableUniversality_accepted_stable_noAtoms α p hα hα2 hp0 hp1
  letI : NullSingletonClass (stableUniversalityAffineStableTarget α p hα hα2 hp0 hp1 σ m : Measure ℝ) :=
    stableUniversality_affine_noAtoms _ σ m hσ
  exact stableUniversality_no_atomless_full_sequence_limit P X hm hi hl a b ha _

end ProSto.Basics
