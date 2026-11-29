import ProSto.Basics.StableLevyOriginalStepFiniteHorizonLimit

/-! The actual step-walk J1 limit on every finite horizon, including
horizon zero. The canonical process starts at zero AE, which suffices
for its horizon-zero trajectory law; no everywhere-zero version is
silently assumed. Full half-line topology and polygonal M1 remain open. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

def stableLevyJ1ZeroPath : StableLevyJ1Path := ⟨fun _ => 0,IsCadlag.const⟩

theorem stableLevyJ1ScaledTime_zero_horizon (t : StableLevyJ1Time) : stableLevyJ1ScaledTime 0 t = 0 := by
  apply NNReal.eq
  change (0 : ℝ)*(t : ℝ) = 0
  ring

theorem stableLevyOriginalJ1Trajectory_zero_horizon {Ω : Type*}
    (X : ℕ → Ω → ℝ) (μ : Measure ℝ) (a : ℕ → ℝ) (n : ℕ) (ω : Ω) :
    stableLevyOriginalJ1Trajectory X μ a n 0 ω = stableLevyJ1ZeroPath := by
  apply StableLevyJ1Path.ext
  funext t
  change stableLevyOriginalWalk X μ a n (stableLevyJ1ScaledTime 0 t) ω = 0
  rw [stableLevyJ1ScaledTime_zero_horizon,stableLevyOriginalWalk_zero_time]

theorem stableLevyCanonicalJ1Trajectory_zero_horizon_ae (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    stableLevyCanonicalJ1Trajectory α p hα hα2 hp0 hp1 0 =ᵐ[stableLevyCanonicalLaw α p hα hα2 hp0 hp1]
      (fun _ => stableLevyJ1ZeroPath) := by
  filter_upwards [stableLevyCanonicalProcess_zero_ae α p hα hα2 hp0 hp1] with ω hω
  apply StableLevyJ1Path.ext
  funext t
  change stableLevyCanonicalProcess α p hα hα2 hp0 hp1 (stableLevyJ1ScaledTime 0 t) ω = 0
  rw [stableLevyJ1ScaledTime_zero_horizon]
  exact hω

theorem stableDomain_original_step_all_finite_horizons_J1 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hm : ∀ k,Measurable (X k))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hi : iIndepFun X P) (hl : ∀ k,HasLaw (X k) μ P)
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) (a : ℕ → ℝ)
    (ha : StableDomainOfAttractionNormalization μ a) (T : ℝ≥0) :
    TendstoInDistribution (fun n => stableLevyOriginalJ1Trajectory X μ a n T) atTop
      (stableLevyCanonicalJ1Trajectory α p h.alpha_pos h.alpha_lt_two h.balance_nonneg h.balance_le_one T)
      (fun _ => P) (stableLevyCanonicalLaw α p h.alpha_pos h.alpha_lt_two h.balance_nonneg h.balance_le_one) := by
  by_cases hT : T = 0
  · subst T
    have hX (n : ℕ) : P.map (stableLevyOriginalJ1Trajectory X μ a n 0) = Measure.dirac stableLevyJ1ZeroPath :=
      (hasLaw_dirac_of_ae_eq (Eventually.of_forall (stableLevyOriginalJ1Trajectory_zero_horizon X μ a n))).map_eq
    have hZ : (stableLevyCanonicalLaw α p h.alpha_pos h.alpha_lt_two h.balance_nonneg h.balance_le_one).map
        (stableLevyCanonicalJ1Trajectory α p h.alpha_pos h.alpha_lt_two h.balance_nonneg h.balance_le_one 0) =
          Measure.dirac stableLevyJ1ZeroPath :=
      (hasLaw_dirac_of_ae_eq (stableLevyCanonicalJ1Trajectory_zero_horizon_ae α p h.alpha_pos h.alpha_lt_two h.balance_nonneg h.balance_le_one)).map_eq
    constructor
    · intro n
      exact (stableLevyOriginalJ1Trajectory_measurable X hm μ a n 0).aemeasurable
    · exact (stableLevyCanonicalJ1Trajectory_measurable α p h.alpha_pos h.alpha_lt_two h.balance_nonneg h.balance_le_one 0).aemeasurable
    · let qs : ℕ → ProbabilityMeasure StableLevyJ1Path :=
        fun n => ⟨P.map (stableLevyOriginalJ1Trajectory X μ a n 0),inferInstance⟩
      let q : ProbabilityMeasure StableLevyJ1Path :=
        ⟨(stableLevyCanonicalLaw α p h.alpha_pos h.alpha_lt_two h.balance_nonneg h.balance_le_one).map
          (stableLevyCanonicalJ1Trajectory α p h.alpha_pos h.alpha_lt_two h.balance_nonneg h.balance_le_one 0),inferInstance⟩
      let q0 : ProbabilityMeasure StableLevyJ1Path := ⟨Measure.dirac stableLevyJ1ZeroPath,inferInstance⟩
      change Tendsto qs atTop (𝓝 q)
      have hqs : qs = fun _ => q0 := funext (fun n => Subtype.ext (hX n))
      have hq : q = q0 := Subtype.ext hZ
      rw [hqs,hq]
      exact tendsto_const_nhds
  · exact stableDomain_original_step_finite_horizon_J1 P X hm μ hi hl h a ha T (pos_iff_ne_zero.mpr hT)

end ProSto.Basics
