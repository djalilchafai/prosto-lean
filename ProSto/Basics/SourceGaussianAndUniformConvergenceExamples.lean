import ProSto.Basics.ConvergenceRelationsFull
import Mathlib.Probability.Distributions.Gaussian.Real

/-! The sign-reversed Gaussian and shrinking uniform spike in `ch-rappels.tex`
lines 378–390, including the exact finite-index threshold dependence. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace ProSto.Basics

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

/-- The original standard Gaussian and its negative have equal laws but their
distance has a strictly positive tail at every finite positive threshold. -/
theorem source_standard_gaussian_sign_reversal (G : Ω → ℝ) (hg : HasLaw G (gaussianReal 0 1) P) :
    TendstoInDistribution (fun _ : ℕ => G) atTop (-G) (fun _ => P) P ∧
      (∀ ε : ℝ, 0 < ε →
        P.real {ω | ε ≤ |G ω - (-G) ω|} = P.real {ω | ε ≤ 2*|G ω|} ∧
        0 < P.real {ω | ε ≤ 2*|G ω|} ∧
        ¬ Tendsto (fun _ : ℕ => P.real {ω | ε ≤ |G ω - (-G) ω|}) atTop (𝓝 0)) ∧
      ¬ SourceProbabilityConverges P (fun _ => G) (-G) := by
  have hneg : HasLaw (-G) (gaussianReal 0 1) P := by simpa using gaussianReal_neg hg
  have hw : TendstoInDistribution (fun _ : ℕ => G) atTop (-G) (fun _ => P) P :=
    tendstoInDistribution_of_identDistrib 0 (fun _ => hg.identDistrib hg) (hg.identDistrib hneg)
  have heq (ε : ℝ) : {ω | ε ≤ |G ω - (-G) ω|} = {ω | ε ≤ 2*|G ω|} := by
    ext ω
    simp only [mem_ofPred_eq,Pi.neg_apply,sub_neg_eq_add,← two_mul,abs_mul,abs_of_pos (by norm_num : 0 < (2:ℝ))]
  have hpos (ε : ℝ) (hε : 0 < ε) : 0 < P.real {ω | ε ≤ 2*|G ω|} := by
    have hopen : gaussianReal 0 1 (Ioi ε) ≠ 0 := by
      intro h
      exact (isOpen_Ioi.measure_pos (volume : Measure ℝ) nonempty_Ioi).ne'
        (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1:ℝ≥0) ≠ 0) h)
    have hsub : G ⁻¹' Ioi ε ⊆ {ω | ε ≤ 2*|G ω|} := by
      intro ω hw
      have hh : ε < G ω := hw
      change ε ≤ 2*|G ω|
      linarith [le_abs_self (G ω)]
    apply ENNReal.toReal_pos _ (measure_ne_top P _)
    have hmass : P (G ⁻¹' Ioi ε) = gaussianReal 0 1 (Ioi ε) := hg.measure_eq measurableSet_Ioi
    exact (((hmass.symm ▸ hopen.bot_lt) : 0 < P (G ⁻¹' Ioi ε)).trans_le (measure_mono hsub)).ne'
  have hfail (ε : ℝ) (hε : 0 < ε) : ¬ Tendsto (fun _ : ℕ => P.real {ω | ε ≤ |G ω - (-G) ω|}) atTop (𝓝 0) := by
    rw [heq]
    intro h
    exact (hpos ε hε).ne' (tendsto_nhds_unique tendsto_const_nhds h)
  exact ⟨hw,fun ε hε => ⟨congrArg (Measure.real P) (heq ε), hpos ε hε,hfail ε hε⟩,
    fun h => hfail 1 zero_lt_one (h 1 zero_lt_one)⟩

/-- The n-th spike of the source, indexed by n+1 so that the denominator is positive. -/
noncomputable def sourceUniformShrinkingSpike (U : Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  (U ⁻¹' Icc 0 (1/((n:ℝ)+1))).indicator (fun _ => (n:ℝ)+1)

omit [IsProbabilityMeasure P] in
/-- The middle probability in the printed display uses the half-line U≤1/n. -/
theorem source_uniform_spike_lower_tail (U : Ω → ℝ) (hU : HasLaw U (volume.restrict (Icc 0 1)) P)
    (n : ℕ) : P.real {ω | U ω ≤ 1/((n:ℝ)+1)} = 1/((n:ℝ)+1) := by
  let a := (n:ℝ)+1
  have ha : 1 ≤ a := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hp : 0 < a := zero_lt_one.trans_le ha
  have hcap : Iic (1/a) ∩ Icc (0:ℝ) 1 = Icc 0 (1/a) := by
    ext x
    change (x ≤ 1/a ∧ 0 ≤ x ∧ x ≤ 1) ↔ 0 ≤ x ∧ x ≤ 1/a
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans ((div_le_one hp).mpr ha)⟩⟩
  have hmass : P {ω | U ω ≤ 1/a} = (volume.restrict (Icc 0 1)) (Iic (1/a)) :=
    hU.measure_eq measurableSet_Iic
  change (P {ω | U ω ≤ 1/a}).toReal = 1/a
  rw [hmass,Measure.restrict_apply measurableSet_Iic,hcap,Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal (by positivity)]

omit [IsProbabilityMeasure P] in
/-- At finite n the displayed 1/n probability is attained exactly in the
threshold branch ε≤n; for larger ε the event is empty. The original uniform
observation can live on an arbitrary probability space. -/
theorem source_uniform_spike_probability (U : Ω → ℝ) (hU : HasLaw U (volume.restrict (Icc 0 1)) P)
    (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    P.real {ω | ε ≤ |sourceUniformShrinkingSpike U n ω|} =
      if ε ≤ (n:ℝ)+1 then 1/((n:ℝ)+1) else 0 := by
  let a : ℝ := (n:ℝ)+1
  let s := Icc 0 (1/a)
  have ha : 1 ≤ a := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpos : 0 < a := zero_lt_one.trans_le ha
  have hsub : s ⊆ Icc 0 1 := fun _ h => ⟨h.1,h.2.trans ((div_le_one hpos).mpr ha)⟩
  have hm : P.real (U ⁻¹' s) = 1/a := by
    have hp : P (U ⁻¹' s) = (volume.restrict (Icc 0 1)) s := hU.measure_eq measurableSet_Icc
    rw [measureReal_def,hp,Measure.restrict_apply measurableSet_Icc,
      inter_eq_left.mpr hsub,Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal (by positivity)]
  change P.real {ω | ε ≤ |(U ⁻¹' s).indicator (fun _ => a) ω|} = if ε ≤ a then 1/a else 0
  split_ifs with haε
  · rw [← hm]
    congr 1
    ext ω
    by_cases hw : ω ∈ U ⁻¹' s
    · simp [hw,abs_of_pos hpos,haε]
    · simp [hw,hε.not_ge]
  · have hemp : {ω | ε ≤ |(U ⁻¹' s).indicator (fun _ => a) ω|} = ∅ := by
      ext ω
      by_cases hw : ω ∈ U ⁻¹' s <;> simp [hw,abs_of_pos hpos,haε,hε.not_ge]
    simp [hemp]

/-- The shrinking spikes converge in probability. Their first moments stay
equal to one, hence they fail to converge to zero in first mean. -/
theorem source_uniform_spike_convergence (U : Ω → ℝ) (hm : Measurable U)
    (hU : HasLaw U (volume.restrict (Icc 0 1)) P) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      P.real {ω | ε ≤ |sourceUniformShrinkingSpike U n ω|} = 1/((n:ℝ)+1)) ∧
    SourceProbabilityConverges P (sourceUniformShrinkingSpike U) 0 ∧
    (∀ n, (∫ ω, |sourceUniformShrinkingSpike U n ω| ∂P) = 1) ∧
    ¬ SourceMeanOrderConverges P (sourceUniformShrinkingSpike U) 0 1 := by
  have hev (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
      P.real {ω | ε ≤ |sourceUniformShrinkingSpike U n ω|} = 1/((n:ℝ)+1) := by
    obtain ⟨N,hN⟩ := exists_nat_ge ε
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [source_uniform_spike_probability P U hU n ε hε,ite_eq_left (by
      have : (N:ℝ) ≤ n := by exact_mod_cast hn
      linarith)]
  have hI n : (∫ ω, |sourceUniformShrinkingSpike U n ω| ∂P) = 1 := by
    let a := (n:ℝ)+1
    let S := U ⁻¹' Icc 0 (1/a)
    have ha : 0 < a := by dsimp [a]; positivity
    have hfn : (fun ω => |sourceUniformShrinkingSpike U n ω|) = S.indicator (fun _ => a) := by
      funext ω
      change |S.indicator (fun _ => a) ω| = S.indicator (fun _ => a) ω
      apply abs_of_nonneg
      exact indicator_nonneg (fun _ _ => ha.le) ω
    have hmass : P.real S = 1/a := by
      have hsub : Icc 0 (1/a) ⊆ Icc (0:ℝ) 1 := fun _ h =>
        ⟨h.1,h.2.trans ((div_le_one ha).mpr (by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) n]))⟩
      have hp : P S = (volume.restrict (Icc 0 1)) (Icc 0 (1/a)) := hU.measure_eq measurableSet_Icc
      rw [measureReal_def,hp,Measure.restrict_apply measurableSet_Icc,
        inter_eq_left.mpr hsub,Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal (by positivity)]
    rw [hfn,integral_indicator_const _ (measurableSet_Icc.preimage hm),hmass]
    change 1/a*a=1
    field_simp
  refine ⟨hev,?_,hI,?_⟩
  · intro ε he
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr' ((hev ε he).mono fun _ h => h.symm)
  · intro h
    have hi (n : ℕ) : Integrable (sourceUniformShrinkingSpike U n) P :=
      (integrable_const _).indicator (measurableSet_Icc.preimage hm)
    have hval (n : ℕ) : ∫⁻ ω, (‖sourceUniformShrinkingSpike U n ω‖₊ : ℝ≥0∞) ∂P = 1 := by
      have hd := ofReal_integral_eq_lintegral_ofReal (hi n).abs (ae_of_all P fun ω => abs_nonneg _)
      rw [hI n,ENNReal.ofReal_one] at hd
      change (∫⁻ ω, ‖sourceUniformShrinkingSpike U n ω‖ₑ ∂P) = 1
      simpa only [← Real.norm_eq_abs,ofReal_norm] using hd.symm
    simp [SourceMeanOrderConverges,hval] at h

/-- A concrete finite-index counterexample to reading the printed equality
without the eventual qualification. -/
theorem source_uniform_spike_first_threshold_counterexample :
    let P : Measure ℝ := volume.restrict (Icc 0 1)
    P.real {ω | (2:ℝ) ≤ |sourceUniformShrinkingSpike id 0 ω|} = 0 ∧
      P.real (Iic (1:ℝ)) = 1 := by
  intro P
  let : IsProbabilityMeasure P := ⟨by simp [P,Real.volume_Icc]⟩
  have h := source_uniform_spike_probability P id (HasLaw.id (μ := P)) 0 2 (by norm_num)
  constructor
  · simpa using h
  · simpa [Iic] using source_uniform_spike_lower_tail P id (HasLaw.id (μ := P)) 0

end ProSto.Basics
