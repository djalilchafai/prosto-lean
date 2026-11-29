import ProSto.Brownian.HittingLawRemarksChiSquare
import ProSto.Brownian.HittingLawRemarksDensityTail
import ProSto.Brownian.HittingLawRemarksMedianModeBoundary
import ProSto.Brownian.HittingLawRemarksInfiniteMean
import ProSto.Brownian.HittingLawRemarksPathScaling

/-! Mathematical hitting-law remarks, French728–795 / English712–779.
The actual inverse-chi-square law, unimodality/mode, correctly distinguished
density and survival tails, infinite nonzero-level mean, and square-level
law/median/mode scaling are derived on the original space. Zero-level
extensions and the commented a=3/a=5 plot-label mismatch have explicit
boundaries. This does not certify image pixels, historical naming, the
philosophical/discrete-physics prose, or entire source/translation groups. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
set_option autoImplicit false
namespace ProSto.Brownian

theorem hittingLawRemarks_actual_survival_tail {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (hc : BrownianCompleteFiltration P F)
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (a : ℝ) (ha : a≠0) :
    Tendsto (fun t : ℝ => P.real {ω | t < brownianLevelHittingReal B a ω}*Real.sqrt t)
      atTop (𝓝 (2 * |a| * gaussianPDFReal 0 1 0)) := by
  let : P.IsComplete := hc.ambient_isComplete
  have ht := brownian_level_hit_real_measurable P B hm hB.cont a
  have he (t : ℝ) : P.real {ω | t < brownianLevelHittingReal B a ω}=hittingLawSurvival a t := by
    unfold hittingLawSurvival
    rw [← brownian_actual_hitting_inverse_chi_square P F hc B hB hm a,
      map_measureReal_apply ht measurableSet_Ioi]
    rfl
  simpa only [he] using hittingLawSurvival_tail a ha

/-- The same tail for the literal extended first-hit time, not merely its
finite real representative. Finiteness is derived from the Brownian inputs. -/
theorem hittingLawRemarks_actual_raw_survival_tail {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (hc : BrownianCompleteFiltration P F)
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (a : ℝ) (ha : a≠0) :
    Tendsto (fun t : ℝ => P.real {ω | ENNReal.ofReal t < brownianLevelHittingTime B a ω}*Real.sqrt t)
      atTop (𝓝 (2 * |a| * gaussianPDFReal 0 1 0)) := by
  apply Filter.Tendsto.congr' (f₁ := fun t : ℝ =>
    P.real {ω | t < brownianLevelHittingReal B a ω}*Real.sqrt t) _
    (hittingLawRemarks_actual_survival_tail P F hc B hB hm a ha)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  congr 1
  apply measureReal_congr
  filter_upwards [brownianLevelHittingTime_finite_ae hB hm] with ω hω
  apply propext
  have hn : brownianLevelHittingTime B a ω≠∞ := (hω a).1.ne
  have he : ENNReal.ofReal t < brownianLevelHittingTime B a ω ↔
      t < brownianLevelHittingReal B a ω := by
    exact ENNReal.ofReal_lt_iff_lt_toReal ht.le hn
  exact he.symm

theorem hittingLawRemarks_actual_nonintegrable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (hc : BrownianCompleteFiltration P F)
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (a : ℝ) (ha : a≠0) : ¬Integrable (brownianLevelHittingReal B a) P := by
  intro hi
  have hn : 0 ≤ᵐ[P] brownianLevelHittingReal B a := ae_of_all _ fun ω => NNReal.coe_nonneg _
  have hh := (hasFiniteIntegral_iff_ofReal hn).mp hi.hasFiniteIntegral
  rw [brownian_actual_hitting_mean_top P F hc B hB hm a ha] at hh
  exact lt_irrefl _ hh

theorem hittingLawRemarks_actual_median_scaling {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (hc : BrownianCompleteFiltration P F)
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t)) :
    ∃ m₁ : ℝ, (1/3:ℝ) < m₁ ∧ ∀ a : ℝ, a≠0 → ∀ m : ℝ,
      hittingLawIsMedian (P.map (brownianLevelHittingReal B a)) m ↔ m=a^2*m₁ := by
  obtain ⟨m₁,hpos,hall⟩ := levyGaussianInverseLaw_median_square_scaling
  have hm₁ : hittingLawIsMedian (levyGaussianInverseLaw 1) m₁ :=
    (hall 1 (by norm_num) m₁).mpr (by simp)
  refine ⟨m₁,levyGaussianInverseLaw_one_median_gt_mode m₁ hm₁,?_⟩
  intro a ha m
  rw [brownian_actual_hitting_inverse_chi_square P F hc B hB hm a]
  exact hall a ha m

theorem hittingLawRemarks_brownian_standard_deviation {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (t : ℝ≥0) :
    Real.sqrt (Var[B t;P])=Real.sqrt (t:ℝ) := by
  rw [(hB.toIsPreBrownianReal.hasLaw_eval t).variance_eq,variance_id_gaussianReal]

/-- The PGF plotting formula is the positive-level density formula. -/
theorem hittingLawRemarks_plotting_formula (a t : ℝ) (ha : 0 < a) (ht : 0 < t) :
    brownianLevyDensityReal a t=a/Real.sqrt (2*Real.pi*t^3)*Real.exp (-(a^2)/(2*t)) := by
  simp only [brownianLevyDensityReal,ite_eq_left ht,abs_of_pos ha]

/-- The source's nonzero-level assertions with all primitive inputs explicit.
Density exponent minus one-half is deliberately not asserted: its false
reading is refuted by `brownianLevyDensityReal_not_survival_exponent`. -/
theorem hittingLawRemarks_full_source {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (hc : BrownianCompleteFiltration P F)
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t)) :
    (∀ a : ℝ, P.map (brownianLevelHittingReal B a)=
      (ProSto.Gaussian.chiSquareLaw 1).map (fun x => a^2/x)) ∧
    (∀ a : ℝ, P.map (brownianLevelHittingReal B a)=
      P.map (fun ω => a^2*brownianLevelHittingReal B 1 ω)) ∧
    (∀ a : ℝ, a≠0 →
      P.map (brownianLevelHittingReal B a)=volume.withDensity (brownianLevyDensity a) ∧
      (∀ t : ℝ, t≠a^2/3 → brownianLevyDensityReal a t < brownianLevyDensityReal a (a^2/3)) ∧
      (∫⁻ ω, ENNReal.ofReal (brownianLevelHittingReal B a ω) ∂P)=∞ ∧
      ¬Integrable (brownianLevelHittingReal B a) P) ∧
    (P.map (brownianLevelHittingReal B 0)=Measure.dirac (0:ℝ)) := by
  refine ⟨?_,brownian_actual_hitting_scaling P F hc B hB hm,?_,brownian_actual_hitting_zero_law P B hB⟩
  · intro a
    rw [brownian_actual_hitting_inverse_chi_square P F hc B hB hm a,
      levyGaussianInverseLaw_inverse_chi_square,hittingChiSquareOneLaw_eq_source_chiSquare]
  · intro a ha
    exact ⟨bmdens_actual_hitting_density P F hc B hB hm a ha,
      brownianLevyDensityReal_unique_mode a ha,brownian_actual_hitting_mean_top P F hc B hB hm a ha,
      hittingLawRemarks_actual_nonintegrable P F hc B hB hm a ha⟩

end ProSto.Brownian
