import ProSto.Brownian.ItoSourceLocalRealScaling
import ProSto.Brownian.ItoSourceValueTruncation

/-! A measurable countable compact-path envelope for actual càdlàg
inputs. It is finite AE without moments and controls EVERY time on the
horizon, including0 and the terminal time. No raw uncountable supremum
measurability or completeness hypothesis is assumed. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
open ProSto.Poisson
noncomputable section

def sourceItoCompactSampleTime (T : ℝ≥0) (n i : ℕ) : ℝ≥0 :=
  min (((i+1 : ℕ) : ℝ≥0)/(2 : ℝ≥0)^n) T

def sourceItoCompactEnvelope {Ω : Type*} (H : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal |H T ω| ⊔ ⨆ n : ℕ, ⨆ i : ℕ, ENNReal.ofReal |H (sourceItoCompactSampleTime T n i) ω|

lemma sourceItoCompactEnvelope_measurable {Ω : Type*} [MeasurableSpace Ω]
    (H : ℝ≥0 → Ω → ℝ) (hH : ∀ t, Measurable (H t)) (T : ℝ≥0) :
    Measurable (sourceItoCompactEnvelope H T) :=
  ((hH T).abs.ennreal_ofReal).sup
    (Measurable.iSup (fun n : ℕ => Measurable.iSup (fun i : ℕ =>
      (hH (sourceItoCompactSampleTime T n i)).abs.ennreal_ofReal)))

lemma sourceItoCompactEnvelope_finite {Ω : Type*} (H : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (ω : Ω) (hc : IsCadlag (fun t => H t ω)) : sourceItoCompactEnvelope H T ω < ∞ := by
  obtain ⟨C,hC,hbound⟩ := (isBounded_image_of_isCadlag_of_isCompact hc
    (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T))).exists_pos_norm_le
  have hb (t : ℝ≥0) (ht : t ≤ T) : |H t ω| ≤ C :=
    hbound _ ⟨t,⟨bot_le,ht⟩,rfl⟩
  apply lt_of_le_of_lt (b := ENNReal.ofReal C) _ ENNReal.ofReal_lt_top
  apply sup_le
  · exact ENNReal.ofReal_le_ofReal (hb T le_rfl)
  · apply iSup_le
    intro n
    apply iSup_le
    intro i
    exact ENNReal.ofReal_le_ofReal (hb _ (min_le_right _ _))

lemma sourceItoCompactEnvelope_controls_path {Ω : Type*} (H : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (ω : Ω) (hc : IsCadlag (fun t => H t ω)) {C : ℝ} (hC : 0 ≤ C)
    (hE : sourceItoCompactEnvelope H T ω ≤ ENNReal.ofReal C) :
    ∀ t : ℝ≥0, t ≤ T → |H t ω| ≤ C := by
  have hlast : |H T ω| ≤ C := (ENNReal.ofReal_le_ofReal_iff hC).mp ((le_sup_left :
    ENNReal.ofReal |H T ω| ≤ sourceItoCompactEnvelope H T ω).trans hE)
  have hsample (n i : ℕ) : |H (sourceItoCompactSampleTime T n i) ω| ≤ C := by
    apply (ENNReal.ofReal_le_ofReal_iff hC).mp
    have hle : ENNReal.ofReal |H (sourceItoCompactSampleTime T n i) ω| ≤
        ⨆ n : ℕ, ⨆ i : ℕ, ENNReal.ofReal |H (sourceItoCompactSampleTime T n i) ω| :=
      le_iSup_of_le n (le_iSup_of_le i le_rfl)
    exact (hle.trans le_sup_right).trans hE
  intro t ht
  rcases ht.eq_or_lt with he | hlt
  · subst t
    exact hlast
  · let u (n : ℕ) := min (poissonDyadicUpper n t) T
    have hu : Tendsto u atTop (𝓝 t) := by
      have hh := (poissonDyadicUpper_tendsto t).min (tendsto_const_nhds (x := T))
      simpa only [min_eq_left hlt.le] using hh
    have hright : Tendsto u atTop (𝓝[Ioi t] t) :=
      tendsto_nhdsWithin_iff.mpr ⟨hu,Eventually.of_forall (fun n => lt_min (poissonDyadicUpper_gt n t) hlt)⟩
    have hval := Filter.Tendsto.comp (hc.isRightContinuous t) hright
    apply le_of_tendsto' hval.abs
    intro n
    exact hsample n (Nat.floor (t*(2 : ℝ≥0)^n))

lemma sourceItoCompactEnvelope_tail_tendsto_zero
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (H : ℝ≥0 → Ω → ℝ) (hH : ∀ t, Measurable (H t))
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) (T : ℝ≥0) :
    Tendsto (fun n : ℕ => P {ω | ((n+1 : ℕ) : ℝ≥0∞) ≤ sourceItoCompactEnvelope H T ω}) atTop (𝓝 0) :=
  itoSource_finite_ennreal_tail_tendsto_zero P _ (sourceItoCompactEnvelope_measurable H hH T)
    (hc.mono (fun ω hω => sourceItoCompactEnvelope_finite H T ω hω))

end
end ProSto.Brownian
