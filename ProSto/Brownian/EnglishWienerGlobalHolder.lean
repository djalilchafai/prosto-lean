import ProSto.Brownian.SourceVectorWienerSharpHolder
import Mathlib.Probability.BorelCantelli

/-! English D31. The omission of locality changes the Hölder claim even
for typical trajectories of the canonical Wiener measure. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

/-- In every positive dimension the unit-time increments are almost surely
unbounded in one coordinate. This rules out *every* uniform Hölder exponent
on the half-line on the same event, irrespective of the random constant. -/
theorem english_wiener_no_global_holder {d : ℕ} (hd : 0 < d) :
    let i : Fin d := ⟨0,hd⟩
    ∀ᵐ w ∂sourceWienerMeasure d,
      (∀ k : ℕ, ∃ᶠ n : ℕ in atTop, (k:ℝ) < w ((n+1 : ℕ) : ℝ≥0) i - w n i) ∧
      (∀ r C : ℝ≥0, ¬ HolderWith C r (fun t => WithLp.toLp 2 (w t))) := by
  let P := sourceWienerMeasure d
  let i : Fin d := ⟨0,hd⟩
  let X := fun (t : ℝ≥0) (w : SourceWienerPath d) => w t i
  let D := fun (n : ℕ) w => X ((n+1 : ℕ) : ℝ≥0) w - X n w
  have hX := (sourceWiener_canonical_Brownian d).isEnglishSourceBrownian.zeroStart_coordinate_isBrownianReal
    (sourceWienerEvaluation_zero_ae d) i
  have hN (n : ℕ) : HasLaw (D n) (gaussianReal 0 1) P := by
    simpa [D,X,sourceWienerEvaluation,nndist_eq_nnnorm,Real.nnnorm_of_nonneg,Pi.sub_def] using
      hX.toIsPreBrownianReal.hasLaw_sub ((n : ℝ≥0)+1) n
  have hI : iIndepFun D P := hX.hasIndepIncrements.nat (t := fun n : ℕ => (n : ℝ≥0))
    fun _ _ hn => Nat.cast_le.mpr hn
  have hD (n : ℕ) : Measurable (D n) := ((measurable_pi_apply i).comp
    (sourceWienerEvaluation_measurable d _)).sub ((measurable_pi_apply i).comp (sourceWienerEvaluation_measurable d _))
  have many (k : ℕ) : ∀ᵐ w ∂P, ∃ᶠ n : ℕ in atTop, (k:ℝ) < D n w := by
    let A := fun n => D n ⁻¹' Ioi (k:ℝ)
    have hm (n : ℕ) : MeasurableSet (A n) := measurableSet_Ioi.preimage (hD n)
    have hi : iIndepSet A P := by
      apply (iIndepSet_iff_meas_biInter hm).mpr
      intro s
      exact hI.meas_biInter (fun j _ => MeasurableSpace.measurableSet_comap.mpr ⟨Ioi (k:ℝ),measurableSet_Ioi,rfl⟩)
    have hp : gaussianReal 0 1 (Ioi (k:ℝ)) ≠ 0 := by
      intro h
      exact (isOpen_Ioi.measure_pos (volume : Measure ℝ) (nonempty_Ioi)).ne'
        (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 : ℝ≥0) ≠ 0) h)
    have hsum : (∑' n, P (A n)) = ∞ := by
      calc
        _ = ∑' _ : ℕ, gaussianReal 0 1 (Ioi (k:ℝ)) := tsum_congr fun n => (hN n).measure_eq measurableSet_Ioi
        _ = ∞ := ENNReal.tsum_const_eq_top_of_ne_zero hp
    have hprob := measure_limsup_eq_one hm hi hsum
    have hae : ∀ᵐ w ∂P, w ∈ limsup A atTop := (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup hm)).mpr hprob
    exact hae.mono fun _ hw => mem_limsup_iff_frequently_mem.mp hw
  filter_upwards [ae_all_iff.mpr many] with w hw
  refine ⟨hw,?_⟩
  intro r C hC
  obtain ⟨k,hk⟩ := exists_nat_gt (C : ℝ)
  obtain ⟨n,hn⟩ := (hw k).exists
  have hbound := hC.dist_le ((n+1:ℕ):ℝ≥0) (n:ℝ≥0)
  have hcoord := PiLp.dist_apply_le (WithLp.toLp 2 (w ((n+1:ℕ):ℝ≥0)))
    (WithLp.toLp 2 (w (n:ℝ≥0))) i
  have hdist : dist ((n+1:ℕ):ℝ≥0) (n:ℝ≥0) = 1 := by simp [NNReal.dist_eq]
  rw [hdist,Real.one_rpow,mul_one] at hbound
  change (k:ℝ) < w ((n+1:ℕ):ℝ≥0) i - w (n:ℝ≥0) i at hn
  exact (hk.trans hn).not_ge ((le_abs_self _).trans (by simpa [Real.dist_eq] using hcoord.trans hbound))

end ProSto.Brownian
