import ProSto.Gaussian.GvecSourceUniformMomentBounds
import ProSto.Martingales.LpBoundedSourceSubcriticalUI
import ProSto.Basics.CVduiSourceTheorem

/-! Source `gvec`: the derived Gaussian moment bounds give the power
Vallée–Poussin/UI certificate. Apply the source cvdui theorem to the real norm
of the errors and their convergence in probability, obtaining every finite
real Lp convergence. No joint Gaussian law of the errors is assumed. -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace ProSto.Gaussian
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- A derived finite norm bound controls the actual extended absolute moments. -/
theorem gvec_moment_sup_of_norm_bound (A : ℕ → Ω → ℝ) (hA : ∀ n,Measurable (A n))
    (q : ℝ) (hq : 0<q) (B : ℝ≥0∞) (hBt : B<⊤)
    (hB : ∀ n,eLpNorm (A n) (ENNReal.ofReal q) P≤B) :
    (⨆ n, ∫⁻ ω,ENNReal.ofReal (|A n ω|^q) ∂P)<⊤ := by
  have he (n : ℕ) : (∫⁻ ω,ENNReal.ofReal (|A n ω|^q) ∂P)=
      eLpNorm (A n) (ENNReal.ofReal q) P^q := by
    rw [← ProSto.Basics.real_moment_eq_LpNorm_rpow P (A n) (hA n) hq]
    apply lintegral_congr
    intro ω
    rw [← Real.norm_eq_abs,← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le,
      ofReal_norm,enorm_eq_nnnorm]
  apply lt_of_le_of_lt (iSup_le (fun n => ?_)) (ENNReal.rpow_lt_top_of_nonneg hq.le hBt.ne)
  rw [he]
  exact ENNReal.rpow_le_rpow (hB n) hq.le

/-- The printed power-UI step for the original Gaussian vectors. -/
theorem gvec_norm_powers_UI {d : ℕ}
    (F : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (f : Ω → EuclideanSpace ℝ (Fin d))
    (hF : ∀ n,Measurable (F n)) (hG : ∀ n,HasGaussianLaw (F n) P)
    (hf2 : MemLp f 2 P) (hconv : Tendsto (fun n => eLpNorm (F n-f) 2 P) atTop (𝓝 0))
    (p : ℝ) (hp : 1≤p) :
    ProSto.Basics.IsUniformlyIntegrable P (fun n ω => ‖F n ω‖₊^p) := by
  have hp0 : 0<p := zero_lt_one.trans_le hp
  obtain ⟨B,hBt,hB⟩ := gvec_uniform_Lp_bound F f hF hG hf2 hconv (ENNReal.ofReal (2*p))
    (by simpa using (ENNReal.ofReal_le_ofReal (by linarith : (1:ℝ)≤2*p))) ENNReal.ofReal_ne_top
  let A (n : ℕ) (ω : Ω) : ℝ := ‖F n ω‖
  have hA : ∀ n,Measurable (A n) := fun n => (hF n).norm
  have hb : ∀ n,eLpNorm (A n) (ENNReal.ofReal (2*p)) P≤B := by
    intro n
    simpa only [A,eLpNorm_norm _ (hF n).aestronglyMeasurable] using hB n
  have hm := gvec_moment_sup_of_norm_bound A hA (2*p) (by positivity) B hBt hb
  have hui := (ProSto.Martingales.lpSource_subcritical_power_UI A hA (2*p) p hp (by linarith) hm).2.2.2
  simpa only [A,nnnorm_norm] using hui

/-- The complete source Lp upgrade, for every finite real p≥1. -/
theorem gvec_Lp_convergence {d : ℕ}
    (F : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (f : Ω → EuclideanSpace ℝ (Fin d))
    (hF : ∀ n,Measurable (F n)) (hf : Measurable f) (hG : ∀ n,HasGaussianLaw (F n) P)
    (hf2 : MemLp f 2 P) (hconv : Tendsto (fun n => eLpNorm (F n-f) 2 P) atTop (𝓝 0))
    (p : ℝ) (hp : 1≤p) :
    MemLp f (ENNReal.ofReal p) P ∧
      Tendsto (fun n => eLpNorm (F n-f) (ENNReal.ofReal p) P) atTop (𝓝 0) := by
  have hp0 : 0<p := zero_lt_one.trans_le hp
  have hflaw := gvec_hasGaussianLaw_limit F f hF hf hG hf2 hconv
  have hfp := hflaw.memLp (p:=ENNReal.ofReal p) ENNReal.ofReal_ne_top
  have hfq := hflaw.memLp (p:=ENNReal.ofReal (2*p)) ENNReal.ofReal_ne_top
  obtain ⟨B,hBt,hB⟩ := gvec_uniform_Lp_bound F f hF hG hf2 hconv (ENNReal.ofReal (2*p))
    (by simpa using (ENNReal.ofReal_le_ofReal (by linarith : (1:ℝ)≤2*p))) ENNReal.ofReal_ne_top
  let D := B+eLpNorm f (ENNReal.ofReal (2*p)) P
  have hDt : D<⊤ := ENNReal.add_lt_top.mpr ⟨hBt,hfq.eLpNorm_lt_top⟩
  let A (n : ℕ) (ω : Ω) : ℝ := ‖F n ω-f ω‖
  have hA : ∀ n,Measurable (A n) := fun n => ((hF n).sub hf).norm
  have hb : ∀ n,eLpNorm (A n) (ENNReal.ofReal (2*p)) P≤D := by
    intro n
    rw [show A n=(fun ω => ‖(F n-f) ω‖) from rfl,eLpNorm_norm _ ((hF n).sub hf).aestronglyMeasurable]
    exact (eLpNorm_sub_le (by simpa using (ENNReal.ofReal_le_ofReal (by linarith : (1:ℝ)≤2*p)))).trans
      (add_le_add (hB n) le_rfl)
  have hm := gvec_moment_sup_of_norm_bound A hA (2*p) (by positivity) D hDt hb
  have hUI := (ProSto.Martingales.lpSource_subcritical_power_UI A hA (2*p) p hp (by linarith) hm).2.2.2
  have hPow (n : ℕ) : Measurable (fun ω => ‖A n ω‖₊^p) :=
    (NNReal.continuous_rpow_const hp0.le).measurable.comp (hA n).nnnorm
  have hUAC := (ProSto.Basics.uniformAbsoluteContinuity_iff_source_tails P _ hPow).mpr hUI
  have hprob := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2:ℝ≥0∞)≠0) hconv
  have hprobA : ∀ ε : ℝ,0<ε → Tendsto (fun n => P {ω | ε≤|A n ω-(0:ℝ)|}) atTop (𝓝 0) := by
    intro ε hε
    simpa only [A,sub_zero,abs_norm] using (tendstoInMeasure_iff_norm.mp hprob ε hε)
  have hAmem : ∀ n,MemLp (A n) (ENNReal.ofReal p) P :=
    fun n => ((hG n).memLp ENNReal.ofReal_ne_top |>.sub hfp).norm
  have hv := (ProSto.Basics.cvdui_source_Lp P A hA (fun _=>0) measurable_const p hp hAmem).mpr ⟨hprobA,hUAC⟩
  refine ⟨hfp,?_⟩
  apply hv.2.congr'
  filter_upwards with n
  change eLpNorm (A n-(0:Ω → ℝ)) (ENNReal.ofReal p) P=eLpNorm (F n-f) (ENNReal.ofReal p) P
  rw [sub_zero]
  exact eLpNorm_norm _ ((hF n).sub hf).aestronglyMeasurable

end ProSto.Gaussian
