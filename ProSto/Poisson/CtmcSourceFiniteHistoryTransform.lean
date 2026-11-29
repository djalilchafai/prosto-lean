import ProSto.Poisson.CtmcSourceHistoryWaitLaw
import ProSto.Poisson.CtmcSourceFiniteLaplace

/-! The original finite-history Laplace calculation for the actual global
step-indexed clock array. Null histories remain raw restrictions. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson
variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  [Countable S] [MeasurableSingletonClass S]

@[fun_prop] theorem sourceCtmc_laplaceWeight_measurable (θ : ℝ) :
    Measurable (nonExplosionLaplaceWeight θ) := by
  unfold nonExplosionLaplaceWeight
  exact Measurable.ite (measurableSet_singleton ∞) measurable_const
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul ENNReal.measurable_toReal)))

def sourceCtmcFiniteWeight {m : ℕ} (θ : ℝ) (v : Fin m → ℝ) : ℝ≥0∞ :=
  nonExplosionLaplaceWeight θ (∑ i, ENNReal.ofReal (v i))

def sourceCtmcFiniteRateProduct {m : ℕ} (θ : ℝ) (rate : S → ℝ) (z : Fin m → S) : ℝ≥0∞ :=
  ∏ i, ENNReal.ofReal ((1+θ/rate (z i))⁻¹)

@[fun_prop] theorem sourceCtmcFiniteWeight_measurable {m : ℕ} (θ : ℝ) :
    Measurable (sourceCtmcFiniteWeight (m := m) θ) := by
  unfold sourceCtmcFiniteWeight
  fun_prop

theorem sourceCtmc_history_laplace_transform (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → S) (hZ : ∀ k, Measurable (Z k))
    (A : S × ℕ → Ω → ℝ) (hA : ∀ q, Measurable (A q)) (rate : S → ℝ) (hr : ∀ s, 0 < rate s)
    (hlaw : ∀ q, HasLaw (A q) (expMeasure (rate q.1)) P) (hiA : iIndepFun A P)
    (hZA : IndepFun (fun ω k => Z k ω) (fun ω q => A q ω) P)
    (θ : ℝ) (hθ : 0 < θ) {m : ℕ} (z : Fin m → S) :
    (∫⁻ ω in {ω | sourceCtmcHistory Z ω=z}, sourceCtmcFiniteWeight θ (sourceCtmcWaitVector (m := m) Z A ω) ∂P) =
      P {ω | sourceCtmcHistory Z ω=z} * sourceCtmcFiniteRateProduct θ rate z := by
  let μz := Measure.pi (fun i : Fin m => expMeasure (rate (z i)))
  haveI : ∀ i : Fin m, IsProbabilityMeasure (expMeasure (rate (z i))) :=
    fun i => isProbabilityMeasure_expMeasure (hr (z i))
  have hc : (∫⁻ v, sourceCtmcFiniteWeight θ v ∂μz) = sourceCtmcFiniteRateProduct θ rate z := by
    exact sourceCtmc_independent_finite_laplace μz (fun i v => v i)
      (fun i => measurable_pi_apply i) (fun i => rate (z i)) (fun i => hr (z i))
      (fun i => (measurePreserving_eval (fun i : Fin m => expMeasure (rate (z i))) i).hasLaw)
      (iIndepFun_pi (X := fun _ : Fin m => id) (fun _ => aemeasurable_id)) θ hθ
  have hv : Measurable (sourceCtmcWaitVector (m := m) Z A) :=
    measurable_pi_iff.mpr (fun i => sourceCtmcWait_measurable Z hZ A hA i.val)
  have hl : HasLaw (sourceCtmcWaitVector (m := m) Z A)
      (P {ω | sourceCtmcHistory Z ω=z} • μz) (P.restrict {ω | sourceCtmcHistory Z ω=z}) :=
    ⟨hv.aemeasurable, sourceCtmc_history_wait_restricted_law P Z hZ A hA rate hlaw hiA hZA z⟩
  rw [hl.lintegral_comp (sourceCtmcFiniteWeight_measurable θ).aemeasurable,
    lintegral_smul_measure, hc]
  rfl

theorem sourceCtmc_finite_transform (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → S) (hZ : ∀ k, Measurable (Z k))
    (A : S × ℕ → Ω → ℝ) (hA : ∀ q, Measurable (A q)) (rate : S → ℝ) (hr : ∀ s, 0 < rate s)
    (hlaw : ∀ q, HasLaw (A q) (expMeasure (rate q.1)) P) (hiA : iIndepFun A P)
    (hZA : IndepFun (fun ω k => Z k ω) (fun ω q => A q ω) P)
    (θ : ℝ) (hθ : 0 < θ) (m : ℕ) :
    (∫⁻ ω, sourceCtmcFiniteWeight θ (sourceCtmcWaitVector (m := m) Z A ω) ∂P) =
      ∫⁻ ω, sourceCtmcFiniteRateProduct θ rate (sourceCtmcHistory (m := m) Z ω) ∂P := by
  let H : (Fin m → S) → Set Ω := fun z => {ω | sourceCtmcHistory Z ω=z}
  have hm (z : Fin m → S) : MeasurableSet (H z) :=
    (measurableSet_singleton z).preimage (measurable_pi_iff.mpr (fun i => hZ i.val))
  have hd : Pairwise (Function.onFun Disjoint H) := by
    intro z w hzw
    apply Set.disjoint_left.mpr
    intro ω hz hw
    exact hzw (hz.symm.trans hw)
  have hu : (⋃ z, H z)=Set.univ := by ext ω; simp [H]
  have hs (f : Ω → ℝ≥0∞) : (∫⁻ ω, f ω ∂P) = ∑' z, ∫⁻ ω in H z, f ω ∂P := by
    have h := lintegral_iUnion (μ := P) hm hd f
    rwa [hu, Measure.restrict_univ] at h
  rw [hs, hs]
  apply tsum_congr
  intro z
  rw [sourceCtmc_history_laplace_transform P Z hZ A hA rate hr hlaw hiA hZA θ hθ z]
  have he : (fun ω => sourceCtmcFiniteRateProduct θ rate (sourceCtmcHistory (m := m) Z ω)) =ᵐ[P.restrict (H z)]
      fun _ => sourceCtmcFiniteRateProduct θ rate z := by
    filter_upwards [ae_restrict_mem (hm z)] with ω hω
    rw [show sourceCtmcHistory Z ω=z from hω]
  rw [lintegral_congr_ae he]
  simp only [lintegral_const, Measure.restrict_apply_univ, mul_comm]
  rfl

end ProSto.Poisson
