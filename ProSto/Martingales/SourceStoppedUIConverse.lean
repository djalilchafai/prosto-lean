import ProSto.Martingales.SourceStoppedUniformIntegrability
import ProSto.Martingales.SimpleWalkConditionalMean
import ProSto.Martingales.SimpleWalkIncrementFiltration
import ProSto.Martingales.SimpleWalkSymmetricIncrementLaw
import ProSto.Martingales.DoobStoppingSourceLimits
import Mathlib.Probability.ProductMeasure

/-! The all-positive fair-sign run, with the one-time delay printed in the source. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Martingales
variable {Ω : Type*} [m : MeasurableSpace Ω]

def sourceSignPrefix (Z : ℕ → Ω → ℝ) (n : ℕ) : Set Ω := {ω | ∀ j < n, Z j ω = 1}

def sourceDelayedRun (Z : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  (sourceSignPrefix Z (t-1)).indicator (fun _ => (2:ℝ)^(t-1)) ω - 1

def sourceDelayedSignFiltration (Z : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (Z n)) : Filtration ℕ m where
  seq n := simpleWalkIncrementFiltration Z hm (n-1)
  mono' := fun _ _ hij => (simpleWalkIncrementFiltration Z hm).mono (Nat.sub_le_sub_right hij 1)
  le' n := (simpleWalkIncrementFiltration Z hm).le (n-1)

private theorem sign_prefix_history (Z : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (Z n)) (n : ℕ) :
    MeasurableSet[simpleWalkIncrementFiltration Z hm n] (sourceSignPrefix Z n) := by
  have hh : Measurable[simpleWalkIncrementFiltration Z hm n] (simpleWalkIncrementHistory Z n) := by
    change Measurable[simpleWalkPastSigma _] _
    rw [simpleWalkPastSigma_eq_comap]
    exact comap_measurable _
  have he : sourceSignPrefix Z n = ⋂ j : Fin n, {ω | simpleWalkIncrementHistory Z n ω j = 1} := by
    ext ω; simp [sourceSignPrefix,simpleWalkIncrementHistory]
    exact ⟨fun h i => h i i.isLt, fun h j hj => h ⟨j,hj⟩⟩
  rw [he]
  exact MeasurableSet.iInter fun j => measurableSet_eq_fun ((measurable_pi_apply j).comp hh) measurable_const

theorem source_delayed_sign_martingale (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (Z n)) (hind : iIndepFun Z P)
    (hl : ∀ n, HasLaw (Z n) simpleWalkSymmetricIncrementLaw P) :
    let F := sourceDelayedSignFiltration Z hm
    let M := sourceDelayedRun Z
    F 0 = ⊥ ∧ (∀ ω, M 0 ω=0 ∧ M 1 ω=0) ∧ Martingale M F P ∧
    (∀ n, ∫ ω, M n ω ∂P = 0) := by
  classical
  intro F M
  let G := simpleWalkIncrementFiltration Z hm
  let H := fun n => (sourceSignPrefix Z n).indicator (fun _ => (2:ℝ)^n)
  have hH (n : ℕ) : StronglyMeasurable[G n] (H n) :=
    (measurable_const.indicator (sign_prefix_history Z hm n)).stronglyMeasurable
  have hiH (n : ℕ) : Integrable (H n) P :=
    (integrable_const _).indicator ((G.le n) _ (sign_prefix_history Z hm n))
  have hiM (n : ℕ) : Integrable (M n) P := (hiH (n-1)).sub (integrable_const _)
  have hz (ω : Ω) : M 0 ω=0 ∧ M 1 ω=0 := by simp [M,sourceDelayedRun,sourceSignPrefix]
  have hF : F 0 = ⊥ := by
    change simpleWalkPastSigma (simpleWalkIncrementHistory Z 0) = ⊥
    rw [simpleWalkPastSigma_eq_comap]
    have he : simpleWalkIncrementHistory Z 0 = fun _ => (fun i => Fin.elim0 i : Fin 0 → ℝ) := by
      funext ω i; exact i.elim0
    rw [he,MeasurableSpace.comap_const]
  have hmar : Martingale M F P := by
    apply martingale_of_condExp_sub_eq_zero_nat (fun n => (hH (n-1)).sub stronglyMeasurable_const) hiM
    intro n
    cases n with
    | zero =>
      have he : M 1 - M 0 = 0 := by funext ω; simp [Pi.sub_apply,(hz ω).1,(hz ω).2]
      rw [he,condExp_zero]
    | succ n =>
      have hstep : M (n+1+1)-M (n+1) =ᵐ[P] H n * Z n := by
        filter_upwards [(simpleWalk_increment_law_properties _ (hl n)).1] with ω hw
        have hp : ω ∈ sourceSignPrefix Z (n+1) ↔ ω ∈ sourceSignPrefix Z n ∧ Z n ω = 1 := by
          change (∀ j < n+1, Z j ω=1) ↔ (∀ j < n, Z j ω=1) ∧ Z n ω=1
          constructor
          · exact fun h => ⟨fun j hj => h j (by omega), h n (by omega)⟩
          · rintro ⟨h,hn⟩ j hj
            by_cases he : j=n
            · simpa [he] using hn
            · exact h j (by omega)
        by_cases ha : ω ∈ sourceSignPrefix Z n
        · rcases hw with he | he <;> simp [M,sourceDelayedRun,H,ha,hp,he,pow_succ,show (-1:ℝ)≠1 by norm_num] <;> ring
        · simp [M,sourceDelayedRun,H,ha,hp]
      have hiZ : Integrable (Z n) P := by
        apply Integrable.of_bound (hm n).aestronglyMeasurable 1
        filter_upwards [(simpleWalk_increment_law_properties _ (hl n)).1] with ω hw
        rcases hw with h|h <;> simp [h]
      have hprod : Integrable (H n * Z n) P := ((hiM _).sub (hiM _)).congr hstep
      have hp := condExp_mul_of_stronglyMeasurable_left (hH n) hprod hiZ
      have hc := simple_walk_independent_increment_condExp_eq_zero P (G n) (G.le n) (Z n)
        (hm n) (simpleWalkIncrement_independent_past P Z hm hind n) (simpleWalk_increment_law_properties _ (hl n)).2
      change P[M (n+1+1)-M (n+1) | G n] =ᵐ[P] 0
      refine (condExp_congr_ae hstep).trans (hp.trans ?_)
      filter_upwards [hc] with ω hw; change H n ω * P[Z n | G n] ω = 0; rw [hw]; simp
  refine ⟨hF,hz,hmar,fun n => ?_⟩
  have h := (hmar.setIntegral_eq (Nat.zero_le n) (s:=univ) MeasurableSet.univ).symm
  simpa [funext (fun ω => (hz ω).1)] using h

theorem source_delayed_sign_stopped_ui_counterexample (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (Z n)) (hind : iIndepFun Z P)
    (hl : ∀ n, HasLaw (Z n) simpleWalkSymmetricIncrementLaw P) :
    let F := sourceDelayedSignFiltration Z hm
    let M := sourceDelayedRun Z
    let T := fun _ : Ω => (1 : WithTop ℕ)
    F 0 = ⊥ ∧ (∀ ω, M 0 ω=0 ∧ M 1 ω=0) ∧ Martingale M F P ∧
    (∀ n, ∫ ω, M n ω ∂P = 0) ∧ (∀ᵐ ω ∂P, Tendsto (fun n => M n ω) atTop (𝓝 (-1))) ∧
    ¬ UniformIntegrable M 1 P ∧ IsStoppingTime F T ∧
    (∀ n ω, stoppedProcess M T n ω = 0) ∧ UniformIntegrable (stoppedProcess M T) 1 P := by
  classical
  intro F M T
  obtain ⟨hF,hz,hmar,hmean⟩ := source_delayed_sign_martingale P Z hm hind hl
  have mass (j : ℕ) : P {ω | Z j ω=1} = (2:ℝ≥0∞)⁻¹ := by
    rw [(hl j).measure_eq (p:=fun x => x=1) (measurableSet_singleton _)]
    change simpleWalkSymmetricIncrementLaw {1} = _
    norm_num [simpleWalkSymmetricIncrementLaw,Measure.smul_apply,Measure.add_apply,Measure.dirac_apply]
  let A := {ω | ∀ j, Z j ω = 1}
  have hA (n : ℕ) : P A ≤ ((2:ℝ≥0∞)⁻¹)^n := by
    let E := fun j => {ω | Z j ω = 1}
    have hset : A ⊆ ⋂ j ∈ Finset.range n, E j := by
      intro ω hω
      simp only [mem_iInter,E, mem_ofPred_eq]
      exact fun j _ => hω j
    have hi := hind.meas_biInter (S:=Finset.range n) (s:=E) (fun j _ =>
      (comap_measurable (Z j)) (measurableSet_singleton 1))
    exact (measure_mono hset).trans_eq (hi.trans (by simp [E,mass]))
  have null : P A=0 := le_antisymm
    (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (2:ℝ≥0∞)⁻¹<1)) hA) bot_le
  have ha : ∀ᵐ ω ∂P, ¬∀ j, Z j ω=1 := by simpa [ae_iff,A] using null
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => M n ω) atTop (𝓝 (-1)) := by
    filter_upwards [ha] with ω hw
    push Not at hw
    obtain ⟨j,hj⟩ := hw
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (j+2)] with n hn
    have hpre : ω ∉ sourceSignPrefix Z (n-1) := fun h => hj (h j (by omega))
    simp [M,sourceDelayedRun,hpre]
  have hstop (n : ℕ) (ω : Ω) : stoppedProcess M T n ω = 0 := by
    cases n with
    | zero => rw [stoppedProcess_eq_of_le (show (0:WithTop ℕ) ≤ T ω from by simp [T])]; exact (hz ω).1
    | succ n =>
      rw [stoppedProcess_eq_of_ge (i:=n+1) (show T ω ≤ (n+1:ℕ) from by simp [T])]
      exact (hz ω).2
  refine ⟨hF,hz,hmar,hmean,hlim,?_,isStoppingTime_const F 1,hstop,?_⟩
  · intro hui
    let L := fun _ : Ω => (-1:ℝ)
    have hlp := tendsto_Lp_finite_of_tendsto_ae (by norm_num : (1:ℝ≥0∞) ≤ 1) ENNReal.one_ne_top
      hui.aestronglyMeasurable (memLp_one_iff_integrable.mpr (integrable_const (-1:ℝ))) hui.unifIntegrable hlim
    have ht := tendsto_integral_of_L1' L (Eventually.of_forall hmar.integrable) hlp
    simp only [hmean, L, integral_const, probReal_univ, one_smul] at ht
    have he : (0:ℝ) = -1 := tendsto_nhds_unique tendsto_const_nhds ht
    norm_num at he
  · have he : stoppedProcess M T = fun _ _ => (0:ℝ) := funext fun n => funext (hstop n)
    rw [he]
    exact uniformIntegrable_const le_rfl ENNReal.one_ne_top (memLp_one_iff_integrable.mpr (integrable_const _))

/-- A concrete infinite product realizes the source iid signs. -/
theorem source_delayed_sign_model :
    ∃ (P : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P),
      iIndepFun (fun n (ω : ℕ → ℝ) => ω n) P ∧
      (∀ n, HasLaw (fun ω : ℕ → ℝ => ω n) simpleWalkSymmetricIncrementLaw P) := by
  let ν := simpleWalkSymmetricIncrementLaw
  letI : IsProbabilityMeasure ν := ⟨by
    simp [ν,simpleWalkSymmetricIncrementLaw,Measure.add_apply,Measure.smul_apply,ENNReal.inv_two_add_inv_two]⟩
  let P := Measure.infinitePi (fun _ : ℕ => ν)
  exact ⟨P,inferInstance,iIndepFun_infinitePi (X:=fun _ : ℕ => id) (fun _ => measurable_id),
    fun n => ⟨(measurable_pi_apply n).aemeasurable,Measure.infinitePi_map_eval _ n⟩⟩

end ProSto.Martingales
