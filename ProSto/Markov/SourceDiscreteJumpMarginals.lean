import ProSto.Markov.SourceDiscreteJumpJointLaw
import ProSto.Poisson.CtmcActualDiscreteExitFactorization

/-! Absorbing and nonabsorbing jump laws on the original discrete chain, lines 1133–1149. -/

open MeasureTheory ProbabilityTheory ProSto.Poisson Set
open scoped ENNReal ProbabilityTheory
noncomputable section
namespace ProSto.Markov

variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E]

abbrev discreteJumpEndpoint (S : SourceMarkovProcess Ω E) (n : ℕ) (x : E) :=
  finiteStoppingEndpoint S (fun ω => discretePathJumpTime (S.trajectory ω) n) x

/-- Actual difference of finite epochs, using zero as default when an epoch is infinite. -/
def discreteJumpHolding (S : SourceMarkovProcess Ω E) (n : ℕ) (ω : Ω) : ℕ :=
  (discretePathJumpTime (S.trajectory ω) (n+1)).untopD 0 -
    (discretePathJumpTime (S.trajectory ω) n).untopD 0

/-- The observation at the actual next epoch, using time zero off the finite event. -/
def discreteJumpDestination (S : SourceMarkovProcess Ω E) (n : ℕ) (ω : Ω) : E :=
  S.trajectory ω ((discretePathJumpTime (S.trajectory ω) (n+1)).untopD 0)

private theorem restart_at_jump (S : SourceMarkovProcess Ω E) (n : ℕ) (x : E)
    (hp : S.measure (discreteJumpEndpoint S n x) ≠ 0) :
    ∃ Y : Ω → ℕ → E, HasLaw Y (canonicalSourceLawFrom S.transition S.transition_row_sum x).measure
      S.measure[|discreteJumpEndpoint S n x] ∧ ∀ᵐ ω ∂S.measure[|discreteJumpEndpoint S n x],
      ∃ u : ℕ, discretePathJumpTime (S.trajectory ω) n = ↑u ∧ Y ω = fun j => S.trajectory ω (u+j) := by
  let T := fun ω => discretePathJumpTime (S.trajectory ω) n
  have ht := discrete_jump_times_stopping S n
  obtain ⟨Y,mY,hY⟩ := finiteStoppingFuture_exists S T ht x
  refine ⟨Y, ⟨mY.aemeasurable, (strongMarkov_finiteEndpoint_chain S T ht x hp Y mY hY).2.1⟩, ?_⟩
  have hH : MeasurableSet (discreteJumpEndpoint S n x) := by
    have he : discreteJumpEndpoint S n x = ⋃ t : ℕ, {ω | T ω = ↑t ∧ S.trajectory ω t = x} := by
      ext ω
      simp [discreteJumpEndpoint, finiteStoppingEndpoint, T]
    rw [he]
    exact MeasurableSet.iUnion fun t => (measurableSet_generalPathStoppingFiber _ _ T ht t).inter
      (sourceMarkovProcess_coordinate_measurable S t (measurableSet_singleton _))
  apply ae_cond_of_forall_mem hH
  rintro ω ⟨u,hu,_⟩
  exact ⟨u,hu,hY ω u hu⟩

private theorem prob_one_of_ae {μ : Measure Ω} [IsProbabilityMeasure μ] {p : Ω → Prop}
    (h : ∀ᵐ ω ∂μ, p ω) : μ {ω | p ω} = 1 := by
  calc
    _ = μ univ := measure_congr (h.mono fun ω hw => propext (iff_of_true hw (mem_univ ω)))
    _ = 1 := measure_univ

/-- A diagonal-one state is absorbing and the actual next jump is infinite with
conditional probability one at each positive-mass finite endpoint. -/
theorem discrete_jump_absorbing_conditional (S : SourceMarkovProcess Ω E) (n : ℕ) (x : E)
    (hp : S.measure (discreteJumpEndpoint S n x) ≠ 0) (hx : S.transition x x = 1) :
    sourceKernelClassClosed S.transition S.transition_row_sum {x} ∧
    S.measure[{ω | discretePathJumpTime (S.trajectory ω) (n+1) = ⊤} | discreteJumpEndpoint S n x] = 1 := by
  classical
  refine ⟨(absorbingState_iff_diagonal_one _ _ x).2 hx, ?_⟩
  let := S.probability
  let := cond_isProbabilityMeasure hp
  obtain ⟨Y,hlaw,hfinite⟩ := restart_at_jump S n x hp
  have hm : Measurable (fun z : ℕ → E => sourceCtmcFirstExitIndex z = ⊤) :=
    measurableSet_setOfPred.mp ((measurableSet_singleton _).preimage sourceCtmcFirstExitIndex_measurable)
  have ha := (hlaw.ae_iff hm).mpr (sourceCtmcFirstExit_absorbing_ae _ _ x hx)
  apply prob_one_of_ae
  filter_upwards [hfinite,ha] with ω hf htop
  obtain ⟨u,hu,hY⟩ := hf
  rw [show discretePathJumpTime (S.trajectory ω) (n+1) = _ from sourceCtmcEmbeddedIndex_next _ n u hu,
    ← hY, htop, WithTop.add_top]

/-- For a nonabsorbing state the next epoch is finite with conditional probability one.
The actual holding time has the positive geometric law and is independent of the
actual next state, whose law is the normalized off-diagonal row. -/
theorem discrete_jump_nonabsorbing_laws (S : SourceMarkovProcess Ω E) (n : ℕ) (x : E)
    (hp : S.measure (discreteJumpEndpoint S n x) ≠ 0) (hx : S.transition x x < 1) :
    let μ := S.measure[|discreteJumpEndpoint S n x]
    let p := sourceCtmcExitSuccess S.transition S.transition_row_sum x
    μ {ω | discretePathJumpTime (S.trajectory ω) (n+1) < ⊤} = 1 ∧
    IndepFun (discreteJumpHolding S n) (discreteJumpDestination S n) μ ∧
    HasLaw (discreteJumpHolding S n) ((geometricMeasure p).map Nat.succ) μ ∧
    HasLaw (discreteJumpDestination S n) (sourceCtmcDiscreteExitMeasure S.transition x) μ := by
  let μ := S.measure[|discreteJumpEndpoint S n x]
  let p := sourceCtmcExitSuccess S.transition S.transition_row_sum x
  let R := sourceCtmcDiscreteExitMeasure S.transition x
  let := S.probability
  let := cond_isProbabilityMeasure hp
  let : IsProbabilityMeasure R := sourceCtmcDiscreteExitMeasure_probability S.transition S.transition_row_sum x hx
  obtain ⟨Y,hlaw,hendpoint⟩ := restart_at_jump S n x hp
  have hmeas : Measurable (fun z : ℕ → E => sourceCtmcFirstExitIndex z ≠ ⊤) :=
    measurableSet_setOfPred.mp (((measurableSet_singleton _).preimage sourceCtmcFirstExitIndex_measurable).compl)
  have hfinite := (hlaw.ae_iff hmeas).mpr ((sourceCtmc_canonical_exit_good_ae S.transition S.transition_row_sum x hx).mono fun _ h => h.2)
  let F := fun ω => (sourceCtmcFirstExitCount (Y ω)).pred
  let Z := fun ω => sourceCtmcFirstExitDestination (Y ω)
  have hpair : HasLaw (fun ω => (F ω,Z ω)) ((geometricMeasure p).prod R) μ :=
    (sourceCtmc_actual_exit_pair_law S.transition S.transition_row_sum x hx).fun_comp hlaw
  have hF : HasLaw F (geometricMeasure p) μ := measurePreserving_fst.hasLaw.fun_comp hpair
  have hZ : HasLaw Z R μ := measurePreserving_snd.hasLaw.fun_comp hpair
  have hind := (indepFun_iff_hasLaw_prodMk_prod hF hZ).mpr hpair
  have ha : ∀ᵐ ω ∂μ, discretePathJumpTime (S.trajectory ω) (n+1) < ⊤ ∧
      discreteJumpHolding S n ω = (F ω).succ ∧ discreteJumpDestination S n ω = Z ω := by
    filter_upwards [hendpoint,hfinite] with ω hs hg
    obtain ⟨u,hu,hY⟩ := hs
    let v := sourceCtmcFirstExitCount (Y ω)
    have hv : 0 < v := sourceCtmcFirstExitCount_pos hg
    have hnext : discretePathJumpTime (S.trajectory ω) (n+1) = ↑(u+v) := by
      rw [show discretePathJumpTime (S.trajectory ω) (n+1) = _ from sourceCtmcEmbeddedIndex_next _ n u hu,
        ← hY, sourceCtmcFirstExitCount_index hg]
      rfl
    refine ⟨hnext ▸ WithTop.coe_lt_top _, ?_, ?_⟩
    · simp only [discreteJumpHolding, hnext, hu, Nat.cast_withTop, WithTop.untopD_coe,
        Nat.add_sub_cancel_left]
      exact (Nat.succ_pred_eq_of_pos hv).symm
    · change S.trajectory ω ((discretePathJumpTime (S.trajectory ω) (n+1)).untopD 0) = Y ω v
      rw [hnext, hY]
      rfl
  have hd := ha.mono fun _ h => h.2.1
  have hz := ha.mono fun _ h => h.2.2
  have hsucc : HasLaw Nat.succ ((geometricMeasure p).map Nat.succ) (geometricMeasure p) :=
    hasLaw_map (measurable_of_countable Nat.succ).aemeasurable
  refine ⟨prob_one_of_ae (ha.mono fun _ h => h.1), ?_, (hsucc.fun_comp hF).congr hd, hZ.congr hz⟩
  exact (hind.comp (measurable_of_countable Nat.succ) measurable_id).congr (hd.mono fun _ h => h.symm) (hz.mono fun _ h => h.symm)

/-- The two printed atom probabilities for each positive m and each y distinct from x. -/
theorem discrete_jump_marginal_atoms (S : SourceMarkovProcess Ω E) (n : ℕ) (x : E)
    (hp : S.measure (discreteJumpEndpoint S n x) ≠ 0) (hx : S.transition x x < 1)
    (m : ℕ) (hm : 0 < m) (y : E) (hy : y ≠ x) :
    let H := discreteJumpEndpoint S n x
    S.measure[{ω | discreteJumpHolding S n ω = m} | H] = S.transition x x ^ (m-1) * (1-S.transition x x) ∧
    S.measure[{ω | discreteJumpDestination S n ω = y} | H] = S.transition x y / (1-S.transition x x) := by
  obtain ⟨_,_,hD,hZ⟩ := discrete_jump_nonabsorbing_laws S n x hp hx
  refine ⟨?_, ?_⟩
  · cases m with
    | zero => omega
    | succ d =>
      let p := sourceCtmcExitSuccess S.transition S.transition_row_sum x
      have hp0 := sourceCtmcExitSuccess_ne_zero S.transition S.transition_row_sum x hx
      have he := hD.measure_eq (p := fun k => k = d+1) (measurableSet_singleton _)
      have pre : Nat.succ ⁻¹' ({d+1} : Set ℕ) = {d} := by ext k; simp
      change _ = ((geometricMeasure p).map Nat.succ) {d+1} at he
      rw [Measure.map_apply (measurable_of_countable Nat.succ) (measurableSet_singleton _), pre,
        geometricMeasure_singleton hp0] at he
      have hreal : ENNReal.ofReal (1 - (p : ℝ)) = S.transition x x := by
        change ENNReal.ofReal (1-(1-(S.transition x x).toReal)) = _
        rw [sub_sub_cancel, ENNReal.ofReal_toReal (ne_of_lt (hx.trans ENNReal.one_lt_top))]
      rw [ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr p.prop.2) _),
        ENNReal.ofReal_pow (sub_nonneg.mpr p.prop.2), hreal, sourceCtmcExitSuccess_ofReal] at he
      exact he
  · exact (hZ.measure_eq (p := fun z => z = y) (measurableSet_singleton y)).trans
      ((sourceCtmcDiscreteExitMeasure_singleton S.transition x y).trans (by simp [sourceCtmcDiscreteExitRow, hy]))

end ProSto.Markov
