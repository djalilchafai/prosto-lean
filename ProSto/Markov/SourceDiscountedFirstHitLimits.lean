import ProSto.Markov.SourceMarkovGHOriginalSpace
import ProSto.Markov.InvariantTransientDominatedLimit

/-! The first-hit Laplace proof and its zero-parameter limit, in the
French Markov chapter, lines 784–799. -/

open MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section
namespace ProSto.Markov

variable {Ω E : Type*}

/-- Convergence to a finite sum for positive discount, including the
bounds on all transition powers used for the geometric comparison. -/
theorem discountedGreen_convergent [Countable E] [DecidableEq E] (K : E → E → ℝ≥0∞)
    (hK : ∀ x, ∑' y, K x y = 1) (r : ℝ) (hr : 0 < r) (x y : E) :
    (∀ n, 0 ≤ countableKernelPower K n x y ∧ countableKernelPower K n x y ≤ 1) ∧
    kernelLaplaceGreenPotentialStar K r x y < ⊤ ∧
    HasSum (fun n : ℕ => (laplaceWeight r (n+1)).toReal * (countableKernelPower K (n+1) x y).toReal)
      (kernelLaplaceGreenPotentialStar K r x y).toReal := by
  have hfin := kernelLaplaceGreenPotentialStar_ne_top_of_stochastic K hK r hr x y
  refine ⟨fun n => ⟨zero_le, countableKernelPower_le_one K hK n x y⟩, lt_top_iff_ne_top.mpr hfin, ?_⟩
  unfold kernelLaplaceGreenPotentialStar at hfin ⊢
  rw [ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hfin)]
  simpa only [ENNReal.toReal_mul] using (ENNReal.summable_toReal hfin).hasSum

private theorem discountedSeries_zeroLimit (a : ℕ → ℝ≥0∞) (time : ℕ → ℕ) :
    Antitone (fun r => ∑' n, laplaceWeight r (time n) * a n) ∧
    Tendsto (fun r => ∑' n, laplaceWeight r (time n) * a n) (𝓝[>] (0 : ℝ)) (𝓝 (∑' n, a n)) := by
  have hmono : Antitone (fun r => ∑' n, laplaceWeight r (time n) * a n) := by
    intro r s hrs
    apply ENNReal.tsum_le_tsum
    intro n
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg hrs) (Nat.cast_nonneg _)
  refine ⟨hmono, tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro b hb
    rw [ENNReal.tsum_eq_iSup_nat] at hb
    obtain ⟨k, hk⟩ := lt_iSup_iff.mp hb
    have hterm (n : ℕ) : Tendsto (fun r => laplaceWeight r (time n) * a n) (𝓝[>] (0 : ℝ)) (𝓝 (a n)) := by
      have hc : Continuous (fun r => laplaceWeight r (time n)) :=
        ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_neg.mul continuous_const))
      have hw : Tendsto (fun r => laplaceWeight r (time n)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        simpa [laplaceWeight] using hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)))
      simpa using ENNReal.Tendsto.mul_const (b := a n) hw (Or.inl one_ne_zero)
    have hp := tendsto_finsetSum (Finset.range k) (fun n _ => hterm n)
    filter_upwards [hp.eventually_const_lt hk] with r hr
    exact hr.trans_le (ENNReal.sum_le_tsum _)
  · intro b hb
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with r hr
    have h0 := hmono (le_of_lt hr)
    exact h0.trans_lt (by simpa [laplaceWeight] using hb)

variable [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E] [DecidableEq E]
variable [MeasurableSpace Ω]

/-- The weighted strong Markov factorization at the actual positive hitting
time on the original realization, for nonnegative measurable observables. -/
theorem source_discounted_firstHit_restart (S : SourceMarkovProcess Ω E) (x y : E)
    (hν : S.initialLaw = fun z => if z = x then 1 else 0) (r : ℝ)
    (f : (ℕ → E) → ℝ≥0∞) (hf : Measurable f) :
    let X := S.trajectory
    let T := actualFirstReturn y
    let Py := (canonicalSourceLawFrom S.transition S.transition_row_sum y).measure
    (∫⁻ ω, firstHitLaplaceWeight T r (X ω) * f (pathShiftAtFirstHit T (X ω)) ∂S.measure) =
      (∫⁻ p, f p ∂Py) * (∫⁻ ω, firstHitLaplaceWeight T r (X ω) ∂S.measure) := by
  dsimp only
  have hmap := sourceMarkov_pointStart_pathLaw S S.transition S.transition_row_sum x hν rfl
  have hF := measurable_firstHitStrongMarkovIntegrand actualFirstReturn actualFirstReturn_isFirstHitFamily y r f hf
  have hW := firstHitLaplaceWeight_measurable actualFirstReturn actualFirstReturn_isFirstHitFamily y r
  rw [← lintegral_map hF S.measurable_trajectory, ← lintegral_map hW S.measurable_trajectory, hmap, mul_comm]
  exact canonicalSourceLawFrom_strongMarkovLaplaceAtActualFirstHit _ _ x y r f hf

/-- The shifted sum uses the unsplit exponential at the total time t+n. -/
def discountedVisitAfterHit (r : ℝ) (y : E) (p : ℕ → E) : ℝ≥0∞ :=
  match actualFirstReturn y p with
  | none => 0
  | some t => ∑' n : ℕ, laplaceWeight r (t+n) * if p (t+n) = y then 1 else 0

/-- All three intermediate equalities in the discounted occupation display
and the quotient obtained from the finite positive denominator. -/
theorem source_discounted_firstHit_steps (S : SourceMarkovProcess Ω E) (x y : E)
    (hν : S.initialLaw = fun z => if z = x then 1 else 0) (r : ℝ) (hr : 0 < r) :
    let K := S.transition
    let Py := (canonicalSourceLawFrom K S.transition_row_sum y).measure
    let w := ∫⁻ ω, firstHitLaplaceWeight (actualFirstReturn y) r (S.trajectory ω) ∂S.measure
    let a := ∫⁻ ω, discountedVisitAfterHit r y (S.trajectory ω) ∂S.measure
    let b := (∫⁻ p, ∑' n : ℕ, laplaceWeight r n * if p n = y then 1 else 0 ∂Py) * w
    let d := 1 + kernelLaplaceGreenPotentialStar K r y y
    kernelLaplaceGreenPotentialStar K r x y = a ∧ a = b ∧ b = d*w ∧ w = kernelLaplaceGreenPotentialStar K r x y / d := by
  let K := S.transition
  let P := fun z => (canonicalSourceLawFrom K S.transition_row_sum z).measure
  let T := actualFirstReturn y
  let f (p : ℕ → E) := ∑' n : ℕ, laplaceWeight r n * if p n = y then 1 else 0
  have hf : Measurable f := Measurable.tsum (fun n => measurable_const.mul (Measurable.ite
    ((measurableSet_singleton y).preimage (measurable_pi_apply n)) measurable_const measurable_const))
  have hsum (p : ℕ → E) : discountedVisitAfterHit r y p = postFirstHitLaplaceVisits T r y p := by
    cases ht : actualFirstReturn y p with
    | none => simp [discountedVisitAfterHit, postFirstHitLaplaceVisits, T, ht]
    | some t =>
      simp only [discountedVisitAfterHit, postFirstHitLaplaceVisits, T, ht, ← ENNReal.tsum_mul_left]
      exact tsum_congr (fun n => by rw [laplaceWeight_add, mul_assoc])
  have he (p : ℕ → E) : discountedVisitAfterHit r y p = firstHitLaplaceWeight T r p * f (pathShiftAtFirstHit T p) := by
    rw [hsum, firstHitLaplaceWeight_eq_match]
    cases ht : T p <;> simp [postFirstHitLaplaceVisits, pathShiftAtFirstHit, f, ht]
  have hF : Measurable (discountedVisitAfterHit r y) := by
    rw [funext he]
    exact measurable_firstHitStrongMarkovIntegrand _ actualFirstReturn_isFirstHitFamily y r f hf
  have hmap : S.measure.map S.trajectory = P x := sourceMarkov_pointStart_pathLaw S K _ x hν rfl
  have hfirst : kernelLaplaceGreenPotentialStar K r x y = ∫⁻ ω, discountedVisitAfterHit r y (S.trajectory ω) ∂S.measure := by
    rw [← lintegral_map hF S.measurable_trajectory, hmap,
      ← pathLaplaceGreenPotentialStar_eq_kernel K P (canonicalSourceLawFrom_marginal K _) r x y]
    apply lintegral_congr
    intro p
    exact (congrFun (laplaceVisitCount_afterZero_eq_postFirstHitVisits T r y (actualFirstReturn_isFirstHitFamily y)) p).trans (hsum p).symm
  have hmid := source_discounted_firstHit_restart S x y hν r f hf
  dsimp only at hmid ⊢
  have hb : (∫⁻ p, f p ∂P y) = 1 + kernelLaplaceGreenPotentialStar K r y y :=
    (pathLaplaceGreenPotential_eq_kernel K P (canonicalSourceLawFrom_marginal K _) r y y).trans
      (kernelLaplaceGreenPotential_diag_eq_one_add_star K r y)
  have hsec := (lintegral_congr (fun ω => he (S.trajectory ω))).trans hmid
  have hthird := congrArg (fun a => a * ∫⁻ ω, firstHitLaplaceWeight T r (S.trajectory ω) ∂S.measure) hb
  refine ⟨hfirst, hsec, hthird, ?_⟩
  rw [hfirst.trans (hsec.trans hthird)]
  rw [mul_comm, ENNReal.mul_div_cancel_right (by simp)
    (ENNReal.add_ne_top.mpr ⟨by simp, kernelLaplaceGreenPotentialStar_ne_top_of_stochastic K S.transition_row_sum r hr y y⟩)]

/-- Both transforms increase as the discount decreases, with their full
one-sided limits, even when the undamped Green series is infinite. -/
theorem source_discounted_firstHit_zero_limits (S : SourceMarkovProcess Ω E) (x y : E) :
    let W (r : ℝ) := ∫⁻ ω, firstHitLaplaceWeight (actualFirstReturn y) r (S.trajectory ω) ∂S.measure
    Antitone (fun r => kernelLaplaceGreenPotentialStar S.transition r x y) ∧
    Tendsto (fun r => kernelLaplaceGreenPotentialStar S.transition r x y) (𝓝[>] 0) (𝓝 (kernelGreenPotentialStar S.transition x y)) ∧
    Antitone W ∧ Tendsto W (𝓝[>] 0) (𝓝 (S.measure {ω | actualPositiveHitTime y (S.trajectory ω) < ⊤})) := by
  have hg := discountedSeries_zeroLimit (fun n => countableKernelPower S.transition (n+1) x y) (fun n => n+1)
  refine ⟨hg.1, hg.2, ?_⟩
  let A (n : ℕ) := {ω | actualFirstReturn y (S.trajectory ω) = some n}
  have hA (n : ℕ) : MeasurableSet (A n) := (measurable_firstHitFiber actualFirstReturn actualFirstReturn_isFirstHitFamily y n).preimage S.measurable_trajectory
  have hs (r : ℝ) : (∫⁻ ω, firstHitLaplaceWeight (actualFirstReturn y) r (S.trajectory ω) ∂S.measure) =
      ∑' n, laplaceWeight r n * S.measure (A n) := by
    unfold firstHitLaplaceWeight
    have he (ω : Ω) (n : ℕ) : (if actualFirstReturn y (S.trajectory ω) = some n then laplaceWeight r n else 0) =
        (A n).indicator (fun _ => laplaceWeight r n) ω := by
      by_cases ht : actualFirstReturn y (S.trajectory ω) = some n <;> simp [A, Set.indicator, ht]
    simp_rw [he]
    rw [lintegral_tsum (fun n => (measurable_const.indicator (hA n)).aemeasurable)]
    simp_rw [lintegral_indicator_const (hA _)]
  have hz : (∑' n, S.measure (A n)) = S.measure {ω | actualPositiveHitTime y (S.trajectory ω) < ⊤} := by
    have hun : (⋃ n, A n) = {ω | actualPositiveHitTime y (S.trajectory ω) < ⊤} := by
      ext ω
      cases ht : actualFirstReturn y (S.trajectory ω) <;> simp [A, actualPositiveHitTime, ht]
    have hdis : Pairwise (fun m n => Disjoint (A m) (A n)) := by
      intro m n hmn
      apply Set.disjoint_left.mpr
      intro ω hm hn
      change actualFirstReturn y (S.trajectory ω) = some m at hm
      change actualFirstReturn y (S.trajectory ω) = some n at hn
      exact hmn (Option.some.inj (hm.symm.trans hn))
    rw [← hun, measure_iUnion hdis hA]
  simp_rw [hs, ← hz]
  exact discountedSeries_zeroLimit (fun n => S.measure (A n)) id

/-- Taking the right-hand limits in the discounted quotient gives the
undamped quotient of item (ii) whenever the target diagonal is finite. -/
theorem source_discounted_firstHit_recovers_quotient (S : SourceMarkovProcess Ω E) (x y : E)
    (hν : S.initialLaw = fun z => if z = x then 1 else 0)
    (hy : kernelGreenPotentialStar S.transition y y < ⊤) :
    kernelGreenPotentialStar S.transition x y < ⊤ ∧
    S.measure {ω | actualPositiveHitTime y (S.trajectory ω) < ⊤} =
      kernelGreenPotentialStar S.transition x y / (1 + kernelGreenPotentialStar S.transition y y) := by
  let K := S.transition
  let diag := 1 + kernelGreenPotentialStar K y y
  let G (r : ℝ) := kernelLaplaceGreenPotentialStar K r x y
  let D (r : ℝ) := 1 + kernelLaplaceGreenPotentialStar K r y y
  let H (r : ℝ) := ∫⁻ ω, firstHitLaplaceWeight (actualFirstReturn y) r (S.trajectory ω) ∂S.measure
  let p := S.measure {ω | actualPositiveHitTime y (S.trajectory ω) < ⊤}
  have hG := (source_discounted_firstHit_zero_limits S x y).2.1
  have hH := (source_discounted_firstHit_zero_limits S x y).2.2.2
  have hD : Tendsto D (𝓝[>] 0) (𝓝 diag) := tendsto_const_nhds.add (source_discounted_firstHit_zero_limits S y y).2.1
  have hd : diag ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨by simp, hy.ne⟩
  have hd0 : diag ≠ 0 := by simp [diag]
  have hratio := ENNReal.Tendsto.div hG (Or.inr hd0) hD (Or.inl hd)
  have he : H =ᶠ[𝓝[>] 0] (fun r => G r / D r) := by
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with r hr
    exact (source_discounted_firstHit_steps S x y hν r hr).2.2.2
  have hq : p = kernelGreenPotentialStar K x y / diag := tendsto_nhds_unique (hH.congr' he) hratio
  have hproduct : kernelGreenPotentialStar K x y = diag * p := by
    rw [hq, ENNReal.mul_div_cancel hd0 hd]
  let := S.probability
  exact ⟨hproduct ▸ ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hd) (lt_top_iff_ne_top.mpr (measure_ne_top _ _)), hq⟩

end ProSto.Markov
