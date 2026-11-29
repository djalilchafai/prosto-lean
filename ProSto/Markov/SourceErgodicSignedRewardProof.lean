import ProSto.Markov.SourceErgodicSignedAverages

/-! Positive and negative parts, cancellation in the ratio theorem, and
the constant- and singleton-denominator specializations. -/
open Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]
variable (K : E → E → ℝ≥0∞) (hr : ∀ z, ∑' y,K z y=1) (x : E)

theorem ergodic_signed_reward_decomposition (hrec : sourceStateRecurrent K hr x) (f g : E → ℝ)
    (hf : Integrable f (returnOccupationMeasure K hr x)) (hg : Integrable g (returnOccupationMeasure K hr x))
    (hg0 : (∫ z, g z ∂returnOccupationMeasure K hr x) ≠ 0) :
    let μ := returnOccupationMeasure K hr x
    let fp := fun z => max 0 (f z)
    let fm := fun z => max 0 (-f z)
    let R := fun h n w => pathRewardSum h n w/(singletonVisitCount x w n:ℝ)
    f = fp - fm ∧ Integrable fp μ ∧ Integrable fm μ ∧
    ∀ᵐ w ∂(canonicalSourceLawFrom K hr x).measure,
      (∀ n, R f n w = R fp n w - R fm n w) ∧
      Tendsto (fun n => R f n w) atTop (𝓝 (∫ z,f z ∂μ)) ∧
      Tendsto (fun n => R f n w/R g n w) atTop (𝓝 ((∫ z,f z ∂μ)/(∫ z,g z ∂μ))) := by
  intro μ fp fm R
  have split : f=fp-fm := by ext z; dsimp [fp,fm]; grind
  refine ⟨split,by simpa [fp,max_comm] using hf.pos_part,by simpa [fm,max_comm] using hf.neg_part,?_⟩
  filter_upwards [canonical_reward_per_visit_strongLaw K hr x hrec f hf,
    canonical_reward_per_visit_strongLaw K hr x hrec g hg] with w hfw hgw
  refine ⟨fun n => ?_,hfw,hfw.div hgw hg0⟩
  simp only [R,pathRewardSum,split,Pi.sub_apply,Finset.sum_sub_distrib,sub_div]

theorem ergodic_constant_denominator_proof (S : SourceMarkovProcess Ω E)
    (hi : ∀ a b, sourceKernelLeads S.transition a b)
    (hrec : ∀ z, sourceStateRecurrent S.transition S.transition_row_sum z)
    (μ : Measure E) [IsProbabilityMeasure μ] (hμ : InvariantENNWeight S.transition (fun z => μ {z}))
    (f : E → ℝ) (hf : Integrable f μ) :
    (∀ w : ℕ → E, ∀ n, pathRewardSum (fun _ => (1:ℝ)) n w = n) ∧
    ∀ᵐ ω ∂S.measure, Tendsto (fun n => pathRewardSum f n (S.trajectory ω)/(n:ℝ)) atTop
      (𝓝 (∫ z,f z ∂μ)) := by
  refine ⟨fun w n => by simp [pathRewardSum],?_⟩
  have hInv : SourceInvariantMeasure S.transition μ := ⟨fun _ => measure_ne_top _ _,NeZero.ne μ,hμ⟩
  have he := (ergodic_signed_ratio S hi hrec μ hInv f (fun _ => 1) hf (integrable_const 1) (by simp)).2
  exact he.mono fun w h => by simpa [pathRewardSum] using h.2

theorem ergodic_null_singleton_factorization
    (hi : ∀ a b, sourceKernelLeads K a b) (hn : chapterNullRecurrent K hr x)
    (μ : Measure E) (hinv : SourceInvariantMeasure K μ) (f : E → ℝ) (hf : Integrable f μ) :
    let B := fun n w => pathRewardSum f n w
    let N := fun n w => (singletonVisitCount x w n : ℝ)
    ∀ᵐ w ∂(canonicalSourceLawFrom K hr x).measure,
      (∀ n, 0<n → (B n w/N n w)*(N n w/n) = B n w/n) ∧
      Tendsto (fun n => B n w/N n w) atTop (𝓝 ((μ {x}).toReal⁻¹ * ∫ z,f z ∂μ)) ∧
      Tendsto (fun n => N n w/n) atTop (𝓝 0) ∧
      Tendsto (fun n => B n w/n) atTop (𝓝 0) := by
  intro B N
  let P := canonicalSourceLawFrom K hr x
  let _ := P.probability
  have hs : ∀ᵐ w ∂P.measure, w 0 = x := by
    apply (mem_ae_iff_prob_eq_one ((measurableSet_singleton x).preimage (measurable_pi_apply 0))).mpr
    exact (P.initial_atom x).trans (canonicalSourceLawFrom_initial_self _ _ _)
  have ha := canonical_invariant_reward_per_visit_strongLaw K hr hi μ hinv.1 hinv.2.1 hinv.2.2 x hn.1 f hf
  have hb := canonical_recurrent_state_occupation_frequency K hr x hn.1
  rw [hn.2,ENNReal.inv_top,ENNReal.toReal_zero] at hb
  filter_upwards [hs,ha,hb] with w hstart hratio hfreq
  have eq (n : ℕ) (hn : 0<n) : (B n w/N n w)*(N n w/n) = B n w/n := by
    have hN : singletonVisitCount x w n ≠ 0 := by rw [singletonVisitCount_eq_one_add x w hstart n hn]; omega
    apply div_mul_div_cancel₀
    change (singletonVisitCount x w n : ℝ) ≠ 0
    exact_mod_cast hN
  refine ⟨eq,hratio,hfreq,?_⟩
  have lim := hratio.mul hfreq
  rw [mul_zero] at lim
  exact lim.congr' ((eventually_gt_atTop 0).mono eq)

end ProSto.Markov
