import ProSto.Poisson.CtmcActualRunClockBlocks

/-! On an exact actual run history, the joint actual continuous durations
have the product Gamma law of the original disjoint clock blocks. -/
open MeasureTheory ProbabilityTheory Set Filter Classical
open scoped ENNReal
set_option autoImplicit false
noncomputable section
namespace ProSto.Poisson
open ProSto.Markov
variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E]
  [MeasurableSpace E] [MeasurableSingletonClass E]

def sourceCtmcActualDurationVector (S : SourceMarkovProcess Ω E)
    (A : E × ℕ → Ω → ℝ) (r : ℕ) (ω : Ω) (j : Fin r) : ℝ :=
  sourceCtmcActualHoldingDuration S A j.val ω

theorem sourceCtmcRunAtom_measurable (S : SourceMarkovProcess Ω E)
    (x : ℕ → E) (m : ℕ → ℕ) (r : ℕ) :
    MeasurableSet (S.trajectory ⁻¹' sourceCtmcRunAtom x m r) :=
  (sourceMarkovProcessFiltration S).le (sourceCtmcRunBoundary m r) _
    (sourceCtmcRunAtom_measurable_at_boundary S x m r)

/-- Independence of the entire original chain and the fixed disjoint clock
blocks gives the raw conditional block law, including null histories. -/
theorem sourceCtmc_fixed_run_clock_restricted_law (S : SourceMarkovProcess Ω E)
    (A : E × ℕ → Ω → ℝ) (hA : ∀ q, Measurable (A q)) (rate : E → ℝ)
    (hr : ∀ x, 0 < rate x)
    (hlaw : ∀ q, HasLaw (A q) (expMeasure (rate q.1)) S.measure) (hi : iIndepFun A S.measure)
    (hZA : IndepFun S.trajectory (fun ω q => A q ω) S.measure)
    (x : ℕ → E) (m : ℕ → ℕ) (r : ℕ) :
    (S.measure.restrict (S.trajectory ⁻¹' sourceCtmcRunAtom x m r)).map (sourceCtmcFixedRunSums A x m r) =
      S.measure (S.trajectory ⁻¹' sourceCtmcRunAtom x m r) •
        Measure.pi (fun j : Fin r => gammaMeasure ((m j.val : ℝ)+1) (rate (x j.val))) := by
  letI := S.probability
  have hV := sourceCtmcFixedRunSums_measurable A hA x m r
  have hL := sourceCtmcFixedRunSums_law S.measure A hA rate hr hlaw hi x m r
  have hmap : Measurable (fun a : E × ℕ → ℝ => fun j : Fin r =>
      ∑ i : Fin (m j.val+1), a (x j.val,sourceCtmcRunBoundary m j.val+i.val)) := by fun_prop
  have hind := hZA.comp measurable_id hmap
  have hC : MeasurableSet (sourceCtmcRunAtom x m r) := by
    have he : sourceCtmcRunAtom x m r = ⋂ j : Fin (r+1),
        {z | sourceCtmcEmbeddedIndex z j.val = (sourceCtmcRunBoundary m j.val : WithTop ℕ)} ∩
          {z | z (sourceCtmcRunBoundary m j.val) = x j.val} := by
      ext z
      simp only [sourceCtmcRunAtom,mem_ofPred_eq,mem_iInter,mem_inter_iff]
      constructor
      · intro h j; exact h j.val (by omega)
      · intro h j hj; exact h ⟨j,by omega⟩
    rw [he]
    exact MeasurableSet.iInter fun j =>
      ((measurableSet_singleton _).preimage (sourceCtmcEmbeddedIndex_path_measurable _)).inter
        ((measurableSet_singleton _).preimage (measurable_pi_apply _))
  apply Measure.ext
  intro D hD
  rw [Measure.map_apply hV hD,Measure.restrict_apply (hD.preimage hV),Measure.smul_apply,smul_eq_mul]
  rw [← hL.map_eq,Measure.map_apply hV hD]
  rw [Set.inter_comm]
  exact hind.measure_inter_preimage_eq_mul (sourceCtmcRunAtom x m r) D hC hD

/-- The target durations in the raw law are the actual S_(j+1)-S_j, with
S_j defined by continuous strict-future infima. -/
theorem sourceCtmc_actual_run_clock_restricted_law (S : SourceMarkovProcess Ω E)
    (A : E × ℕ → Ω → ℝ) (hA : ∀ q, Measurable (A q)) (rate : E → ℝ)
    (hr : ∀ x, 0 < rate x)
    (hlaw : ∀ q, HasLaw (A q) (expMeasure (rate q.1)) S.measure) (hi : iIndepFun A S.measure)
    (hZA : IndepFun S.trajectory (fun ω q => A q ω) S.measure)
    (hnonexplosion : ∀ᵐ ω ∂S.measure,
      nonExplosionTotalTime (sourceCtmcHolding (fun k ω => S.trajectory ω k) A) ω = ∞)
    (x : ℕ → E) (m : ℕ → ℕ) (r : ℕ) :
    (S.measure.restrict (S.trajectory ⁻¹' sourceCtmcRunAtom x m r)).map (sourceCtmcActualDurationVector S A r) =
      S.measure (S.trajectory ⁻¹' sourceCtmcRunAtom x m r) •
        Measure.pi (fun j : Fin r => gammaMeasure ((m j.val : ℝ)+1) (rate (x j.val))) := by
  letI := S.probability
  have hC := sourceCtmcRunAtom_measurable S x m r
  have hp := sourceCtmc_waits_positive_ae S.measure (fun k ω => S.trajectory ω k) A rate hr hlaw
  have hgood : ∀ᵐ ω ∂S.measure, (∀ k, 0 < sourceCtmcWait (fun k ω => S.trajectory ω k) A k ω) ∧
      nonExplosionTotalTime (sourceCtmcHolding (fun k ω => S.trajectory ω k) A) ω = ∞ := hp.and hnonexplosion
  have hgood' := Filter.Eventually.filter_mono (Measure.absolutelyContinuous_restrict
    (μ := S.measure) (s := S.trajectory ⁻¹' sourceCtmcRunAtom x m r)).ae_le hgood
  have he : sourceCtmcActualDurationVector S A r =ᵐ[S.measure.restrict (S.trajectory ⁻¹' sourceCtmcRunAtom x m r)]
      sourceCtmcFixedRunSums A x m r := by
    filter_upwards [hgood',ae_restrict_mem hC] with ω hg hω
    funext j
    have hb := sourceCtmc_arrivals_unbounded (fun k ω => S.trajectory ω k) A ω hg.1 hg.2
    have hprefix : S.trajectory ω ∈ sourceCtmcRunAtom x m (j.val+1) := fun k hk => hω k (by omega)
    rw [sourceCtmcRunAtom_succ] at hprefix
    have he : sourceCtmcFirstExitIndex (fun i => S.trajectory ω (sourceCtmcRunBoundary m j.val+i)) =
        ((m j.val+1 : ℕ) : WithTop ℕ) := hprefix.2.2.1
    have hf : sourceCtmcFirstExitIndex (fun i => S.trajectory ω (sourceCtmcRunBoundary m j.val+i)) ≠ ⊤ := by
      rw [he]
      exact WithTop.coe_ne_top
    have hid := sourceCtmc_actual_holding_exit_identity (S.trajectory ω) (fun q => A q ω) hg.1 hb j.val
      (sourceCtmcRunBoundary m j.val) (hω j.val (by omega)).1 hf
    have hcount : sourceCtmcFirstExitCount (fun i => S.trajectory ω (sourceCtmcRunBoundary m j.val+i)) = m j.val+1 := by
      unfold sourceCtmcFirstExitCount
      rw [he]
      rfl
    have hsum := congrArg Prod.fst hid.2
    change sourceCtmcActualHoldingDuration S A j.val ω = _ at hsum
    simp only [sourceCtmcCanonicalHoldingExit,hcount,Nat.pred_succ] at hsum
    rw [(hω j.val (by omega)).2] at hsum
    change sourceCtmcActualHoldingDuration S A j.val ω = _
    rw [hsum]
    exact (Fin.sum_univ_eq_sum_range (fun i => A (x j.val,sourceCtmcRunBoundary m j.val+i) ω) (m j.val+1)).symm
  rw [Measure.map_congr he]
  exact sourceCtmc_fixed_run_clock_restricted_law S A hA rate hr hlaw hi hZA x m r

end ProSto.Poisson
