import ProSto.Markov.SourceKakutaniDirichletClauses

/-! Martingale uniqueness proof of Kakutani's Dirichlet formula,
French Markov lines 1481–1496. -/
open MeasureTheory ProbabilityTheory ProSto.Martingales Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

/-- For an arbitrary Dirichlet solution on a finite closure, its zero
extension has a generator-compensated martingale. The generator vanishes
before the actual entrance, and Doob stopping yields a bounded stopped
martingale and the original boundary-payoff expectation. -/
theorem kakutani_stopped_martingale_uniqueness {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]
    (S : SourceMarkovProcess Ω E) (D : Set E) (hD : D.Finite)
    (hB : (sourceOuterBoundary S.transition D).Finite)
    (g : sourceOuterBoundary S.transition D → ℝ)
    (u : ↥(D ∪ sourceOuterBoundary S.transition D) → ℝ)
    (hu : sourceDirichletSolution S.transition D g u)
    (x : ↥(D ∪ sourceOuterBoundary S.transition D))
    (hν : S.initialLaw = constructCmPointInitialLaw x.val)
    (hexit : ∀ᵐ ω ∂S.measure, sourcePathFirstHit (sourceOuterBoundary S.transition D)
      (S.trajectory ω) ≠ ⊤) :
    let A := D ∪ sourceOuterBoundary S.transition D
    let f := sourceDirichletExtend A u
    let X := fun n ω => S.trajectory ω n
    let Y := fun n ω => f (X n ω)
    let T := fun ω => sourcePathFirstHit (sourceOuterBoundary S.transition D) (S.trajectory ω)
    let L := markovGenerator f (sourceMarkovTransitionAverage S f)
    let F := sourceMarkovProcessFiltration S
    (∀ y : A, f y = u y) ∧ (∀ y ∉ A, f y = 0) ∧
    (∀ᵐ ω ∂S.measure, X 0 ω = x.val) ∧
    (Martingale (fun n ω => Y n ω - ∑ j ∈ Finset.range n, L (X j ω)) F S.measure) ∧
    (∀ᵐ ω ∂S.measure, (∀ k : ℕ, (k : WithTop ℕ) < T ω → X k ω ∈ D ∧ L (X k ω) = 0) ∧
      ∀ n : ℕ, (∑ k ∈ Finset.range (min (n : WithTop ℕ) (T ω)).untopA, L (X k ω)) = 0) ∧
    Martingale (stoppedProcess Y T) F S.measure ∧
    (∃ C : ℝ, (∀ y, ‖f y‖ ≤ C) ∧ ∀ n ω, ‖stoppedProcess Y T n ω‖ ≤ C) ∧
    u x = ∫ ω, Y 0 ω ∂S.measure ∧
    (∫ ω, Y 0 ω ∂S.measure) = ∫ ω, stoppedValue Y T ω ∂S.measure ∧
    (∫ ω, stoppedValue Y T ω ∂S.measure) =
      ∫ ω, sourceDirichletExitPayoff (sourceOuterBoundary S.transition D) g (S.trajectory ω) ∂S.measure := by
  classical
  let := S.probability
  intro A f X Y T L F
  obtain ⟨C,_,hC⟩ := sourceDirichletExtend_bounded A (hD.union hB) u
  have hf (y : A) : f y = u y := by simp [f,sourceDirichletExtend]
  have hi := sourceMarkovProcess_initial_point_ae S x hν
  have hY : StronglyAdapted F Y := fun n =>
    ((measurable_of_countable f).comp (sourceMarkovProcess_coordinate_adapted S n)).stronglyMeasurable
  have hY0 : Integrable (Y 0) S.measure := (integrable_const C).mono'
    ((hY 0).mono (F.le _)).aestronglyMeasurable (ae_of_all _ fun ω => hC _)
  have hM := (markovGenerator_full_source_theorem S f
    (sourceMarkovProcess_bounded_marginal_integrable S f C hC)).1
  have hinit := martingale_const_fun F S.measure (hY 0) hY0
  have huM : Martingale (fun n ω => Y n ω - ∑ j ∈ Finset.range n, L (X j ω)) F S.measure := by
    convert hinit.add hM using 1
    funext n ω
    change f _ - _ = f _ + (f _ - f _ - _)
    ring
  have hh (y : E) (hy : y ∈ D) : sourceMarkovTransitionAverage S f y = f y :=
    (hu.2 y hy).trans (hf ⟨y,Or.inl hy⟩).symm
  have pre := sourceMarkovProcess_before_outerBoundary_ae S D x x.prop hν
  have hc : ∀ᵐ ω ∂S.measure, (∀ k : ℕ, (k : WithTop ℕ) < T ω → X k ω ∈ D ∧ L (X k ω) = 0) ∧
      ∀ n : ℕ, (∑ k ∈ Finset.range (min (n : WithTop ℕ) (T ω)).untopA, L (X k ω)) = 0 := by
    filter_upwards [pre,hexit] with ω hpre he
    have hk (k : ℕ) (hk : (k : WithTop ℕ) < T ω) : X k ω ∈ D ∧ L (X k ω) = 0 := by
      have hm := hpre k hk
      exact ⟨hm,sub_eq_zero.mpr (hh _ hm)⟩
    refine ⟨hk,fun n => Finset.sum_eq_zero (fun k hkn => (hk k ?_).2)⟩
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp (show T ω ≠ ⊤ from he)
    rw [←ht] at hkn ⊢
    exact WithTop.coe_lt_coe.mpr ((Finset.mem_range.mp hkn).trans_le (Nat.min_le_right n t))
  have hT := sourceMarkovProcess_firstHit_stopping S (sourceOuterBoundary S.transition D)
  have hstop := (doobStopping_full_source_theorem S.measure F _ T hT).1 huM
  have hst : Martingale (stoppedProcess Y T) F S.measure := by
    apply hstop.1.congr (hY.stoppedProcess_of_discrete hT)
    intro n
    filter_upwards [hc] with ω hω
    change Y _ ω - _ = Y _ ω
    exact (congrArg (fun z => Y (min (n : WithTop ℕ) (T ω)).untopA ω - z) (hω.2 n)).trans (sub_zero _)
  have hex := sourceMarkovProcess_bounded_harmonic_exit_expectation S D x x.prop hν f C hC hh hexit
  have h0 : (∫ ω, Y 0 ω ∂S.measure) = u x := by
    have he : Y 0 =ᵐ[S.measure] fun _ => u x := hi.mono fun ω hw => (congrArg f hw).trans (hf x)
    rw [integral_congr_ae he,integral_const,probReal_univ,one_smul]
  refine ⟨hf,fun y hy => by simp [f,sourceDirichletExtend,hy],hi,huM,hc,hst,
    ⟨C,hC,fun n ω => hC _⟩,h0.symm,h0.trans ((hex.2.trans (hf x)).symm),?_⟩
  apply integral_congr_ae
  filter_upwards [hexit] with ω he
  obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp (show T ω ≠ ⊤ from he)
  have hmem := ((sourcePathFirstHit_eq_coe_iff _ (S.trajectory ω) t).mp ht.symm).1
  rw [sourceDirichletExitPayoff_of_firstHit _ g _ t ht.symm]
  change Y (T ω).untopA ω = _
  have heq : (T ω).untopA = t := by rw [←ht]; rfl
  rw [heq]
  exact (hf ⟨_,Or.inr hmem⟩).trans (hu.1 ⟨_,hmem⟩)

end ProSto.Markov
