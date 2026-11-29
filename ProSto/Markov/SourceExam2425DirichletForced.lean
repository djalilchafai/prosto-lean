import ProSto.Markov.DirichletFullSourceTheorem
import ProSto.Markov.FosterPositiveHitFirstStep
import ProSto.Markov.SourceDirichletKilledMaximum
import ProSto.Markov.ArchivedDirichletBoundaryOccupancy

/-! Examen ProSto 2024–2025, exercice 2, questions 1–2 and their solution:
inhomogeneous Dirichlet problem `L f = g` on `D`, `f = h` on `∂D`, for the
actual first entrance `τ` into the outer boundary, under `E^x τ < ∞`. -/
open MeasureTheory ProbabilityTheory Set Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]

/-- The hit index equals the genuine first entrance on hit paths. -/
theorem exam2425_hitIndex_of_firstHit (F : Set E) (ω : ℕ → E) (t : ℕ)
    (ht : sourcePathFirstHit F ω = (t : WithTop ℕ)) : sourceDirichletHitIndex F ω = t := by
  have hm := (sourcePathFirstHit_eq_coe_iff F ω t).mp ht
  have hex : ∃ n, ω n ∈ F := ⟨t, hm.1⟩
  rw [sourceDirichletHitIndex_eq_find F ω hex]
  exact (Nat.find_eq_iff hex).mpr hm

/-- Accumulated forcing `∑_{0 ≤ k < τ} g(X_k)` (g extended by zero off `D`;
on hit paths the index is the actual first entrance `τ`). -/
def exam2425ForcingSum (F D : Set E) (g : D → ℝ) (ω : ℕ → E) : ℝ :=
  ∑ k ∈ Finset.range (sourceDirichletHitIndex F ω), sourceDirichletExtend D g (ω k)

/-- The random variable `h(X_τ) - ∑_{0 ≤ k < τ} g(X_k)`. -/
def exam2425ForcedPayoff (F D : Set E) (h : F → ℝ) (g : D → ℝ) (ω : ℕ → E) : ℝ :=
  sourceDirichletExitPayoff F h ω - exam2425ForcingSum F D g ω

/-- The exercise function `f(x) = E^x(h(X_τ) - ∑_{0 ≤ k < τ} g(X_k))`. -/
def exam2425ForcedSolution (K : E → E → ℝ≥0∞) (hrow : ∀ x, ∑' y, K x y = 1)
    (D : Set E) (h : sourceOuterBoundary K D → ℝ) (g : D → ℝ) (x : E) : ℝ :=
  ∫ ω, exam2425ForcedPayoff (sourceOuterBoundary K D) D h g ω
    ∂homogeneousMarkovPathMeasure K hrow x

/-- Literal reading of the payoff on a path with first entrance `t`. -/
theorem exam2425ForcedPayoff_of_firstHit (F D : Set E) (h : F → ℝ) (g : D → ℝ)
    (ω : ℕ → E) (t : ℕ) (ht : sourcePathFirstHit F ω = (t : WithTop ℕ)) :
    exam2425ForcedPayoff F D h g ω =
      h ⟨ω t, ((sourcePathFirstHit_eq_coe_iff F ω t).mp ht).1⟩ -
        ∑ k ∈ Finset.range t, sourceDirichletExtend D g (ω k) := by
  rw [exam2425ForcedPayoff, sourceDirichletExitPayoff_of_firstHit F h ω t ht,
    exam2425ForcingSum, exam2425_hitIndex_of_firstHit F ω t ht]

theorem measurable_exam2425ForcingSum (F D : Set E) (g : D → ℝ) :
    Measurable (exam2425ForcingSum F D g) := by
  have hj : Measurable (fun p : (ℕ → E) × ℕ =>
      ∑ k ∈ Finset.range p.2, sourceDirichletExtend D g (p.1 k)) := by
    apply measurable_from_prod_countable_left
    intro n
    show Measurable (fun x : ℕ → E => ∑ k ∈ Finset.range n, sourceDirichletExtend D g (x k))
    exact Finset.measurable_sum _ (fun k _ =>
      (measurable_of_countable (sourceDirichletExtend D g)).comp (measurable_pi_apply k))
  exact hj.comp (measurable_id.prodMk (measurable_sourceDirichletHitIndex F))

theorem measurable_exam2425ForcedPayoff (F D : Set E) (h : F → ℝ) (g : D → ℝ) :
    Measurable (exam2425ForcedPayoff F D h g) :=
  (measurable_sourceDirichletExitPayoff F h).sub (measurable_exam2425ForcingSum F D g)

/-- The natural hit index is dominated by the extended first entrance. -/
theorem exam2425_hitIndex_le_firstHit (F : Set E) (ω : ℕ → E) :
    (sourceDirichletHitIndex F ω : ℝ≥0∞) ≤ ENat.toENNReal (sourcePathFirstHit F ω) := by
  cases ht : sourcePathFirstHit F ω with
  | top =>
    have : ENat.toENNReal (⊤ : ℕ∞) = ⊤ := rfl
    exact le_top.trans_eq this.symm
  | coe t =>
    rw [exam2425_hitIndex_of_firstHit F ω t ht]
    change ((t:ℕ) : ℝ≥0∞) ≤ ENat.toENNReal ((t : ℕ∞))
    rw [ENat.toENNReal_coe]

/-- `|h(X_τ) - ∑ g(X_k)| ≤ ‖h‖_∞ + ‖g‖_∞ τ`, as in the solution. -/
theorem exam2425ForcedPayoff_bound (F D : Set E) (hF : F.Finite) (hD : D.Finite)
    (h : F → ℝ) (g : D → ℝ) :
    ∃ Ch Cg : ℝ, 0 ≤ Ch ∧ 0 ≤ Cg ∧ ∀ ω,
      ‖exam2425ForcedPayoff F D h g ω‖ ≤ Ch + Cg * (sourceDirichletHitIndex F ω : ℝ) := by
  obtain ⟨Ch, hCh, hh⟩ := sourceDirichletExitPayoff_bounded F hF h
  obtain ⟨Cg, hCg, hg⟩ := sourceDirichletExtend_bounded D hD g
  refine ⟨Ch, Cg, hCh, hCg, fun ω => ?_⟩
  unfold exam2425ForcedPayoff exam2425ForcingSum
  calc ‖sourceDirichletExitPayoff F h ω -
        ∑ k ∈ Finset.range (sourceDirichletHitIndex F ω), sourceDirichletExtend D g (ω k)‖
      ≤ ‖sourceDirichletExitPayoff F h ω‖ +
        ‖∑ k ∈ Finset.range (sourceDirichletHitIndex F ω), sourceDirichletExtend D g (ω k)‖ :=
        norm_sub_le _ _
    _ ≤ Ch + ∑ k ∈ Finset.range (sourceDirichletHitIndex F ω), ‖sourceDirichletExtend D g (ω k)‖ :=
        add_le_add (hh ω) (norm_sum_le _ _)
    _ ≤ Ch + ∑ _k ∈ Finset.range (sourceDirichletHitIndex F ω), Cg :=
        add_le_add le_rfl (Finset.sum_le_sum fun k _ => hg _)
    _ = Ch + Cg * (sourceDirichletHitIndex F ω : ℝ) := by
        simp [mul_comm]

/-- Finite mean first entrance makes the actual payoff integrable
("f est bien définie"). -/
theorem exam2425ForcedPayoff_integrable (μ : Measure (ℕ → E)) [IsFiniteMeasure μ]
    (F D : Set E) (hF : F.Finite) (hD : D.Finite) (h : F → ℝ) (g : D → ℝ)
    (hτ : ∫⁻ ω, ENat.toENNReal (sourcePathFirstHit F ω) ∂μ < ⊤) :
    Integrable (exam2425ForcedPayoff F D h g) μ := by
  obtain ⟨Ch, Cg, hCh, hCg, hb⟩ := exam2425ForcedPayoff_bound F D hF hD h g
  have hidx : Integrable (fun ω => (sourceDirichletHitIndex F ω : ℝ)) μ := by
    refine ⟨((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
      (measurable_sourceDirichletHitIndex F)).aestronglyMeasurable, ?_⟩
    · unfold HasFiniteIntegral
      refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) hτ
      rw [Real.enorm_natCast]
      exact exam2425_hitIndex_le_firstHit F ω
  exact ((integrable_const Ch).add (hidx.const_mul Cg)).mono'
    (measurable_exam2425ForcedPayoff F D h g).aestronglyMeasurable (ae_of_all _ hb)

/-- One step of the path: the payoff from a point outside `F` is minus the
current forcing plus the payoff of the shifted path (finite entrance). -/
theorem exam2425ForcedPayoff_shift (F D : Set E) (h : F → ℝ) (g : D → ℝ) (ω : ℕ → E)
    (h0 : ω 0 ∉ F) (hfin : sourcePathFirstHit F ω ≠ ⊤) :
    exam2425ForcedPayoff F D h g ω =
      -sourceDirichletExtend D g (ω 0) + exam2425ForcedPayoff F D h g (fun n => ω (n+1)) := by
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hfin
  have hm := (sourcePathFirstHit_eq_coe_iff F ω t).mp ht.symm
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := by
    rcases t with _ | s
    · exact (h0 hm.1).elim
    · exact ⟨s, rfl⟩
  have hs : sourcePathFirstHit F (fun n => ω (n+1)) = (s : WithTop ℕ) := by
    apply (sourcePathFirstHit_eq_coe_iff F _ s).mpr
    exact ⟨hm.1, fun k hk => hm.2 (k+1) (by omega)⟩
  have hex := sourceDirichletExitPayoff_shift F h ω h0
  unfold exam2425ForcedPayoff exam2425ForcingSum
  rw [exam2425_hitIndex_of_firstHit F ω (s+1) ht.symm, exam2425_hitIndex_of_firstHit F _ s hs,
    hex, Finset.sum_range_succ']
  ring

/-- First-step decomposition of nonnegative path functionals for the actual
IT path law (derived from the strong Markov property at time one). -/
theorem exam2425_lintegral_shift (K : E → E → ℝ≥0∞) (hrow : ∀ x, ∑' y, K x y = 1) (x : E)
    (Φ : (ℕ → E) → ℝ≥0∞) (hΦ : Measurable Φ) :
    (∫⁻ ω, Φ (fun i => ω (i+1)) ∂homogeneousMarkovPathMeasure K hrow x) =
      ∑' y, K x y * ∫⁻ ω, Φ ω ∂homogeneousMarkovPathMeasure K hrow y := by
  have := canonical_lintegral_shift_one_eq_tsum K hrow x Φ hΦ
  simpa only [sourceDirichlet_canonical_eq_IT] using this

/-- Finite mean entrance time forces almost-sure finite entrance. -/
theorem exam2425_firstHit_finite_ae (μ : Measure (ℕ → E)) (F : Set E)
    (hτ : ∫⁻ ω, ENat.toENNReal (sourcePathFirstHit F ω) ∂μ < ⊤) :
    ∀ᵐ ω ∂μ, sourcePathFirstHit F ω ≠ ⊤ := by
  have h := ae_lt_top (measurable_sourcePathFirstHit_value F (Set.to_countable F).measurableSet) hτ.ne
  filter_upwards [h] with ω hω
  intro htop
  rw [htop] at hω
  exact (lt_irrefl _) hω

/-- Real first-step identity for an integrable path functional whose shifted
version is integrable, with the kernel row supported on a finite set `s`. -/
theorem exam2425_integral_shift (K : E → E → ℝ≥0∞) (hrow : ∀ x, ∑' y, K x y = 1) (x : E)
    (Φ : (ℕ → E) → ℝ) (hΦ : Measurable Φ) (s : Finset E) (hs : ∀ y ∉ s, K x y = 0)
    (hint : ∀ y ∈ s, Integrable Φ (homogeneousMarkovPathMeasure K hrow y))
    (hsh : Integrable (fun ω => Φ (fun i => ω (i+1))) (homogeneousMarkovPathMeasure K hrow x)) :
    (∫ ω, Φ (fun i => ω (i+1)) ∂homogeneousMarkovPathMeasure K hrow x) =
      ∑ y ∈ s, (K x y).toReal * ∫ ω, Φ ω ∂homogeneousMarkovPathMeasure K hrow y := by
  let P := fun y => homogeneousMarkovPathMeasure K hrow y
  have hK (y : E) : K x y ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.le_tsum y).trans_eq (hrow x))
  have part (Ψ : (ℕ → E) → ℝ) (hΨ : Measurable Ψ) (hi : ∀ y ∈ s, Integrable Ψ (P y)) :
      (∫⁻ ω, ENNReal.ofReal (Ψ (fun i => ω (i+1))) ∂P x).toReal =
        ∑ y ∈ s, (K x y).toReal * (∫⁻ ω, ENNReal.ofReal (Ψ ω) ∂P y).toReal := by
    have h1 := exam2425_lintegral_shift K hrow x (fun ω => ENNReal.ofReal (Ψ ω))
      (ENNReal.measurable_ofReal.comp hΨ)
    change (∫⁻ ω, ENNReal.ofReal (Ψ (fun i => ω (i+1))) ∂P x) = _ at h1
    rw [h1, tsum_eq_sum (s := s) (fun y hy => by simp [hs y hy]), ENNReal.toReal_sum]
    · simp only [ENNReal.toReal_mul]; rfl
    · intro y hy
      exact ENNReal.mul_ne_top (hK y) (hi y hy).lintegral_lt_top.ne
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hsh,
    part Φ hΦ hint, part (fun ω => -Φ ω) hΦ.neg (fun y hy => (hint y hy).neg),
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro y hy
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hint y hy)]
  ring

/-- Question 1 and its solution: `f` is well defined (integrable payoff from
every point of the closure), `f = h` on `∂D`, and `(P - I) f = g` on `D`,
where `P f (x) = ∑_{y ∈ D̄} P(x,y) f(y)` (the row of `x ∈ D` lives on `D̄`). -/
theorem source_exam2425_dirichlet_forced_existence (K : E → E → ℝ≥0∞)
    (hrow : ∀ x, ∑' y, K x y = 1) (D : Set E) (hD : D.Finite)
    (hB : (sourceOuterBoundary K D).Finite)
    (hτ : ∀ x ∈ D ∪ sourceOuterBoundary K D,
      ∫⁻ ω, ENat.toENNReal (sourcePathFirstHit (sourceOuterBoundary K D) ω)
        ∂homogeneousMarkovPathMeasure K hrow x < ⊤)
    (h : sourceOuterBoundary K D → ℝ) (g : D → ℝ) :
    let f := exam2425ForcedSolution K hrow D h g
    (∀ x ∈ D ∪ sourceOuterBoundary K D, Integrable
      (exam2425ForcedPayoff (sourceOuterBoundary K D) D h g) (homogeneousMarkovPathMeasure K hrow x)) ∧
    (∀ y : sourceOuterBoundary K D, f y = h y) ∧
    (∀ x : D, (∑ y ∈ (hD.union hB).toFinset, (K x y).toReal * f y) - f x = g x) := by
  intro f
  have hint : ∀ x ∈ D ∪ (sourceOuterBoundary K D), Integrable (exam2425ForcedPayoff (sourceOuterBoundary K D) D h g)
      (homogeneousMarkovPathMeasure K hrow x) := fun x hx =>
    exam2425ForcedPayoff_integrable _ (sourceOuterBoundary K D) D hB hD h g (hτ x hx)
  refine ⟨hint, ?_, ?_⟩
  · intro y
    have hi := sourceMarkovProcess_initial_point_ae (absorptionSourceProcess K hrow y) y rfl
    have he : exam2425ForcedPayoff (sourceOuterBoundary K D) D h g =ᵐ[homogeneousMarkovPathMeasure K hrow y]
        fun _ => h y := by
      filter_upwards [hi] with ω hω
      change ω 0 = y at hω
      have h0 : sourcePathFirstHit (sourceOuterBoundary K D) ω = ((0 : ℕ) : WithTop ℕ) :=
        (sourcePathFirstHit_eq_coe_iff (sourceOuterBoundary K D) ω 0).mpr ⟨hω ▸ y.prop, by omega⟩
      rw [exam2425ForcedPayoff_of_firstHit (sourceOuterBoundary K D) D h g ω 0 h0]
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero]
      congr 1
      exact Subtype.ext hω
    change (∫ ω, exam2425ForcedPayoff (sourceOuterBoundary K D) D h g ω ∂homogeneousMarkovPathMeasure K hrow y) = h y
    rw [integral_congr_ae he]
    simp
  · intro x
    have hxB : x.val ∉ (sourceOuterBoundary K D) := fun hb => hb.1 x.prop
    have hxA : x.val ∈ D ∪ (sourceOuterBoundary K D) := Or.inl x.prop
    let P := homogeneousMarkovPathMeasure K hrow x.val
    have hi := sourceMarkovProcess_initial_point_ae (absorptionSourceProcess K hrow x) x rfl
    have hae : exam2425ForcedPayoff (sourceOuterBoundary K D) D h g =ᵐ[P]
        fun ω => -g x + exam2425ForcedPayoff (sourceOuterBoundary K D) D h g (fun n => ω (n+1)) := by
      filter_upwards [hi, exam2425_firstHit_finite_ae P (sourceOuterBoundary K D) (hτ x hxA)] with ω hω hfin
      change ω 0 = x.val at hω
      rw [exam2425ForcedPayoff_shift (sourceOuterBoundary K D) D h g ω (hω ▸ hxB) hfin, hω]
      simp [sourceDirichletExtend, x.prop]
    have hsh : Integrable (fun ω => exam2425ForcedPayoff (sourceOuterBoundary K D) D h g (fun n => ω (n+1))) P := by
      refine ((hint x hxA).add (integrable_const (g x))).congr ?_
      filter_upwards [hae] with ω hω
      simp only [Pi.add_apply]
      rw [hω]
      ring
    have hfs := exam2425_integral_shift K hrow x.val (exam2425ForcedPayoff (sourceOuterBoundary K D) D h g)
      (measurable_exam2425ForcedPayoff (sourceOuterBoundary K D) D h g) (hD.union hB).toFinset
      (fun y hy => sourceOuterBoundary_row_support K D x x.prop y (by simpa using hy))
      (fun y hy => hint y (by simpa using hy)) hsh
    have hfx : f x = -g x + ∫ ω, exam2425ForcedPayoff (sourceOuterBoundary K D) D h g (fun n => ω (n+1)) ∂P := by
      change (∫ ω, exam2425ForcedPayoff (sourceOuterBoundary K D) D h g ω ∂P) = _
      rw [integral_congr_ae hae, integral_add (integrable_const _) hsh]
      simp
    rw [hfx, hfs]
    change (∑ y ∈ (hD.union hB).toFinset, (K x y).toReal * f y) -
      (-g x + ∑ y ∈ (hD.union hB).toFinset, (K x y).toReal * f y) = g x
    ring

omit [MeasurableSingletonClass E] [Countable E] in
/-- A kernel row supported on a finite set is the corresponding finite sum
of weighted Dirac masses. -/
theorem exam2425_transitionRowMeasure_eq_sum (K : E → E → ℝ≥0∞) (x : E) (s : Finset E)
    (hs : ∀ y ∉ s, K x y = 0) :
    transitionRowMeasure K x = ∑ y ∈ s, K x y • Measure.dirac y := by
  ext S hS
  rw [transitionRowMeasure, Measure.sum_apply _ hS, Measure.coe_finsetSum, Finset.sum_apply,
    tsum_eq_sum (s := s) (fun y hy => by simp [hs y hy])]

omit [Countable E] in
/-- The source row integral `P f(x)` of any real `f`, for `x ∈ D`, is the
finite sum over the closure `D̄`. -/
theorem exam2425_row_integral_eq_sum (K : E → E → ℝ≥0∞) (hrow : ∀ x, ∑' y, K x y = 1)
    (D : Set E) (hD : D.Finite) (hB : (sourceOuterBoundary K D).Finite)
    (x : E) (hx : x ∈ D) (v : E → ℝ) :
    (∫ y, v y ∂transitionRowMeasure K x) =
      ∑ y ∈ (hD.union hB).toFinset, (K x y).toReal * v y := by
  have hK (y : E) : K x y ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.le_tsum y).trans_eq (hrow x))
  rw [exam2425_transitionRowMeasure_eq_sum K x (hD.union hB).toFinset
    (fun y hy => sourceOuterBoundary_row_support K D x hx y (by simpa using hy)),
    integral_finsetSum_measure]
  · apply Finset.sum_congr rfl
    intro y _
    rw [integral_smul_measure, integral_dirac, smul_eq_mul]
  · intro y _
    exact (integrable_dirac (by simp) ).smul_measure (hK y)

omit [Countable E] in
/-- The generator equation in the source integral form is the finite-sum form. -/
theorem exam2425_generator_iff (K : E → E → ℝ≥0∞) (hrow : ∀ x, ∑' y, K x y = 1)
    (D : Set E) (hD : D.Finite) (hB : (sourceOuterBoundary K D).Finite)
    (u : ↥(D ∪ sourceOuterBoundary K D) → ℝ) (x : E) (hx : x ∈ D) :
    (∫ y, sourceDirichletExtend (D ∪ sourceOuterBoundary K D) u y ∂transitionRowMeasure K x) =
      ∑ y ∈ (hD.union hB).toFinset, (K x y).toReal *
        sourceDirichletExtend (D ∪ sourceOuterBoundary K D) u y :=
  exam2425_row_integral_eq_sum K hrow D hD hB x hx _

/-- Question 2 and its solution (difference of two solutions solves the homogeneous
problem, which has only the zero solution): any `q` with `q = h` on `∂D` and
`(P - I) q = g` on `D` coincides with the function `f` of question 1 on `D̄`. -/
theorem source_exam2425_dirichlet_forced_uniqueness (K : E → E → ℝ≥0∞)
    (hrow : ∀ x, ∑' y, K x y = 1) (D : Set E) (hD : D.Finite)
    (hB : (sourceOuterBoundary K D).Finite)
    (hτ : ∀ x ∈ D ∪ sourceOuterBoundary K D,
      ∫⁻ ω, ENat.toENNReal (sourcePathFirstHit (sourceOuterBoundary K D) ω)
        ∂homogeneousMarkovPathMeasure K hrow x < ⊤)
    (h : sourceOuterBoundary K D → ℝ) (g : D → ℝ) (q : E → ℝ)
    (hqB : ∀ y : sourceOuterBoundary K D, q y = h y)
    (hqD : ∀ x : D, (∑ y ∈ (hD.union hB).toFinset, (K x y).toReal * q y) - q x = g x) :
    ∀ x ∈ D ∪ sourceOuterBoundary K D, q x = exam2425ForcedSolution K hrow D h g x := by
  obtain ⟨_, hfB, hfD⟩ := source_exam2425_dirichlet_forced_existence K hrow D hD hB hτ h g
  set f := exam2425ForcedSolution K hrow D h g
  let A := D ∪ sourceOuterBoundary K D
  let u : ↥A → ℝ := fun a => f a - q a
  have hext (y : E) (hy : y ∈ A) : sourceDirichletExtend A u y = f y - q y := by
    simp [sourceDirichletExtend, hy, u]
  have hsol : sourceDirichletSolution K D 0 u := by
    constructor
    · intro y
      change f y - q y = 0
      rw [hfB y, hqB y, sub_self]
    · intro x hx
      rw [exam2425_generator_iff K hrow D hD hB u x hx]
      have h1 := hfD ⟨x, hx⟩
      have h2 := hqD ⟨x, hx⟩
      simp only at h1 h2
      have hs : (∑ y ∈ (hD.union hB).toFinset, (K x y).toReal * sourceDirichletExtend A u y) =
          (∑ y ∈ (hD.union hB).toFinset, (K x y).toReal * f y) -
            ∑ y ∈ (hD.union hB).toFinset, (K x y).toReal * q y := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro y hy
        rw [hext y (by simpa [A] using hy)]
        ring
      rw [hs]
      change _ = f x - q x
      linarith
  have hexit : ∀ x ∈ D, ∀ᵐ ω ∂homogeneousMarkovPathMeasure K hrow x,
      sourcePathFirstHit (sourceOuterBoundary K D) ω < ⊤ := by
    intro x hx
    filter_upwards [exam2425_firstHit_finite_ae _ _ (hτ x (Or.inl hx))] with ω hω
    exact lt_top_iff_ne_top.mpr hω
  have hz := (dirichlet_killed_maximum_estimate K hrow D hD hB hexit u hsol).2.2
  intro x hx
  have := congrFun hz ⟨x, hx⟩
  change f x - q x = 0 at this
  linarith

/-- First-step atom: `E^x(Φ∘θ_1 · 1_{X_1 = y}) = P(x,y) E^y(Φ)`, and the
sum of these atoms over the finite support of the row is `E^x(Φ∘θ_1)`. -/
theorem exam2425_firstStep_atoms (K : E → E → ℝ≥0∞) (hrow : ∀ x, ∑' y, K x y = 1) (x : E)
    (Φ : (ℕ → E) → ℝ) (hΦ : Measurable Φ) (s : Finset E) (hs : ∀ y ∉ s, K x y = 0)
    (hint : ∀ y ∈ s, Integrable Φ (homogeneousMarkovPathMeasure K hrow y))
    (hsh : Integrable (fun ω => Φ (fun i => ω (i+1))) (homogeneousMarkovPathMeasure K hrow x)) :
    (∀ y ∈ s, (∫ ω, Φ (fun i => ω (i+1)) * (if ω 1 = y then 1 else 0)
        ∂homogeneousMarkovPathMeasure K hrow x) =
        (K x y).toReal * ∫ ω, Φ ω ∂homogeneousMarkovPathMeasure K hrow y) ∧
    (∫ ω, Φ (fun i => ω (i+1)) ∂homogeneousMarkovPathMeasure K hrow x) =
      ∑ y ∈ s, ∫ ω, Φ (fun i => ω (i+1)) * (if ω 1 = y then 1 else 0)
        ∂homogeneousMarkovPathMeasure K hrow x := by
  have atom (y : E) (hy : y ∈ s) : (∫ ω, Φ (fun i => ω (i+1)) * (if ω 1 = y then 1 else 0)
        ∂homogeneousMarkovPathMeasure K hrow x) =
        (K x y).toReal * ∫ ω, Φ ω ∂homogeneousMarkovPathMeasure K hrow y := by
    let Ψ : (ℕ → E) → ℝ := fun ω => Φ ω * (if ω 0 = y then 1 else 0)
    have hmy : Measurable (fun ω : ℕ → E => if ω 0 = y then (1:ℝ) else 0) :=
      Measurable.ite ((measurableSet_singleton y).preimage (measurable_pi_apply 0))
        measurable_const measurable_const
    have hΨ : Measurable Ψ := hΦ.mul hmy
    have hz (z : E) (hz : z ∈ s) : Integrable Ψ (homogeneousMarkovPathMeasure K hrow z) := by
      refine (hint z hz).mul_of_top_left ?_
      exact memLp_top_of_bound hmy.aestronglyMeasurable 1 (ae_of_all _ fun ω => by
        split_ifs <;> simp)
    have hshΨ : Integrable (fun ω => Ψ (fun i => ω (i+1))) (homogeneousMarkovPathMeasure K hrow x) := by
      refine hsh.mul_of_top_left ?_
      have hm1 : Measurable (fun ω : ℕ → E => if ω 1 = y then (1:ℝ) else 0) :=
        Measurable.ite ((measurableSet_singleton y).preimage (measurable_pi_apply 1))
          measurable_const measurable_const
      exact memLp_top_of_bound hm1.aestronglyMeasurable 1 (ae_of_all _ fun ω => by
        split_ifs <;> simp)
    have h := exam2425_integral_shift K hrow x Ψ hΨ s hs hz hshΨ
    have hval (z : E) : (∫ ω, Ψ ω ∂homogeneousMarkovPathMeasure K hrow z) =
        if z = y then ∫ ω, Φ ω ∂homogeneousMarkovPathMeasure K hrow y else 0 := by
      have hi := sourceMarkovProcess_initial_point_ae (absorptionSourceProcess K hrow z) z rfl
      have he : Ψ =ᵐ[homogeneousMarkovPathMeasure K hrow z]
          fun ω => if z = y then Φ ω else 0 := by
        filter_upwards [hi] with ω hω
        change ω 0 = z at hω
        simp only [Ψ, hω]
        split_ifs <;> simp
      rw [integral_congr_ae he]
      split_ifs with hzy
      · subst hzy; rfl
      · simp
    simp only [hval, mul_ite, mul_zero, Finset.sum_ite_eq', hy, ite_true] at h
    exact h
  refine ⟨atom, ?_⟩
  rw [exam2425_integral_shift K hrow x Φ hΦ s hs hint hsh]
  exact Finset.sum_congr rfl fun y hy => (atom y hy).symm

/-- Transport of the first-step atoms to any functional a.s. equal to `Φ∘θ_1`. -/
theorem exam2425_firstStep_atoms_congr (K : E → E → ℝ≥0∞) (hrow : ∀ x, ∑' y, K x y = 1) (x : E)
    (Φ Ξ : (ℕ → E) → ℝ) (hΦ : Measurable Φ) (s : Finset E) (hs : ∀ y ∉ s, K x y = 0)
    (hint : ∀ y ∈ s, Integrable Φ (homogeneousMarkovPathMeasure K hrow y))
    (hsh : Integrable (fun ω => Φ (fun i => ω (i+1))) (homogeneousMarkovPathMeasure K hrow x))
    (he : Ξ =ᵐ[homogeneousMarkovPathMeasure K hrow x] fun ω => Φ (fun i => ω (i+1))) :
    (∀ y ∈ s, (∫ ω, Ξ ω * (if ω 1 = y then 1 else 0) ∂homogeneousMarkovPathMeasure K hrow x) =
        (K x y).toReal * ∫ ω, Φ ω ∂homogeneousMarkovPathMeasure K hrow y) ∧
    (∫ ω, Ξ ω ∂homogeneousMarkovPathMeasure K hrow x) =
      ∑ y ∈ s, ∫ ω, Ξ ω * (if ω 1 = y then 1 else 0) ∂homogeneousMarkovPathMeasure K hrow x := by
  obtain ⟨h1, h2⟩ := exam2425_firstStep_atoms K hrow x Φ hΦ s hs hint hsh
  have hm (y : E) : (fun ω => Ξ ω * (if ω 1 = y then (1:ℝ) else 0)) =ᵐ[homogeneousMarkovPathMeasure K hrow x]
      fun ω => Φ (fun i => ω (i+1)) * (if ω 1 = y then 1 else 0) := by
    filter_upwards [he] with ω hω
    rw [hω]
  refine ⟨fun y hy => (integral_congr_ae (hm y)).trans (h1 y hy), ?_⟩
  rw [integral_congr_ae he, h2]
  exact Finset.sum_congr rfl fun y _ => (integral_congr_ae (hm y)).symm

/-- Closure hypotheses packaged: integrability of the exit payoff and the
forcing sum, from every point of the closure. -/
theorem exam2425_forcingSum_integrable (μ : Measure (ℕ → E)) [IsFiniteMeasure μ]
    (F D : Set E) (hF : F.Finite) (hD : D.Finite) (g : D → ℝ)
    (hτ : ∫⁻ ω, ENat.toENNReal (sourcePathFirstHit F ω) ∂μ < ⊤) :
    Integrable (exam2425ForcingSum F D g) μ := by
  have h := (exam2425ForcedPayoff_integrable μ F D hF hD 0 g hτ).neg
  refine h.congr (ae_of_all _ fun ω => ?_)
  have h0 : sourceDirichletExitPayoff F (0 : F → ℝ) ω = 0 := by
    simp [sourceDirichletExitPayoff, sourceDirichletExtend]
  simp [exam2425ForcedPayoff, h0]

/-- Solution, question 1: for `x ∈ ∂D`, `τ = 0` almost surely and `f(x) = h(x)`. -/
theorem source_exam2425_dirichlet_boundary_value (K : E → E → ℝ≥0∞)
    (hrow : ∀ x, ∑' y, K x y = 1) (D : Set E) (hD : D.Finite)
    (hB : (sourceOuterBoundary K D).Finite)
    (hτ : ∀ x ∈ D ∪ sourceOuterBoundary K D,
      ∫⁻ ω, ENat.toENNReal (sourcePathFirstHit (sourceOuterBoundary K D) ω)
        ∂homogeneousMarkovPathMeasure K hrow x < ⊤)
    (h : sourceOuterBoundary K D → ℝ) (g : D → ℝ) (x : sourceOuterBoundary K D) :
    (∀ᵐ ω ∂homogeneousMarkovPathMeasure K hrow x,
      sourcePathFirstHit (sourceOuterBoundary K D) ω = ((0 : ℕ) : WithTop ℕ)) ∧
    exam2425ForcedSolution K hrow D h g x = h x := by
  refine ⟨?_, (source_exam2425_dirichlet_forced_existence K hrow D hD hB hτ h g).2.1 x⟩
  filter_upwards [sourceMarkovProcess_initial_point_ae (absorptionSourceProcess K hrow x) x rfl]
    with ω hω
  change ω 0 = x at hω
  exact (sourcePathFirstHit_eq_coe_iff _ ω 0).mpr ⟨hω ▸ x.prop, by omega⟩

omit [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E] in
/-- Solution, question 1: the definition of `∂D` gives `τ ≥ 1` on `{X_0 = x}`, `x ∈ D`. -/
theorem source_exam2425_dirichlet_interior_exit_ge_one (K : E → E → ℝ≥0∞) (D : Set E)
    (ω : ℕ → E) (h0 : ω 0 ∈ D) :
    ((1 : ℕ) : WithTop ℕ) ≤ sourcePathFirstHit (sourceOuterBoundary K D) ω := by
  have h : ((0 : ℕ) : WithTop ℕ) < sourcePathFirstHit (sourceOuterBoundary K D) ω := by
    rw [sourcePathFirstHit_survival]
    rintro ⟨j, hj, hjB⟩
    have : j = 0 := by omega
    subst this
    exact hjB.1 h0
  revert h
  cases sourcePathFirstHit (sourceOuterBoundary K D) ω with
  | top => intro _; exact le_top
  | coe t =>
    intro h
    exact WithTop.coe_le_coe.mpr (by have := WithTop.coe_lt_coe.mp h; omega)

theorem exam2425_forcingSum_eq_neg_payoff (F D : Set E) (g : D → ℝ) (ω : ℕ → E) :
    exam2425ForcingSum F D g ω = -exam2425ForcedPayoff F D 0 g ω := by
  have h0 : sourceDirichletExitPayoff F (0 : F → ℝ) ω = 0 := by
    simp [sourceDirichletExitPayoff, sourceDirichletExtend]
  simp [exam2425ForcedPayoff, h0]

theorem exam2425_forcingSum_shift (F D : Set E) (g : D → ℝ) (ω : ℕ → E)
    (h0 : ω 0 ∉ F) (hfin : sourcePathFirstHit F ω ≠ ⊤) :
    exam2425ForcingSum F D g ω =
      sourceDirichletExtend D g (ω 0) + exam2425ForcingSum F D g (fun n => ω (n+1)) := by
  rw [exam2425_forcingSum_eq_neg_payoff, exam2425_forcingSum_eq_neg_payoff,
    exam2425ForcedPayoff_shift F D 0 g ω h0 hfin]
  ring

/-- Solution, question 1, first display: for `x ∈ D`,
`E^x h(X_τ) = ∑_{y ∈ D̄} E^x(h(X_τ) 1_{X_1 = y}) = ∑_{y ∈ D̄} E^y(h(X_τ)) P(x,y)`. -/
theorem source_exam2425_dirichlet_exit_firstStep (K : E → E → ℝ≥0∞)
    (hrow : ∀ x, ∑' y, K x y = 1) (D : Set E) (hD : D.Finite)
    (hB : (sourceOuterBoundary K D).Finite) (h : sourceOuterBoundary K D → ℝ) (x : D) :
    (∫ ω, sourceDirichletExitPayoff (sourceOuterBoundary K D) h ω
        ∂homogeneousMarkovPathMeasure K hrow x) =
      ∑ y ∈ (hD.union hB).toFinset, ∫ ω, sourceDirichletExitPayoff (sourceOuterBoundary K D) h ω *
        (if ω 1 = y then 1 else 0) ∂homogeneousMarkovPathMeasure K hrow x ∧
    ∀ y ∈ (hD.union hB).toFinset, (∫ ω, sourceDirichletExitPayoff (sourceOuterBoundary K D) h ω *
        (if ω 1 = y then 1 else 0) ∂homogeneousMarkovPathMeasure K hrow x) =
      (∫ ω, sourceDirichletExitPayoff (sourceOuterBoundary K D) h ω
        ∂homogeneousMarkovPathMeasure K hrow y) * (K x y).toReal := by
  have hxB : x.val ∉ sourceOuterBoundary K D := fun hb => hb.1 x.prop
  have hint (y : E) := sourceKakutaniFunction_integrable K hrow _ hB h y
  have he : sourceDirichletExitPayoff (sourceOuterBoundary K D) h =ᵐ[homogeneousMarkovPathMeasure K hrow x]
      fun ω => sourceDirichletExitPayoff (sourceOuterBoundary K D) h (fun i => ω (i+1)) := by
    filter_upwards [sourceMarkovProcess_initial_point_ae (absorptionSourceProcess K hrow x) x rfl]
      with ω hω
    change ω 0 = x.val at hω
    exact sourceDirichletExitPayoff_shift _ h ω (hω ▸ hxB)
  have hsh := (hint x.val).congr he
  obtain ⟨h1, h2⟩ := exam2425_firstStep_atoms_congr K hrow x _ _
    (measurable_sourceDirichletExitPayoff _ h) (hD.union hB).toFinset
    (fun y hy => sourceOuterBoundary_row_support K D x x.prop y (by simpa using hy))
    (fun y _ => hint y) hsh he
  exact ⟨h2, fun y hy => (h1 y hy).trans (mul_comm _ _)⟩

/-- Solution, question 1, second display: for `x ∈ D`,
`E^x ∑_{0≤k<τ} g(X_k) = g(x) + ∑_{y ∈ D̄} E^x(∑_{1≤k<τ} g(X_k) 1_{X_1=y})`
and each term equals `E^y(∑_{0≤k<τ} g(X_k)) P(x,y)`. -/
theorem source_exam2425_dirichlet_forcing_firstStep (K : E → E → ℝ≥0∞)
    (hrow : ∀ x, ∑' y, K x y = 1) (D : Set E) (hD : D.Finite)
    (hB : (sourceOuterBoundary K D).Finite)
    (hτ : ∀ x ∈ D ∪ sourceOuterBoundary K D,
      ∫⁻ ω, ENat.toENNReal (sourcePathFirstHit (sourceOuterBoundary K D) ω)
        ∂homogeneousMarkovPathMeasure K hrow x < ⊤)
    (g : D → ℝ) (x : D) :
    let Ξ := fun ω : ℕ → E => ∑ k ∈ Finset.Ico 1 (sourceDirichletHitIndex (sourceOuterBoundary K D) ω),
      sourceDirichletExtend D g (ω k)
    (∫ ω, exam2425ForcingSum (sourceOuterBoundary K D) D g ω ∂homogeneousMarkovPathMeasure K hrow x) =
      g x + ∑ y ∈ (hD.union hB).toFinset, ∫ ω, Ξ ω * (if ω 1 = y then 1 else 0)
        ∂homogeneousMarkovPathMeasure K hrow x ∧
    ∀ y ∈ (hD.union hB).toFinset, (∫ ω, Ξ ω * (if ω 1 = y then 1 else 0)
        ∂homogeneousMarkovPathMeasure K hrow x) =
      (∫ ω, exam2425ForcingSum (sourceOuterBoundary K D) D g ω
        ∂homogeneousMarkovPathMeasure K hrow y) * (K x y).toReal := by
  intro Ξ
  have hxB : x.val ∉ sourceOuterBoundary K D := fun hb => hb.1 x.prop
  have hxA : x.val ∈ D ∪ sourceOuterBoundary K D := Or.inl x.prop
  let P := homogeneousMarkovPathMeasure K hrow x.val
  have hint (y : E) (hy : y ∈ D ∪ sourceOuterBoundary K D) :=
    exam2425_forcingSum_integrable (homogeneousMarkovPathMeasure K hrow y) _ D hB hD g (hτ y hy)
  have hgood : ∀ᵐ ω ∂P, ω 0 = x.val ∧ sourcePathFirstHit (sourceOuterBoundary K D) ω ≠ ⊤ :=
    (sourceMarkovProcess_initial_point_ae (absorptionSourceProcess K hrow x) x rfl).and
      (exam2425_firstHit_finite_ae P _ (hτ x hxA))
  have hfs : exam2425ForcingSum (sourceOuterBoundary K D) D g =ᵐ[P]
      fun ω => g x + exam2425ForcingSum (sourceOuterBoundary K D) D g (fun i => ω (i+1)) := by
    filter_upwards [hgood] with ω hω
    rw [exam2425_forcingSum_shift _ D g ω (hω.1 ▸ hxB) hω.2, hω.1]
    simp [sourceDirichletExtend, x.prop]
  have hΞ : Ξ =ᵐ[P] fun ω => exam2425ForcingSum (sourceOuterBoundary K D) D g (fun i => ω (i+1)) := by
    filter_upwards [hgood] with ω hω
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hω.2
    have hm := (sourcePathFirstHit_eq_coe_iff _ ω t).mp ht.symm
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := by
      rcases t with _ | s
      · exact (hxB (hω.1 ▸ hm.1)).elim
      · exact ⟨s, rfl⟩
    have hs : sourcePathFirstHit (sourceOuterBoundary K D) (fun n => ω (n+1)) = (s : WithTop ℕ) := by
      apply (sourcePathFirstHit_eq_coe_iff _ _ s).mpr
      exact ⟨hm.1, fun k hk => hm.2 (k+1) (by omega)⟩
    simp only [Ξ, exam2425ForcingSum]
    rw [exam2425_hitIndex_of_firstHit _ ω (s+1) ht.symm, exam2425_hitIndex_of_firstHit _ _ s hs,
      Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel]
    exact Finset.sum_congr rfl fun k _ => by rw [Nat.add_comm]
  have hsh : Integrable (fun ω => exam2425ForcingSum (sourceOuterBoundary K D) D g (fun i => ω (i+1))) P := by
    refine ((hint x hxA).sub (integrable_const (g x))).congr ?_
    filter_upwards [hfs] with ω hω
    simp only [Pi.sub_apply]
    rw [hω]
    ring
  obtain ⟨h1, h2⟩ := exam2425_firstStep_atoms_congr K hrow x _ Ξ
    (measurable_exam2425ForcingSum _ D g) (hD.union hB).toFinset
    (fun y hy => sourceOuterBoundary_row_support K D x x.prop y (by simpa using hy))
    (fun y hy => hint y (by simpa using hy)) hsh hΞ
  refine ⟨?_, fun y hy => (h1 y hy).trans (mul_comm _ _)⟩
  have hint2 : Integrable Ξ P := hsh.congr hΞ.symm
  have hfs2 : exam2425ForcingSum (sourceOuterBoundary K D) D g =ᵐ[P] fun ω => g x + Ξ ω := by
    filter_upwards [hfs, hΞ] with ω h1 h2
    rw [h1, h2]
  change (∫ ω, exam2425ForcingSum (sourceOuterBoundary K D) D g ω ∂P) = _
  rw [integral_congr_ae hfs2, integral_add (integrable_const _) hint2, h2]
  simp

omit [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E] in
/-- The exercise's outer boundary `∂D = {y ∉ D : ∃ x ∈ D, P(x,y) > 0}`. -/
theorem source_exam2425_dirichlet_outer_boundary (K : E → E → ℝ≥0∞) (D : Set E) (y : E) :
    y ∈ sourceOuterBoundary K D ↔ y ∉ D ∧ ∃ x ∈ D, 0 < K x y := Iff.rfl

/-- Standing hypothesis: `E^x(τ) < ∞` for `x ∈ D̄` gives `τ < ∞` almost surely. -/
theorem source_exam2425_dirichlet_exit_finite (K : E → E → ℝ≥0∞)
    (hrow : ∀ x, ∑' y, K x y = 1) (D : Set E)
    (hτ : ∀ x ∈ D ∪ sourceOuterBoundary K D,
      ∫⁻ ω, ENat.toENNReal (sourcePathFirstHit (sourceOuterBoundary K D) ω)
        ∂homogeneousMarkovPathMeasure K hrow x < ⊤) :
    ∀ x ∈ D ∪ sourceOuterBoundary K D, ∀ᵐ ω ∂homogeneousMarkovPathMeasure K hrow x,
      sourcePathFirstHit (sourceOuterBoundary K D) ω < ⊤ := fun x hx => by
  filter_upwards [exam2425_firstHit_finite_ae _ _ (hτ x hx)] with ω hω
  exact lt_top_iff_ne_top.mpr hω

/-- Solution, question 1, first sentence: the payoff bound
`|h(X_τ) - ∑_{k<τ} g(X_k)| ≤ ‖h‖_∞ + ‖g‖_∞ τ` (on hit paths) and integrability. -/
theorem source_exam2425_dirichlet_well_defined (K : E → E → ℝ≥0∞)
    (hrow : ∀ x, ∑' y, K x y = 1) (D : Set E) (hD : D.Finite)
    (hB : (sourceOuterBoundary K D).Finite)
    (hτ : ∀ x ∈ D ∪ sourceOuterBoundary K D,
      ∫⁻ ω, ENat.toENNReal (sourcePathFirstHit (sourceOuterBoundary K D) ω)
        ∂homogeneousMarkovPathMeasure K hrow x < ⊤)
    (h : sourceOuterBoundary K D → ℝ) (g : D → ℝ) :
    (∃ Ch Cg : ℝ, 0 ≤ Ch ∧ 0 ≤ Cg ∧ (∀ y, ‖h y‖ ≤ Ch) ∧ (∀ y, ‖g y‖ ≤ Cg) ∧
      ∀ ω (t : ℕ), sourcePathFirstHit (sourceOuterBoundary K D) ω = (t : WithTop ℕ) →
        ‖exam2425ForcedPayoff (sourceOuterBoundary K D) D h g ω‖ ≤ Ch + Cg * t) ∧
    ∀ x ∈ D ∪ sourceOuterBoundary K D, Integrable
      (exam2425ForcedPayoff (sourceOuterBoundary K D) D h g) (homogeneousMarkovPathMeasure K hrow x) := by
  refine ⟨?_, (source_exam2425_dirichlet_forced_existence K hrow D hD hB hτ h g).1⟩
  obtain ⟨Ch, hCh, hh⟩ := sourceDirichletExtend_bounded _ hB h
  obtain ⟨Cg, hCg, hg⟩ := sourceDirichletExtend_bounded D hD g
  refine ⟨Ch, Cg, hCh, hCg, fun y => ?_, fun y => ?_, fun ω t ht => ?_⟩
  · simpa [sourceDirichletExtend, y.prop] using hh y
  · simpa [sourceDirichletExtend, y.prop] using hg y
  · rw [exam2425ForcedPayoff_of_firstHit _ D h g ω t ht]
    calc _ ≤ ‖sourceDirichletExtend _ h (ω t)‖ +
          ‖∑ k ∈ Finset.range t, sourceDirichletExtend D g (ω k)‖ := by
          have : h ⟨ω t, ((sourcePathFirstHit_eq_coe_iff _ ω t).mp ht).1⟩ =
              sourceDirichletExtend _ h (ω t) := by
            simp [sourceDirichletExtend, ((sourcePathFirstHit_eq_coe_iff _ ω t).mp ht).1]
          rw [this]; exact norm_sub_le _ _
      _ ≤ Ch + ∑ _k ∈ Finset.range t, Cg :=
          add_le_add (hh _) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hg _))
      _ = Ch + Cg * t := by simp [mul_comm]

/-- Solution, question 1, conclusion: `f(x) = -g(x) + (P f)(x)` for `x ∈ D`. -/
theorem source_exam2425_dirichlet_interior_equation (K : E → E → ℝ≥0∞)
    (hrow : ∀ x, ∑' y, K x y = 1) (D : Set E) (hD : D.Finite)
    (hB : (sourceOuterBoundary K D).Finite)
    (hτ : ∀ x ∈ D ∪ sourceOuterBoundary K D,
      ∫⁻ ω, ENat.toENNReal (sourcePathFirstHit (sourceOuterBoundary K D) ω)
        ∂homogeneousMarkovPathMeasure K hrow x < ⊤)
    (h : sourceOuterBoundary K D → ℝ) (g : D → ℝ) (x : D) :
    exam2425ForcedSolution K hrow D h g x = -g x +
      ∑ y ∈ (hD.union hB).toFinset, (K x y).toReal * exam2425ForcedSolution K hrow D h g y := by
  have := (source_exam2425_dirichlet_forced_existence K hrow D hD hB hτ h g).2.2 x
  linarith

/-- The exercise's `f`, computed on any original realisation `S` of the chain
started at `x` (same kernel), on its own probability space. -/
theorem source_exam2425_dirichlet_original_space {Ω : Type*} [MeasurableSpace Ω]
    (S : SourceMarkovProcess Ω E) (K : E → E → ℝ≥0∞) (hrow : ∀ x, ∑' y, K x y = 1)
    (D : Set E) (h : sourceOuterBoundary K D → ℝ) (g : D → ℝ) (x : E)
    (hν : S.initialLaw = constructCmPointInitialLaw x) (hK : S.transition = K) :
    exam2425ForcedSolution K hrow D h g x =
      ∫ ω, exam2425ForcedPayoff (sourceOuterBoundary K D) D h g (S.trajectory ω) ∂S.measure ∧
    (∫⁻ ω, ENat.toENNReal (sourcePathFirstHit (sourceOuterBoundary K D) ω)
        ∂homogeneousMarkovPathMeasure K hrow x) =
      ∫⁻ ω, ENat.toENNReal (sourcePathFirstHit (sourceOuterBoundary K D) (S.trajectory ω)) ∂S.measure := by
  have hlaw := sourceMarkovProcess_map_eq_homogeneousMarkovPathMeasure S K hrow x hν hK
  constructor
  · unfold exam2425ForcedSolution
    rw [← hlaw, integral_map S.measurable_trajectory.aemeasurable
      (measurable_exam2425ForcedPayoff _ D h g).aestronglyMeasurable]
  · rw [← hlaw, lintegral_map (measurable_sourcePathFirstHit_value _ (Set.to_countable _).measurableSet)
      S.measurable_trajectory]

/-- Solution, question 2: the difference of the solution of question 1 and any
other solution solves the homogeneous Dirichlet problem (zero data). -/
theorem source_exam2425_dirichlet_difference_homogeneous (K : E → E → ℝ≥0∞)
    (hrow : ∀ x, ∑' y, K x y = 1) (D : Set E) (hD : D.Finite)
    (hB : (sourceOuterBoundary K D).Finite)
    (hτ : ∀ x ∈ D ∪ sourceOuterBoundary K D,
      ∫⁻ ω, ENat.toENNReal (sourcePathFirstHit (sourceOuterBoundary K D) ω)
        ∂homogeneousMarkovPathMeasure K hrow x < ⊤)
    (h : sourceOuterBoundary K D → ℝ) (g : D → ℝ) (q : E → ℝ)
    (hqB : ∀ y : sourceOuterBoundary K D, q y = h y)
    (hqD : ∀ x : D, (∑ y ∈ (hD.union hB).toFinset, (K x y).toReal * q y) - q x = g x) :
    sourceDirichletSolution K D 0
      (fun a : ↥(D ∪ sourceOuterBoundary K D) => exam2425ForcedSolution K hrow D h g a - q a) ∧
    ∀ x ∈ D ∪ sourceOuterBoundary K D, exam2425ForcedSolution K hrow D h g x - q x = 0 := by
  obtain ⟨_, hfB, hfD⟩ := source_exam2425_dirichlet_forced_existence K hrow D hD hB hτ h g
  set f := exam2425ForcedSolution K hrow D h g
  have hext (y : E) (hy : y ∈ D ∪ sourceOuterBoundary K D) :
      sourceDirichletExtend (D ∪ sourceOuterBoundary K D)
        (fun a : ↥(D ∪ sourceOuterBoundary K D) => f a - q a) y = f y - q y := by
    simp [sourceDirichletExtend, hy]
  refine ⟨⟨fun y => ?_, fun x hx => ?_⟩, fun x hx => ?_⟩
  · change f y - q y = 0
    rw [hfB y, hqB y, sub_self]
  · rw [exam2425_generator_iff K hrow D hD hB _ x hx]
    have h1 := hfD ⟨x, hx⟩
    have h2 := hqD ⟨x, hx⟩
    simp only at h1 h2
    have hs : (∑ y ∈ (hD.union hB).toFinset, (K x y).toReal *
          sourceDirichletExtend (D ∪ sourceOuterBoundary K D)
            (fun a : ↥(D ∪ sourceOuterBoundary K D) => f a - q a) y) =
        (∑ y ∈ (hD.union hB).toFinset, (K x y).toReal * f y) -
          ∑ y ∈ (hD.union hB).toFinset, (K x y).toReal * q y := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y hy => by rw [hext y (by simpa using hy)]; ring
    rw [hs]
    change _ = f x - q x
    linarith
  · have := source_exam2425_dirichlet_forced_uniqueness K hrow D hD hB hτ h g q hqB hqD x hx
    rw [this]; ring

/-- Solution, question 2 (maximum principle), FALSE as literally written:
"`f̃` ne peut atteindre son maximum que sur `∂D`". Under the exercise's
hypotheses with `D ≠ ∅`, the zero function solves the problem with `h = 0`,
`g = 0` and attains its maximum at an interior point. -/
theorem source_exam2425_dirichlet_max_only_boundary_counterexample (K : E → E → ℝ≥0∞)
    (hrow : ∀ x, ∑' y, K x y = 1) (D : Set E) (hD : D.Finite) (hDn : D.Nonempty)
    (hB : (sourceOuterBoundary K D).Finite)
    (hτ : ∀ x ∈ D ∪ sourceOuterBoundary K D,
      ∫⁻ ω, ENat.toENNReal (sourcePathFirstHit (sourceOuterBoundary K D) ω)
        ∂homogeneousMarkovPathMeasure K hrow x < ⊤) :
    sourceDirichletSolution K D 0 (0 : ↥(D ∪ sourceOuterBoundary K D) → ℝ) ∧
      ∃ x : ↥(D ∪ sourceOuterBoundary K D), x.val ∈ D ∧
        ∀ y, (0 : ↥(D ∪ sourceOuterBoundary K D) → ℝ) y ≤ (0 : ↥(D ∪ sourceOuterBoundary K D) → ℝ) x := by
  have hexit : ∀ x ∈ D, ∀ᵐ ω ∂homogeneousMarkovPathMeasure K hrow x,
      sourcePathFirstHit (sourceOuterBoundary K D) ω < ⊤ := fun x hx =>
    source_exam2425_dirichlet_exit_finite K hrow D hτ x (Or.inl hx)
  obtain ⟨z, hz⟩ := hDn
  exact ⟨(dirichlet_maximum_principle_uniqueness K hrow D hD ⟨z, hz⟩ hB hexit).1,
    ⟨z, Or.inl hz⟩, hz, fun _ => le_rfl⟩

/-- Corrected maximum principle (solution of question 2): every solution with
zero data attains its extrema on the finite closure, a maximiser can be taken on
`∂D`, and the solution vanishes identically. -/
theorem source_exam2425_dirichlet_max_on_boundary (K : E → E → ℝ≥0∞)
    (hrow : ∀ x, ∑' y, K x y = 1) (D : Set E) (hD : D.Finite) (hDn : D.Nonempty)
    (hB : (sourceOuterBoundary K D).Finite) (hBn : (sourceOuterBoundary K D).Nonempty)
    (hτ : ∀ x ∈ D ∪ sourceOuterBoundary K D,
      ∫⁻ ω, ENat.toENNReal (sourcePathFirstHit (sourceOuterBoundary K D) ω)
        ∂homogeneousMarkovPathMeasure K hrow x < ⊤)
    (u : ↥(D ∪ sourceOuterBoundary K D) → ℝ) (hu : sourceDirichletSolution K D 0 u) :
    (∃ a b : ↥(D ∪ sourceOuterBoundary K D), ∀ y, u a ≤ u y ∧ u y ≤ u b) ∧
    (∃ b : ↥(D ∪ sourceOuterBoundary K D), b.val ∈ sourceOuterBoundary K D ∧ ∀ y, u y ≤ u b) ∧
    u = 0 := by
  have hexit : ∀ x ∈ D, ∀ᵐ ω ∂homogeneousMarkovPathMeasure K hrow x,
      sourcePathFirstHit (sourceOuterBoundary K D) ω < ⊤ := fun x hx =>
    source_exam2425_dirichlet_exit_finite K hrow D hτ x (Or.inl hx)
  obtain ⟨_, a, b, hab, -, -, -, -, hz⟩ :=
    (dirichlet_maximum_principle_uniqueness K hrow D hD hDn hB hexit).2.2 u hu
  obtain ⟨c, hc⟩ := hBn
  refine ⟨⟨a, b, hab⟩, ⟨⟨c, Or.inr hc⟩, hc, fun y => by simp [hz]⟩, hz⟩

/-- Solution, question 2 (maximum principle display), with `P^n` the killed
kernel on `D`: for a solution `u` with zero data and `x ∈ D`,
`u(x) = ∑_{y ∈ D̄} P(x,y) u(y) = ∑_{y ∈ D} P(x,y) u(y) = ∑_{y∈D} Q^n(x,y) u(y)
≤ M · P_x(n < τ)` for every upper bound `M`, and `P_x(n<τ) = ∑_{y∈D} Q^n(x,y)`. -/
theorem source_exam2425_dirichlet_killed_display (K : E → E → ℝ≥0∞)
    (hrow : ∀ x, ∑' y, K x y = 1) (D : Set E) (hD : D.Finite)
    (hB : (sourceOuterBoundary K D).Finite)
    (hτ : ∀ x ∈ D ∪ sourceOuterBoundary K D,
      ∫⁻ ω, ENat.toENNReal (sourcePathFirstHit (sourceOuterBoundary K D) ω)
        ∂homogeneousMarkovPathMeasure K hrow x < ⊤)
    (u : ↥(D ∪ sourceOuterBoundary K D) → ℝ) (hu : sourceDirichletSolution K D 0 u) :
    letI : Fintype D := hD.fintype
    letI : DecidableEq D := Classical.decEq _
    let Q : Matrix D D ℝ := fun x y => (K x y).toReal
    let v := fun x : D => u ⟨x, Or.inl x.prop⟩
    let ue := sourceDirichletExtend (D ∪ sourceOuterBoundary K D) u
    let p := fun (n : ℕ) (x : D) => ((homogeneousMarkovPathMeasure K hrow x.val)
      {ω | (n : WithTop ℕ) < sourcePathFirstHit (sourceOuterBoundary K D) ω}).toReal
    (∀ x : D, v x = ∑ y ∈ (hD.union hB).toFinset, (K x y).toReal * ue y ∧
      ∑ y ∈ (hD.union hB).toFinset, (K x y).toReal * ue y =
        ∑ y ∈ hD.toFinset, (K x y).toReal * ue y) ∧
    (∀ n, (Q^n).mulVec v = v) ∧
    (∀ M : ℝ, (∀ y, u y ≤ M) → ∀ (n : ℕ) (x : D), ((Q^n).mulVec v) x ≤ M * p n x) ∧
    (∀ (n : ℕ) (x : D), ((Q^n).mulVec (fun _ => 1)) x = p n x) := by
  have hexit : ∀ x ∈ D, ∀ᵐ ω ∂homogeneousMarkovPathMeasure K hrow x,
      sourcePathFirstHit (sourceOuterBoundary K D) ω < ⊤ := fun x hx =>
    source_exam2425_dirichlet_exit_finite K hrow D hτ x (Or.inl hx)
  have hest := dirichlet_killed_maximum_estimate K hrow D hD hB hexit u hu
  have hsurv := dirichlet_killed_power_survival K hrow D hD
  refine ⟨fun x => ⟨?_, ?_⟩, hest.1, fun M hM n x => (hest.2.1 M hM x).1 n, hsurv⟩
  · have hi := hu.2 x x.prop
    rw [exam2425_generator_iff K hrow D hD hB u x x.prop] at hi
    exact hi.symm
  · symm
    apply Finset.sum_subset
    · intro y hy; simp only [Set.Finite.mem_toFinset] at hy ⊢; exact Or.inl hy
    · intro y hy hyD
      simp only [Set.Finite.mem_toFinset] at hy hyD
      have hyB : y ∈ sourceOuterBoundary K D := hy.resolve_left hyD
      have := hu.1 ⟨y, hyB⟩
      simp only [sourceDirichletExtend, hy, dite_true]
      rw [this]; simp

/-- The printed eventual positivity `P^n(x,∂D) > 0` for all large `n` is FALSE
under the exercise's hypotheses (finite mean exit time included): alternating
two-state chain, `D = {0}`, `∂D = {1}`. -/
theorem source_exam2425_dirichlet_eventual_positivity_counterexample :
    let K := fun x y : Bool => if y = !x then (1 : ℝ≥0∞) else 0
    let D : Set Bool := {false}
    let B := sourceOuterBoundary K D
    ∃ hK : ∀ x, ∑' y, K x y = 1,
      B = {true} ∧ D.Finite ∧ D.Nonempty ∧ B.Finite ∧ B.Nonempty ∧
      (∀ x ∈ D ∪ B, ∫⁻ ω, ENat.toENNReal (sourcePathFirstHit B ω)
        ∂homogeneousMarkovPathMeasure K hK x < ⊤) ∧
      ¬ (∀ᶠ n : ℕ in Filter.atTop, 0 < countableKernelPower K n false true) := by
  intro K D B
  obtain ⟨row, hb, -, hit, -, hnot⟩ := archived_dirichlet_eventual_boundary_counterexample
  have hb' : B = {true} := hb
  refine ⟨row, hb, Set.finite_singleton _, Set.singleton_nonempty _, by rw [hb']; exact Set.finite_singleton _,
    by rw [hb']; exact Set.singleton_nonempty _, ?_, hnot⟩
  intro x _
  cases x with
  | false =>
    rw [lintegral_congr_ae (hit.mono fun ω hω => by
      change ENat.toENNReal (sourcePathFirstHit B ω) = (fun _ => (1 : ℝ≥0∞)) ω
      rw [hω]; change ENat.toENNReal ((1:ℕ) : ℕ∞) = 1; rw [ENat.toENNReal_coe]; simp)]
    simp
  | true =>
    have h0 : ∀ᵐ ω ∂homogeneousMarkovPathMeasure K row true, sourcePathFirstHit B ω = ((0:ℕ) : WithTop ℕ) := by
      filter_upwards [sourceMarkovProcess_initial_point_ae (absorptionSourceProcess K row true) true rfl]
        with ω hω
      change ω 0 = true at hω
      exact (sourcePathFirstHit_eq_coe_iff _ ω 0).mpr ⟨by rw [hb', hω]; rfl, by omega⟩
    rw [lintegral_congr_ae (h0.mono fun ω hω => by
      change ENat.toENNReal (sourcePathFirstHit B ω) = (fun _ => (0 : ℝ≥0∞)) ω
      rw [hω]; change ENat.toENNReal ((0:ℕ) : ℕ∞) = 0; rw [ENat.toENNReal_coe]; simp)]
    simp

/-- Corrected companion: from `x ∈ D` the boundary is charged at some time, the
killed mass `P_x(n < τ) = ∑_{y∈D} Q^n(x,y)` is eventually `< 1` (it tends to `0`),
and `M ≤ M q` with `q < 1` is contradictory only when `M > 0`. -/
theorem source_exam2425_dirichlet_boundary_reached_corrected (K : E → E → ℝ≥0∞)
    (hrow : ∀ x, ∑' y, K x y = 1) (D : Set E) (hD : D.Finite)
    (hB : (sourceOuterBoundary K D).Finite)
    (hτ : ∀ x ∈ D ∪ sourceOuterBoundary K D,
      ∫⁻ ω, ENat.toENNReal (sourcePathFirstHit (sourceOuterBoundary K D) ω)
        ∂homogeneousMarkovPathMeasure K hrow x < ⊤) (x : D) :
    (∃ n, ∃ y ∈ sourceOuterBoundary K D, 0 < countableKernelPower K n x y) ∧
    (∀ᶠ n : ℕ in Filter.atTop, ((homogeneousMarkovPathMeasure K hrow x.val)
      {ω | (n : WithTop ℕ) < sourcePathFirstHit (sourceOuterBoundary K D) ω}).toReal < 1) ∧
    (∀ M q : ℝ, 0 < M → q < 1 → ¬ M ≤ M * q) := by
  have hexit : ∀ x ∈ D, ∀ᵐ ω ∂homogeneousMarkovPathMeasure K hrow x,
      sourcePathFirstHit (sourceOuterBoundary K D) ω < ⊤ := fun x hx =>
    source_exam2425_dirichlet_exit_finite K hrow D hτ x (Or.inl hx)
  obtain ⟨h1, h2, -⟩ := archived_dirichlet_some_boundary_occupancy K hrow x.val _ (hexit x x.prop)
  have hsol : sourceDirichletSolution K D 0 (0 : ↥(D ∪ sourceOuterBoundary K D) → ℝ) := by
    obtain ⟨z, hz⟩ : D.Nonempty := ⟨x, x.prop⟩
    exact (dirichlet_maximum_principle_uniqueness K hrow D hD ⟨z, hz⟩ hB hexit).1
  have hlim := ((dirichlet_killed_maximum_estimate K hrow D hD hB hexit 0 hsol).2.1 1
    (fun _ => zero_le_one) x).2.1
  simp only [one_mul] at hlim
  exact ⟨h1, hlim.eventually (gt_mem_nhds zero_lt_one), h2⟩

/-- Solution, question 2 (martingale method), on any original realisation `S`
of the chain started at `x ∈ D`: for a solution `ũ` with zero data, extended by
`0` off `D̄` (hence bounded), `M_n = ũ(X_n) - ∑_{k<n} Lũ(X_k)` is a martingale;
`X_k ∈ D` for `k < τ`; the stopped process `M_{n∧τ}` is `ũ(X_{n∧τ})`; by Doob's
stopping theorem `E(M_0) = ũ(x) = E(M_τ)`, and `M_τ = ũ(X_τ) = 0`, so `ũ(x) = 0`. -/
theorem source_exam2425_dirichlet_martingale_method {Ω : Type*} [MeasurableSpace Ω]
    [DecidableEq E] (S : SourceMarkovProcess Ω E) (D : Set E) (hD : D.Finite)
    (hB : (sourceOuterBoundary S.transition D).Finite) (x : E) (hx : x ∈ D)
    (hν : S.initialLaw = constructCmPointInitialLaw x)
    (hfin : ∀ᵐ ω ∂S.measure, sourcePathFirstHit (sourceOuterBoundary S.transition D) (S.trajectory ω) ≠ ⊤)
    (u : ↥(D ∪ sourceOuterBoundary S.transition D) → ℝ)
    (hu : sourceDirichletSolution S.transition D 0 u) :
    let ue := sourceDirichletExtend (D ∪ sourceOuterBoundary S.transition D) u
    let X := fun (n : ℕ) ω => S.trajectory ω n
    let M := fun (n : ℕ) ω => ue (X n ω) -
      ∑ k ∈ Finset.range n, (sourceMarkovTransitionAverage S ue (X k ω) - ue (X k ω))
    let T := fun ω => sourcePathFirstHit (sourceOuterBoundary S.transition D) (S.trajectory ω)
    (∃ C, ∀ y, ‖ue y‖ ≤ C) ∧
    Martingale M (sourceMarkovProcessFiltration S) S.measure ∧
    (∀ᵐ ω ∂S.measure, ∀ k : ℕ, (k : WithTop ℕ) < T ω → X k ω ∈ D) ∧
    (∀ n, stoppedProcess M T n =ᵐ[S.measure] stoppedProcess (fun n ω => ue (X n ω)) T n) ∧
    (∫ ω, M 0 ω ∂S.measure) = u ⟨x, Or.inl hx⟩ ∧
    stoppedValue M T =ᵐ[S.measure] stoppedValue (fun n ω => ue (X n ω)) T ∧
    stoppedValue (fun n ω => ue (X n ω)) T =ᵐ[S.measure] 0 ∧
    (∫ ω, stoppedValue (fun n ω => ue (X n ω)) T ω ∂S.measure) = u ⟨x, Or.inl hx⟩ ∧
    u ⟨x, Or.inl hx⟩ = 0 := by
  intro ue X M T
  let := S.probability
  obtain ⟨C, hC, hb⟩ := sourceDirichletExtend_bounded (D ∪ (sourceOuterBoundary S.transition D)) (hD.union hB) u
  have hxA : x ∈ D ∪ (sourceOuterBoundary S.transition D) := Or.inl hx
  have hh : ∀ y ∈ D, sourceMarkovTransitionAverage S ue y = ue y := by
    intro y hy
    change (∫ z, ue z ∂transitionRowMeasure S.transition y) = ue y
    rw [hu.2 y hy]
    simp [ue, sourceDirichletExtend, hy]
  have hi := sourceMarkovProcess_bounded_marginal_integrable S ue C hb
  have hgen := markovGenerator_full_source_theorem S ue hi
  have hM0 : Integrable (fun ω => ue (X 0 ω)) S.measure :=
    (integrable_const C).mono'
      ((measurable_of_countable ue).comp (sourceMarkovProcess_coordinate_measurable S 0)).aestronglyMeasurable
      (ae_of_all _ fun ω => hb _)
  have hMeq : M = fun n ω => markovGeneratorCompensated X ue (sourceMarkovTransitionAverage S ue) n ω +
      ue (X 0 ω) := by
    funext n ω
    simp only [M, markovGeneratorCompensated, markovGenerator, Pi.sub_apply]
    ring
  have hmart : Martingale M (sourceMarkovProcessFiltration S) S.measure := by
    rw [hMeq]
    refine hgen.1.add (martingale_const_fun _ _ ?_ hM0)
    exact ((measurable_of_countable ue).comp (sourceMarkovProcess_coordinate_adapted S 0)).stronglyMeasurable
  have hbefore := sourceMarkovProcess_before_outerBoundary_ae S D x hxA hν
  have hcancel := sourceStoppedGenerator_cancel_ae S.measure X ue (sourceMarkovTransitionAverage S ue) T
    (sourceMarkovProcess_harmonic_before_exit_ae S D x hxA hν ue _ hh)
  have hinit := sourceMarkovProcess_initial_point_ae S x hν
  have hexp := sourceMarkovProcess_bounded_harmonic_exit_expectation S D x hxA hν ue C hb hh hfin
  have hux : ue x = u ⟨x, Or.inl hx⟩ := by simp [ue, sourceDirichletExtend, hxA]
  -- stopped value of `M` and of `ũ(X)`
  have hsv : stoppedValue M T =ᵐ[S.measure] stoppedValue (fun n ω => ue (X n ω)) T := by
    filter_upwards [hbefore, hfin] with ω hω hf
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hf
    simp only [stoppedValue, T] at ht ⊢
    rw [← ht]
    change ue (X t ω) - ∑ k ∈ Finset.range t,
      (sourceMarkovTransitionAverage S ue (X k ω) - ue (X k ω)) = ue (X t ω)
    have : ∑ k ∈ Finset.range t, (sourceMarkovTransitionAverage S ue (X k ω) - ue (X k ω)) = 0 :=
      Finset.sum_eq_zero fun k hk => by
        rw [hh _ (hω k (by rw [← ht]; exact WithTop.coe_lt_coe.mpr (Finset.mem_range.mp hk))), sub_self]
    rw [this, sub_zero]
  have hzero : stoppedValue (fun n ω => ue (X n ω)) T =ᵐ[S.measure] 0 := by
    filter_upwards [hfin] with ω hf
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hf
    have hm := (sourcePathFirstHit_eq_coe_iff _ _ t).mp ht.symm
    simp only [stoppedValue, T] at ht ⊢
    rw [← ht]
    change ue (X t ω) = 0
    have hA : S.trajectory ω t ∈ D ∪ (sourceOuterBoundary S.transition D) := Or.inr hm.1
    simp only [X, ue, sourceDirichletExtend, hA, dite_true]
    exact hu.1 ⟨_, hm.1⟩
  have hval : u ⟨x, Or.inl hx⟩ = 0 := by
    rw [← hux, ← hexp.2, integral_congr_ae hzero]
    simp
  refine ⟨⟨C, hb⟩, hmart, hbefore, fun n => ?_, ?_, hsv, hzero, hexp.2.trans hux, hval⟩
  · filter_upwards [hcancel n, hinit] with ω hω h0
    have hsp : stoppedProcess M T n ω =
        stoppedProcess (markovGeneratorCompensated X ue (sourceMarkovTransitionAverage S ue)) T n ω +
          ue (X 0 ω) := by
      rw [hMeq]; rfl
    rw [hsp, hω]
    ring
  · have he : (fun ω => M 0 ω) =ᵐ[S.measure] fun _ => u ⟨x, Or.inl hx⟩ := by
      filter_upwards [hinit] with ω hω
      simp only [M, Finset.range_zero, Finset.sum_empty, sub_zero, X, hω, hux]
    rw [integral_congr_ae he]
    simp

end ProSto.Markov
