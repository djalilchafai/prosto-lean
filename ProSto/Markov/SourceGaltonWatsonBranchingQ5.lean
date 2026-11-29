import ProSto.Markov.SourceGaltonWatsonExamples
import ProSto.Markov.SourceDynkinFiberCriterion
import ProSto.Markov.IndependentProductSourceProcess
import ProSto.Markov.SourceMarkovProcessCharacterization
import ProSto.Markov.ConstructCmPrefixToFiniteCoordinateMarginal
import ProSto.Markov.ConstructCmFiniteDimensionalLawExt
import ProSto.Markov.SourceGaltonWatsonExtinction
import ProSto.Markov.FiniteSetTraceStoppedHistory

/-! Galton–Watson process, `ch-markov.tex` lines 4439–4495 (round q5):
the branching property (conditionally on `Z_0 = z`, `Z` has the law of the sum
of `z` i.i.d. copies started at `1`), the genealogical-tree representation of
the population issued from `Z_0 = 1` (depth, width, size), and the aggregate
construction statement. -/

open MeasureTheory ProbabilityTheory Filter Set ProSto.Conditioning
open scoped ENNReal Topology ProbabilityTheory
noncomputable section
namespace ProSto.Markov

section Branching

variable (μ : Measure ℕ) [IsProbabilityMeasure μ]

instance galtonWatsonConvPow_isProbability (z : ℕ) : IsProbabilityMeasure (galtonWatsonConvPow μ z) := by
  induction z with
  | zero => simp only [galtonWatsonConvPow]; infer_instance
  | succ z ih => simp only [galtonWatsonConvPow]; infer_instance

/-- The Galton–Watson kernel `P(z,·) = P^{*z}`. -/
def galtonWatsonKernel (z y : ℕ) : ℝ≥0∞ := galtonWatsonConvPow μ z {y}

theorem galtonWatsonKernel_row_sum (z : ℕ) : ∑' y, galtonWatsonKernel μ z y = 1 :=
  probabilityMeasure_atom_sum _ inferInstance

theorem galtonWatsonConvPow_add (a b : ℕ) :
    galtonWatsonConvPow μ (a + b) = galtonWatsonConvPow μ a ∗ galtonWatsonConvPow μ b := by
  induction b with
  | zero => simp [galtonWatsonConvPow, Measure.conv_dirac_zero]
  | succ b ih =>
    rw [← add_assoc]
    change galtonWatsonConvPow μ (a + b) ∗ μ = galtonWatsonConvPow μ a ∗ (galtonWatsonConvPow μ b ∗ μ)
    rw [ih, Measure.conv_assoc]

variable {μ}

private lemma rowMeasure_gw (z : ℕ) :
    transitionRowMeasure (galtonWatsonKernel μ) z = galtonWatsonConvPow μ z := by
  apply Measure.ext_of_singleton; intro y
  rw [source_transitionRowMeasure_singleton]; rfl

private lemma pair_row (x y : ℕ) :
    transitionRowMeasure (independentProductKernel (galtonWatsonKernel μ)) (x, y) =
      (galtonWatsonConvPow μ x).prod (galtonWatsonConvPow μ y) := by
  apply Measure.ext_of_singleton
  rintro ⟨u, v⟩
  rw [source_transitionRowMeasure_singleton, ← Set.singleton_prod_singleton, Measure.prod_prod]
  rfl

private lemma pair_fiber (x y b : ℕ) :
    transitionRowMeasure (independentProductKernel (galtonWatsonKernel μ)) (x, y)
      ((fun p : ℕ × ℕ => p.1 + p.2) ⁻¹' {b}) = galtonWatsonKernel μ (x + y) b := by
  rw [pair_row, galtonWatsonKernel, galtonWatsonConvPow_add, Measure.conv,
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton b)]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Two independent chains with the same kernel on the same space form the
product chain. -/
private theorem indep_pair_chain {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    [Countable E] [DecidableEq E] (A B : SourceMarkovProcess Ω E) (hm : B.measure = A.measure)
    (hK : B.transition = A.transition)
    (hind : IndepFun A.trajectory B.trajectory A.measure) :
    ∃ P : SourceMarkovProcess Ω (E × E), P.measure = A.measure ∧
      P.trajectory = (fun ω n => (A.trajectory ω n, B.trajectory ω n)) ∧
      P.transition = independentProductKernel A.transition ∧
      P.initialLaw = independentProductWeight A.initialLaw B.initialLaw := by
  letI := A.probability
  letI := B.probability
  have hpre (n : ℕ) (a : Fin (n+1) → E) : MeasurableSet {f : ℕ → E | ∀ i : Fin (n+1), f i.val = a i} := by
    have : {f : ℕ → E | ∀ i : Fin (n+1), f i.val = a i} = ⋂ i : Fin (n+1), (fun f : ℕ → E => f i.val) ⁻¹' {a i} := by
      ext f; simp
    rw [this]; exact MeasurableSet.iInter fun i => (measurable_pi_apply _) (measurableSet_singleton _)
  have hpre' (n : ℕ) (a : Fin (n+1) → E) (y : E) :
      MeasurableSet {f : ℕ → E | (∀ i : Fin (n+1), f i.val = a i) ∧ f (n+1) = y} :=
    MeasurableSet.inter (hpre n a) (by exact ((measurable_pi_apply (n+1) : Measurable fun f : ℕ → E => f (n+1)) (measurableSet_singleton y)))
  have hX (n : ℕ) : Measurable (fun ω => (A.trajectory ω n, B.trajectory ω n)) :=
    (sourceMarkovProcess_coordinate_measurable A n).prodMk (sourceMarkovProcess_coordinate_measurable B n)
  have hinter (s t : Set (ℕ → E)) (hs : MeasurableSet s) (ht : MeasurableSet t) :
      A.measure (A.trajectory ⁻¹' s ∩ B.trajectory ⁻¹' t) =
        A.measure (A.trajectory ⁻¹' s) * A.measure (B.trajectory ⁻¹' t) :=
    hind.measure_inter_preimage_eq_mul s t hs ht
  have hhist (n : ℕ) (a : Fin (n+1) → E × E) :
      A.measure {ω | ∀ i : Fin (n+1), (A.trajectory ω i.val, B.trajectory ω i.val) = a i} =
        A.measure {ω | ∀ i : Fin (n+1), A.trajectory ω i.val = (a i).1} *
          B.measure {ω | ∀ i : Fin (n+1), B.trajectory ω i.val = (a i).2} := by
    rw [hm]
    have := hinter _ _ (hpre n (fun i => (a i).1)) (hpre n (fun i => (a i).2))
    simp only [Set.preimage_setOf_eq] at this
    rw [← this]
    congr 1; ext ω; simp [Prod.ext_iff, forall_and]
  refine ⟨sourceMarkovProcess_of_markov_condition (fun n ω => (A.trajectory ω n, B.trajectory ω n)) hX
    A.measure A.probability (independentProductWeight A.initialLaw B.initialLaw)
    (independentProductWeight_sum _ _ A.initialLaw_sum B.initialLaw_sum)
    (independentProductKernel A.transition)
    (independentProductKernel_row_sum A.transition A.transition_row_sum) ?_ ?_, rfl, rfl, rfl, rfl⟩
  · intro u
    have h0 := hhist 0 (fun _ => u)
    have e : {ω | (A.trajectory ω 0, B.trajectory ω 0) = u} =
        {ω | ∀ i : Fin (0+1), (A.trajectory ω i.val, B.trajectory ω i.val) = (fun _ => u) i} := by
      ext ω; simp
    rw [e, h0]
    have e1 : {ω | ∀ i : Fin (0+1), A.trajectory ω i.val = ((fun _ => u) i : E × E).1} =
        {ω | A.trajectory ω 0 = u.1} := by ext ω; simp
    have e2 : {ω | ∀ i : Fin (0+1), B.trajectory ω i.val = ((fun _ => u) i : E × E).2} =
        {ω | B.trajectory ω 0 = u.2} := by ext ω; simp
    rw [e1, e2, A.initial_atom, B.initial_atom]; rfl
  · intro n a y hpos
    have hjoint : A.measure {ω | (∀ i : Fin (n+1), (A.trajectory ω i.val, B.trajectory ω i.val) = a i) ∧
        (A.trajectory ω (n+1), B.trajectory ω (n+1)) = y} =
        A.measure {ω | (∀ i : Fin (n+1), A.trajectory ω i.val = (a i).1) ∧ A.trajectory ω (n+1) = y.1} *
          B.measure {ω | (∀ i : Fin (n+1), B.trajectory ω i.val = (a i).2) ∧ B.trajectory ω (n+1) = y.2} := by
      rw [hm]
      have := hinter _ _ (hpre' n (fun i => (a i).1) y.1) (hpre' n (fun i => (a i).2) y.2)
      simp only [Set.preimage_setOf_eq] at this
      rw [← this]
      congr 1; ext ω; simp [Prod.ext_iff, forall_and]; tauto
    rw [hjoint, sourceMarkovProcess_history_next_joint A, sourceMarkovProcess_history_next_joint B,
      hK, hhist n a]
    have hpos' := hpos
    rw [hhist n a] at hpos'
    rw [show A.transition (a (Fin.last n)).1 y.1 * A.measure {ω | ∀ i : Fin (n+1), A.trajectory ω i.val = (a i).1} *
        (A.transition (a (Fin.last n)).2 y.2 * B.measure {ω | ∀ i : Fin (n+1), B.trajectory ω i.val = (a i).2}) =
        independentProductKernel A.transition (a (Fin.last n)) y *
        (A.measure {ω | ∀ i : Fin (n+1), A.trajectory ω i.val = (a i).1} *
          B.measure {ω | ∀ i : Fin (n+1), B.trajectory ω i.val = (a i).2}) by
      simp only [independentProductKernel]; ring]
    exact ENNReal.mul_div_cancel_right hpos' (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))

/-- Sum of two independent Galton–Watson chains on the same space, started at
`α` and `β`, is a Galton–Watson chain started at `α + β`. -/
private theorem sum_chain (A B : SourceMarkovProcess Ω ℕ) (hm : B.measure = A.measure)
    (hA : A.transition = galtonWatsonKernel μ) (hB : B.transition = galtonWatsonKernel μ)
    (α β : ℕ) (hα : A.initialLaw = constructCmPointInitialLaw α)
    (hβ : B.initialLaw = constructCmPointInitialLaw β)
    (hind : IndepFun A.trajectory B.trajectory A.measure) :
    ∃ T : SourceMarkovProcess Ω ℕ, T.measure = A.measure ∧
      T.trajectory = (fun ω n => A.trajectory ω n + B.trajectory ω n) ∧
      T.initialLaw = constructCmPointInitialLaw (α + β) ∧ T.transition = galtonWatsonKernel μ := by
  classical
  obtain ⟨P, hPm, hPt, hPK, hPi⟩ := indep_pair_chain A B hm (by rw [hA, hB]) hind
  obtain ⟨T, hTm, hTt, hTK⟩ := dynkin_fiber_markov_image P (fun p : ℕ × ℕ => p.1 + p.2) (by
    rintro ⟨x1, x2⟩ ⟨y1, y2⟩ h b
    rw [hPK, hA, pair_fiber, pair_fiber]; simp only at h; rw [h])
  refine ⟨T, hTm.trans hPm, by rw [hTt, hPt], ?_, ?_⟩
  · funext c
    letI := A.probability
    have hG : A.measure {ω | (A.trajectory ω 0, B.trajectory ω 0) = (α, β)} = 1 := by
      have := P.initial_atom (α, β)
      rw [hPm, hPt, hPi, hα, hβ] at this
      simpa [independentProductWeight, constructCmPointInitialLaw] using this
    have hGc : A.measure {ω | (A.trajectory ω 0, B.trajectory ω 0) = (α, β)}ᶜ = 0 := by
      rw [prob_compl_eq_zero_iff (show MeasurableSet {ω | (A.trajectory ω 0, B.trajectory ω 0) = (α, β)} from
        (sourceMarkovProcess_coordinate_measurable A 0).prodMk
        (sourceMarkovProcess_coordinate_measurable B 0) (measurableSet_singleton _))]
      exact hG
    rw [← T.initial_atom, hTm, hPm]
    simp only [hTt, hPt, constructCmPointInitialLaw]
    split_ifs with hc
    · apply le_antisymm prob_le_one
      rw [← hG]
      apply measure_mono
      intro ω hω
      simp only [mem_setOf_eq, Prod.ext_iff] at hω ⊢
      rw [hω.1, hω.2, hc]
    · apply measure_mono_null _ hGc
      intro ω hω h
      simp only [mem_setOf_eq, Prod.ext_iff] at hω h
      exact hc (by rw [← hω, h.1, h.2])
  · funext c y
    have := hTK (c, 0) y
    simp only [add_zero] at this
    rw [this, hPK, hA, pair_fiber, add_zero]

/-- The constant chain `0` (no ancestor). -/
private theorem zero_chain (Q : Measure Ω) [IsProbabilityMeasure Q] :
    ∃ T : SourceMarkovProcess Ω ℕ, T.measure = Q ∧ T.trajectory = (fun _ _ => 0) ∧
      T.initialLaw = constructCmPointInitialLaw 0 ∧ T.transition = galtonWatsonKernel μ := by
  classical
  refine ⟨sourceMarkovProcess_of_markov_condition (fun _ _ => 0) (fun _ => measurable_const) Q
    inferInstance (constructCmPointInitialLaw 0) (constructCmPointInitialLaw_sum 0)
    (galtonWatsonKernel μ) (galtonWatsonKernel_row_sum μ) ?_ ?_, rfl, rfl, rfl, rfl⟩
  · intro c
    by_cases hc : c = 0
    · subst hc; simp [constructCmPointInitialLaw]
    · have : {ω : Ω | (0:ℕ) = c} = ∅ := by ext; simp [Ne.symm hc]
      rw [this]; simp [constructCmPointInitialLaw, hc]
  · intro n a y hpos
    have ha : ∀ i, a i = 0 := by
      intro i; by_contra h
      apply hpos
      have : {ω : Ω | ∀ i : Fin (n+1), (0:ℕ) = a i} = ∅ := by
        ext ω; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_forall]
        exact ⟨i, Ne.symm h⟩
      rw [this, measure_empty]
    have hu : {ω : Ω | ∀ i : Fin (n+1), (0:ℕ) = a i} = univ := by ext; simp [ha]
    rw [hu, ha (Fin.last n)]
    by_cases hy : y = 0
    · subst hy
      have : {ω : Ω | (∀ i : Fin (n+1), (0:ℕ) = a i) ∧ (0:ℕ) = 0} = univ := by ext; simp [ha]
      rw [this, ENNReal.div_self (by simp) (by simp)]
      simp [galtonWatsonKernel, galtonWatsonConvPow]
    · have : {ω : Ω | (∀ i : Fin (n+1), (0:ℕ) = a i) ∧ (0:ℕ) = y} = ∅ := by ext; simp [Ne.symm hy]
      rw [this, measure_empty, ENNReal.zero_div]
      simp [galtonWatsonKernel, galtonWatsonConvPow, Ne.symm hy]

/-- A finite independent family of Galton–Watson chains started at `1` (all
on the same space): their sum is a Galton–Watson chain started at the number
of copies. -/
theorem galtonWatson_sum_of_copies {ι : Type*} (Q : Measure Ω) [IsProbabilityMeasure Q]
    (Y : ι → Ω → ℕ → ℕ)
    (hY : ∀ j, ∃ R : SourceMarkovProcess Ω ℕ, R.measure = Q ∧ R.trajectory = Y j ∧
      R.initialLaw = constructCmPointInitialLaw 1 ∧ R.transition = galtonWatsonKernel μ)
    (hind : iIndepFun Y Q) (s : Finset ι) :
    ∃ T : SourceMarkovProcess Ω ℕ, T.measure = Q ∧
      T.trajectory = (fun ω n => ∑ j ∈ s, Y j ω n) ∧
      T.initialLaw = constructCmPointInitialLaw s.card ∧ T.transition = galtonWatsonKernel μ := by
  classical
  have hmY (j : ι) : Measurable (Y j) := by
    obtain ⟨R, -, hR, -⟩ := hY j; rw [← hR]; exact R.measurable_trajectory
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨T, h1, h2, h3, h4⟩ := zero_chain (μ := μ) Q
    exact ⟨T, h1, by rw [h2]; simp, by simpa using h3, h4⟩
  | insert i s hi ih =>
    obtain ⟨T, hTm, hTt, hTi, hTK⟩ := ih
    obtain ⟨R, hRm, hRt, hRi, hRK⟩ := hY i
    have hI := hind.indepFun_finsetSum_of_notMem hmY hi
    have hsum : (∑ j ∈ s, Y j) = T.trajectory := by
      rw [hTt]; funext ω n; simp [Finset.sum_apply]
    rw [hsum, ← hRt] at hI
    obtain ⟨U, hUm, hUt, hUi, hUK⟩ := sum_chain T R (by rw [hRm, hTm]) hTK hRK s.card 1 hTi hRi
      (by rw [hTm]; exact hI)
    refine ⟨U, hUm.trans hTm, ?_, by rw [hUi, Finset.card_insert_of_notMem hi], hUK⟩
    rw [hUt, hTt, hRt]
    funext ω n
    rw [Finset.sum_insert hi, add_comm]

/-- Lines 4478–4480: conditionally on `{Z_0 = z}`, the Galton–Watson chain
`(Z_n)_{n ≥ 0}` (any chain with kernel `P(z,·) = P^{*z}`, on any probability
space) has the law of the sum of `z` i.i.d. copies started at `1`: for every
independent family `(Y^1, …, Y^z)` of Galton–Watson chains started at `1`,
`Loi((Z_n)_n | Z_0 = z) = Loi((Y^1_n + ⋯ + Y^z_n)_n)` as laws on `ℕ^ℕ`. -/
theorem source_galtonWatson_branching_property (S : SourceMarkovProcess Ω ℕ)
    (hS : S.transition = galtonWatsonKernel μ) (z : ℕ)
    (hz : S.measure {ω | S.trajectory ω 0 = z} ≠ 0)
    {Ω' : Type*} [MeasurableSpace Ω'] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (Y : Fin z → Ω' → ℕ → ℕ)
    (hY : ∀ j, ∃ R : SourceMarkovProcess Ω' ℕ, R.measure = Q ∧ R.trajectory = Y j ∧
      R.initialLaw = constructCmPointInitialLaw 1 ∧ R.transition = galtonWatsonKernel μ)
    (hind : iIndepFun Y Q) :
    (S.measure[|{ω | S.trajectory ω 0 = z}]).map S.trajectory =
      Q.map (fun ω n => ∑ j, Y j ω n) := by
  classical
  letI := S.probability
  set A := {ω | S.trajectory ω 0 = z}
  have hA : MeasurableSet A := (sourceMarkovProcess_coordinate_measurable S 0) (measurableSet_singleton z)
  obtain ⟨T, hTm, hTt, hTi, hTK⟩ := galtonWatson_sum_of_copies (μ := μ) Q Y hY hind Finset.univ
  have hcp : IsProbabilityMeasure (S.measure[|A]) := cond_isProbabilityMeasure hz
  have hcond (t : Set Ω) : S.measure[t|A] = (S.measure A)⁻¹ * S.measure (A ∩ t) := cond_apply hA _ t
  have hAfin : S.measure A ≠ ⊤ := measure_ne_top _ _
  let C := sourceMarkovProcess_of_markov_condition (fun n ω => S.trajectory ω n)
    (sourceMarkovProcess_coordinate_measurable S) (S.measure[|A]) hcp
    (constructCmPointInitialLaw z) (constructCmPointInitialLaw_sum z)
    (galtonWatsonKernel μ) (galtonWatsonKernel_row_sum μ)
    (by
      intro c
      rw [hcond]
      by_cases hc : c = z
      · subst hc
        rw [Set.inter_self, ENNReal.inv_mul_cancel hz hAfin]
        simp [constructCmPointInitialLaw]
      · have : A ∩ {ω | S.trajectory ω 0 = c} = ∅ := by
          ext ω; simp only [A, mem_inter_iff, mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
          intro h1 h2; exact hc (h2 ▸ h1 ▸ rfl)
        rw [this]; simp [constructCmPointInitialLaw, hc])
    (by
      intro n a y hpos
      rw [hcond] at hpos
      rw [hcond, hcond]
      have hsub : a 0 = z := by
        by_contra h
        apply hpos
        have : A ∩ {ω | ∀ i : Fin (n+1), S.trajectory ω i.val = a i} = ∅ := by
          ext ω; simp only [A, mem_inter_iff, mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
          intro h1 h2; exact h (by rw [← h2 0]; simpa using h1)
        rw [this, measure_empty, mul_zero]
      have e1 : A ∩ {ω | ∀ i : Fin (n+1), S.trajectory ω i.val = a i} =
          {ω | ∀ i : Fin (n+1), S.trajectory ω i.val = a i} := by
        apply Set.inter_eq_right.mpr
        intro ω h; simp only [A, mem_setOf_eq]; rw [← hsub]; simpa using h 0
      have e2 : A ∩ {ω | (∀ i : Fin (n+1), S.trajectory ω i.val = a i) ∧ S.trajectory ω (n+1) = y} =
          {ω | (∀ i : Fin (n+1), S.trajectory ω i.val = a i) ∧ S.trajectory ω (n+1) = y} := by
        apply Set.inter_eq_right.mpr
        intro ω h; simp only [A, mem_setOf_eq]; rw [← hsub]; simpa using h.1 0
      rw [e1] at hpos ⊢
      rw [e2]
      have hpos' : S.measure {ω | ∀ i : Fin (n+1), S.trajectory ω i.val = a i} ≠ 0 := by
        intro h; apply hpos; rw [h, mul_zero]
      rw [ENNReal.mul_div_mul_left _ _ (ENNReal.inv_ne_zero.mpr hAfin) (ENNReal.inv_ne_top.mpr hz),
        S.markov_conditional n a y hpos', hS])
  have hlaw := sourceMarkovProcess_law_unique C T (by rw [hTi, Finset.card_univ, Fintype.card_fin]; rfl)
    (by rw [hTK]; rfl)
  change (S.measure[|A]).map (fun ω n => S.trajectory ω n) = _
  rw [show (S.measure[|A]).map (fun ω n => S.trajectory ω n) = Measure.map C.trajectory C.measure from rfl,
    hlaw, hTm, hTt]

/-- The canonical Galton–Watson chain started at `1`, on path space. -/
abbrev galtonWatsonCanonicalFromOne (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    SourceMarkovProcess (ℕ → ℕ) ℕ :=
  finiteSetCanonicalSourceProcess (galtonWatsonKernel μ) (galtonWatsonKernel_row_sum μ) 1

/-- `z` i.i.d. copies started at `1` exist: the coordinates of the product of
`z` copies of the canonical chain (so the hypotheses of the branching property
are satisfiable). -/
theorem galtonWatson_copies_exist (z : ℕ) :
    let Q := Measure.pi (fun _ : Fin z => (galtonWatsonCanonicalFromOne μ).measure)
    IsProbabilityMeasure Q ∧
    (∀ j : Fin z, ∃ R : SourceMarkovProcess (Fin z → ℕ → ℕ) ℕ, R.measure = Q ∧
      R.trajectory = (fun ω => ω j) ∧ R.initialLaw = constructCmPointInitialLaw 1 ∧
      R.transition = galtonWatsonKernel μ) ∧
    iIndepFun (fun (j : Fin z) (ω : Fin z → ℕ → ℕ) => ω j) Q := by
  intro Q
  set C := galtonWatsonCanonicalFromOne μ
  haveI : IsProbabilityMeasure C.measure := C.probability
  have hQ : IsProbabilityMeasure Q := by infer_instance
  refine ⟨hQ, fun j => ?_, ?_⟩
  · have hmp : MeasurePreserving (fun ω : Fin z → ℕ → ℕ => ω j) Q C.measure :=
      measurePreserving_eval (fun _ : Fin z => C.measure) j
    have hpre (s : Set (ℕ → ℕ)) (hs : MeasurableSet s) : Q ((fun ω : Fin z → ℕ → ℕ => ω j) ⁻¹' s) = C.measure s :=
      hmp.measure_preimage hs.nullMeasurableSet
    have hev (n : ℕ) (a : Fin (n+1) → ℕ) : MeasurableSet {f : ℕ → ℕ | ∀ i : Fin (n+1), f i.val = a i} := by
        have : {f : ℕ → ℕ | ∀ i : Fin (n+1), f i.val = a i} = ⋂ i : Fin (n+1), (fun f : ℕ → ℕ => f i.val) ⁻¹' {a i} := by
          ext f; simp
        rw [this]; exact MeasurableSet.iInter fun i => (measurable_pi_apply _) (measurableSet_singleton _)
    refine ⟨sourceMarkovProcess_of_markov_condition (fun n ω => ω j n)
      (fun n => (measurable_pi_apply n).comp (measurable_pi_apply j)) Q hQ
      (constructCmPointInitialLaw 1) (constructCmPointInitialLaw_sum 1)
      (galtonWatsonKernel μ) (galtonWatsonKernel_row_sum μ) (fun c => ?_) (fun n a y hpos => ?_),
      rfl, rfl, rfl, rfl⟩
    · have e0 : {ω : Fin z → ℕ → ℕ | ω j 0 = c} = (fun ω => ω j) ⁻¹' {f | f 0 = c} := rfl
      change Q {ω : Fin z → ℕ → ℕ | ω j 0 = c} = _
      rw [e0, hpre _ (by exact ((measurable_pi_apply 0 : Measurable fun f : ℕ → ℕ => f 0) (measurableSet_singleton c)))]
      exact C.initial_atom c
    · have e1 : {ω : Fin z → ℕ → ℕ | ∀ i : Fin (n+1), ω j i.val = a i} =
          (fun ω => ω j) ⁻¹' {f | ∀ i : Fin (n+1), f i.val = a i} := rfl
      have e2 : {ω : Fin z → ℕ → ℕ | (∀ i : Fin (n+1), ω j i.val = a i) ∧ ω j (n+1) = y} =
          (fun ω => ω j) ⁻¹' {f | (∀ i : Fin (n+1), f i.val = a i) ∧ f (n+1) = y} := rfl
      have hm2 : MeasurableSet {f : ℕ → ℕ | (∀ i : Fin (n+1), f i.val = a i) ∧ f (n+1) = y} :=
        MeasurableSet.inter (hev n a) (by exact ((measurable_pi_apply (n+1) : Measurable fun f : ℕ → ℕ => f (n+1)) (measurableSet_singleton y)))
      change Q {ω : Fin z → ℕ → ℕ | ∀ i : Fin (n+1), ω j i.val = a i} ≠ 0 at hpos
      change Q {ω : Fin z → ℕ → ℕ | (∀ i : Fin (n+1), ω j i.val = a i) ∧ ω j (n+1) = y} /
        Q {ω : Fin z → ℕ → ℕ | ∀ i : Fin (n+1), ω j i.val = a i} = _
      rw [e1, hpre _ (hev n a)] at hpos
      rw [e1, e2, hpre _ (hev n a), hpre _ hm2]
      exact C.markov_conditional n a y hpos
  · exact iIndepFun_pi (X := fun _ (f : ℕ → ℕ) => f) (fun _ => measurable_id.aemeasurable)

/-- Lines 4439–4495 (aggregate): for the actual Galton–Watson model on
`(Ω, P)` (independent rows of i.i.d. offspring numbers of law `P = μ`,
independent of `Z_0`), `Z_{n+1} = ∑_{k=1}^{Z_n} X_{n+1,k}`, `Z` is a Markov chain
on the original space with rows `P(z,·) = P^{*z}`, and conditionally on
`{Z_0 = z}` it has the law of the sum of `z` i.i.d. copies started at `1`. -/
theorem source_galtonWatson_construction_branching {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (V : ℕ → Ω → ℕ → ℕ)
    (hm : ∀ j, Measurable (V j)) (hi : iIndepFun V P)
    (hu : ∀ j : ℕ, HasLaw (V (j+1)) (galtonWatsonOffspringRowLaw μ) P) :
    let Z := fun n ω => branchingPopulation (fun j => V j ω) n
    (∀ n ω, Z (n+1) ω = ∑ k ∈ Finset.range (Z n ω), V (n+1) ω k) ∧
    (∀ n k, HasLaw (fun ω => V (n+1) ω k) μ P) ∧
    ∃ S : SourceMarkovProcess Ω ℕ, S.measure = P ∧ S.trajectory = (fun ω n => Z n ω) ∧
      S.transition = galtonWatsonKernel μ ∧
      ∀ z : ℕ, P {ω | Z 0 ω = z} ≠ 0 →
        ∀ {Ω' : Type*} [MeasurableSpace Ω'] (Q : Measure Ω') [IsProbabilityMeasure Q]
          (Y : Fin z → Ω' → ℕ → ℕ),
          (∀ j, ∃ R : SourceMarkovProcess Ω' ℕ, R.measure = Q ∧ R.trajectory = Y j ∧
            R.initialLaw = constructCmPointInitialLaw 1 ∧ R.transition = galtonWatsonKernel μ) →
          iIndepFun Y Q →
          (P[|{ω | Z 0 ω = z}]).map (fun ω n => Z n ω) = Q.map (fun ω n => ∑ j, Y j ω n) := by
  intro Z
  obtain ⟨h1, h2, h3, -, S, hSm, hSt, hSK, -⟩ := source_galtonWatson_model P μ V hm hi hu
  have hK : S.transition = galtonWatsonKernel μ := by funext z y; exact hSK z y
  refine ⟨h2, h3, S, hSm, hSt, hK, fun z hz Ω' _ Q _ Y hY hind => ?_⟩
  have hz' : S.measure {ω | S.trajectory ω 0 = z} ≠ 0 := by rw [hSm, hSt]; exact hz
  have := source_galtonWatson_branching_property S hK z hz' Q Y hY hind
  rw [hSm, hSt] at this
  exact this

end Branching

section Tree

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Children of node `k` of generation `n`: the labels `j` of generation `n+1`
with `X_{n+1,1} + ⋯ + X_{n+1,k} ≤ j < X_{n+1,1} + ⋯ + X_{n+1,k+1}` (nodes of a
generation are labelled `0, 1, …, Z_n - 1`, offspring of node `k` being
`X_{n+1,k+1} = V (n+1) ω k`). -/
def gwChildren (V : ℕ → Ω → ℕ → ℕ) (ω : Ω) (n k : ℕ) : Finset ℕ :=
  Finset.Ico (∑ i ∈ Finset.range k, V (n+1) ω i) (∑ i ∈ Finset.range (k+1), V (n+1) ω i)

theorem gwChildren_card (V : ℕ → Ω → ℕ → ℕ) (ω : Ω) (n k : ℕ) :
    (gwChildren V ω n k).card = V (n+1) ω k := by
  simp [gwChildren, Finset.sum_range_succ]

private lemma cum_mono (V : ℕ → Ω → ℕ → ℕ) (ω : Ω) (n : ℕ) :
    Monotone fun k => ∑ i ∈ Finset.range k, V (n+1) ω i := by
  intro a b hab
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hab)

theorem gwChildren_disjoint (V : ℕ → Ω → ℕ → ℕ) (ω : Ω) (n : ℕ) {k k' : ℕ} (h : k ≠ k') :
    Disjoint (gwChildren V ω n k) (gwChildren V ω n k') := by
  wlog hlt : k < k' generalizing k k'
  · exact (this (Ne.symm h) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h))).symm
  rw [Finset.disjoint_left]
  intro j hj hj'
  simp only [gwChildren, Finset.mem_Ico] at hj hj'
  have := cum_mono V ω n (show k + 1 ≤ k' by omega)
  simp only at this
  omega

theorem gwChildren_cover (V : ℕ → Ω → ℕ → ℕ) (ω : Ω) (n : ℕ) :
    (Finset.range (gwGeneration V n ω)).biUnion (gwChildren V ω n) =
      Finset.range (gwGeneration V (n+1) ω) := by
  rw [gwGeneration_succ]
  generalize gwGeneration V n ω = m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.range_add_one, Finset.biUnion_insert, ih]
    ext j
    rw [Finset.sum_insert Finset.notMem_range_self]
    simp only [Finset.mem_union, gwChildren, Finset.mem_Ico, Finset.mem_range, Finset.sum_range_succ]
    omega

/-- Lines 4466–4468: the population issued from `Z_0 = 1` is represented by a
random genealogical tree: generation `n` consists of the nodes `0, …, Z_n - 1`
(depth `n`), there is a single root, node `k` of generation `n` has exactly
`X_{n+1,k+1}` children (of law `P`, the branching law), the children of
distinct nodes are distinct, every node of generation `n+1` has exactly one
parent in generation `n`, and the children of generation `n` are exactly the
nodes of generation `n+1`. Hence `Z_n` is the number of nodes of depth `n`. -/
theorem source_galtonWatson_tree {P : Measure Ω} {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {V : ℕ → Ω → ℕ → ℕ} (hM : IsGaltonWatsonModel P μ V) :
    (∀ᵐ ω ∂P, gwGeneration V 0 ω = 1) ∧
    (∀ n k, HasLaw (fun ω => V (n+1) ω k) μ P) ∧
    ∀ ω, (∀ n k, (gwChildren V ω n k).card = V (n+1) ω k) ∧
      (∀ n k k', k ≠ k' → Disjoint (gwChildren V ω n k) (gwChildren V ω n k')) ∧
      (∀ n, (Finset.range (gwGeneration V n ω)).biUnion (gwChildren V ω n) =
        Finset.range (gwGeneration V (n+1) ω)) ∧
      (∀ n j, j < gwGeneration V (n+1) ω →
        ∃! k, k < gwGeneration V n ω ∧ j ∈ gwChildren V ω n k) := by
  refine ⟨hM.start, fun n k => (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) k).hasLaw.comp
    (hM.offspring_law n), fun ω => ⟨gwChildren_card V ω, fun n k k' h => gwChildren_disjoint V ω n h,
    gwChildren_cover V ω, fun n j hj => ?_⟩⟩
  rw [← Finset.mem_range, ← gwChildren_cover, Finset.mem_biUnion] at hj
  obtain ⟨k, hk, hjk⟩ := hj
  refine ⟨k, ⟨Finset.mem_range.mp hk, hjk⟩, fun k' hk' => ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (gwChildren_disjoint V ω n hne) hk'.2 hjk

/-- Lines 4468–4471: when the tree issued from `Z_0 = 1` is finite, i.e.
`T = inf {n : Z_n = 0} = t + 1 < ∞` (`T ≥ 1` since `Z_0 = 1`), its depth (largest
generation with a node) is `T - 1 = t`; (`T = t+1` forces `Z_0 ≠ 0`, as `Z_0 = 1`); its total width `max_n Z_n` is attained;
and its total size, the number of nodes `(n,k)`, `k < Z_n`, is
`N = Z_0 + ⋯ + Z_{T-1}`. -/
theorem source_galtonWatson_tree_dimensions (V : ℕ → Ω → ℕ → ℕ) (ω : Ω)
    (t : ℕ) (hT : gwExtinctionTime V ω = (t + 1 : ℕ)) :
    (gwGeneration V t ω ≠ 0 ∧ ∀ m, t < m → gwGeneration V m ω = 0) ∧
    (∃ n, ∀ m, gwGeneration V m ω ≤ gwGeneration V n ω) ∧
    (∀ n k, k < gwGeneration V n ω ↔
      (⟨n, k⟩ : Σ _ : ℕ, ℕ) ∈ (Finset.range (t+1)).sigma (fun n => Finset.range (gwGeneration V n ω))) ∧
    ((Finset.range (t+1)).sigma (fun n => Finset.range (gwGeneration V n ω))).card =
      ∑ n ∈ Finset.range (t+1), gwGeneration V n ω := by
  have hzero : ∀ m, t < m → gwGeneration V m ω = 0 := fun m hm =>
    gwGeneration_eq_zero_of_extinctionTime_le V (by rw [hT]; exact_mod_cast hm)
  have hpos : ∀ m, m ≤ t → gwGeneration V m ω ≠ 0 := by
    intro m hm h
    have := gwExtinctionTime_le_of_eq_zero V h
    rw [hT] at this
    norm_cast at this
    omega
  refine ⟨⟨hpos t le_rfl, hzero⟩, ?_, ?_, by simp⟩
  · obtain ⟨n, hn, hmax⟩ := Finset.exists_max_image (Finset.range (t+1))
      (fun m => gwGeneration V m ω) ⟨0, by simp⟩
    refine ⟨n, fun m => ?_⟩
    by_cases hm : m ≤ t
    · exact hmax m (Finset.mem_range.mpr (by omega))
    · rw [hzero m (by omega)]; exact Nat.zero_le _
  · intro n k
    simp only [Finset.mem_sigma, Finset.mem_range]
    constructor
    · intro hk
      refine ⟨?_, hk⟩
      by_contra h
      rw [hzero n (by omega)] at hk
      exact Nat.not_lt_zero _ hk
    · exact fun h => h.2

end Tree

end ProSto.Markov
