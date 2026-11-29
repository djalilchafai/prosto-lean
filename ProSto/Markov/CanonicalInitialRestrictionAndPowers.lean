import ProSto.Markov.SourceMarkovProcessCharacterization

/-!
# Restriction at the initial state and transition powers

Source: `ch-markov.tex:line-191`, followed by transition iterates 304–323.
The initial-state restricted law is derived directly from prefix products
and finite-coordinate measure extensionality. This is used to obtain joint
initial/final probabilities and the source conditional transition powers,
without invoking the later strong Markov theorem.
-/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

omit [Countable E] in
private theorem initialRestriction_history_measurable (n : ℕ) (a : Fin (n + 1) → E) :
    MeasurableSet (pathHistoryCylinder n a) := by
  have hset : pathHistoryCylinder n a =
      ⋂ i : Fin (n + 1), {ω : ℕ → E | ω i.val = a i} := by
    ext ω
    simp [pathHistoryCylinder]
  rw [hset]
  exact MeasurableSet.iInter (fun i =>
    (measurableSet_singleton (a i)).preimage (measurable_pi_apply i.val))

/-- Restricting the actual canonical law to X₀=x gives ν(x) times the actual
canonical law from x. This is proved from cylinder products, not assumed as
a conditional law or deduced from a later Markov theorem. -/
theorem canonicalSourceLaw_restrict_initial
    (ν : E → ℝ≥0∞) (hν : ∑' z, ν z = 1)
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (default x : E) :
    (canonicalSourceLaw ν hν K hK default).measure.restrict {ω | ω 0 = x} =
      ν x • (canonicalSourceLawFrom K hK x).measure := by
  classical
  let L := canonicalSourceLaw ν hν K hK default
  let I : Set (ℕ → E) := {ω | ω 0 = x}
  let R := canonicalSourceLawFrom K hK x
  have hprefix (n : ℕ) (a : Fin (n + 1) → E) :
      (L.measure.restrict I) (pathHistoryCylinder n a) =
        (ν x • R.measure) (pathHistoryCylinder n a) := by
    rw [Measure.restrict_apply (initialRestriction_history_measurable n a),
      Measure.smul_apply, smul_eq_mul]
    by_cases ha : a 0 = x
    · have hinter : pathHistoryCylinder n a ∩ I = pathHistoryCylinder n a := by
        apply Set.inter_eq_left.mpr
        intro ω hω
        exact (hω 0).trans ha
      rw [hinter, sourceMarkovPathLaw_historyCylinder_eq_weight L n a,
        sourceMarkovPathLaw_historyCylinder_eq_weight R n a]
      simp [L, R, canonicalSourceLawFrom, canonicalSourceLaw, constructCmEFinitePathWeight, ha]
    · have hinter : pathHistoryCylinder n a ∩ I = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro ω ⟨hω, hx⟩
        exact ha ((hω 0).symm.trans hx)
      rw [hinter, measure_empty, sourceMarkovPathLaw_historyCylinder_eq_weight R n a]
      simp [R, canonicalSourceLawFrom, canonicalSourceLaw, constructCmEFinitePathWeight, ha]
  have hfinite : (L.measure.restrict I) Set.univ ≠ ⊤ := by
    let := L.probability
    exact measure_ne_top _ _
  exact pathMeasure_eq_of_all_finiteCoordinate_marginals _ _ hfinite
    (fun s => map_finiteCoordinates_eq_of_prefixAtom_eq _ _ s hprefix)

/-- The source joint initial/final probability under any canonical initial
law, including ν(x)=0. -/
theorem canonicalSourceLaw_initial_final_joint [DecidableEq E]
    (ν : E → ℝ≥0∞) (hν : ∑' z, ν z = 1)
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (default : E)
    (n : ℕ) (x y : E) :
    (canonicalSourceLaw ν hν K hK default).measure {ω | ω 0 = x ∧ ω n = y} =
      ν x * countableKernelPower K n x y := by
  have h := congrArg (fun ρ : Measure (ℕ → E) => ρ {ω | ω n = y})
    (canonicalSourceLaw_restrict_initial ν hν K hK default x)
  have hs : MeasurableSet {ω : ℕ → E | ω n = y} :=
    (measurableSet_singleton y).preimage (measurable_pi_apply n)
  rw [Measure.restrict_apply hs, Measure.smul_apply, smul_eq_mul,
    canonicalSourceLawFrom_marginal K hK x n y] at h
  have hset : {ω : ℕ → E | ω n = y} ∩ {ω | ω 0 = x} =
      {ω | ω 0 = x ∧ ω n = y} := by
    ext ω
    exact and_comm
  rw [hset] at h
  exact h

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The joint initial/final kernel-power formula on arbitrary Ω, from only
the primitive source process data. -/
theorem sourceMarkovProcess_initial_final_joint [DecidableEq E]
    (S : SourceMarkovProcess Ω E) (n : ℕ) (x y : E) :
    S.measure {ω | S.trajectory ω 0 = x ∧ S.trajectory ω n = y} =
      S.initialLaw x * countableKernelPower S.transition n x y := by
  have hs : MeasurableSet {ω : ℕ → E | ω 0 = x ∧ ω n = y} :=
    ((measurableSet_singleton x).preimage (measurable_pi_apply 0)).inter
      ((measurableSet_singleton y).preimage (measurable_pi_apply n))
  have hmap := sourceMarkovProcess_map_eq_canonical S x
  have h := canonicalSourceLaw_initial_final_joint S.initialLaw S.initialLaw_sum
    S.transition S.transition_row_sum x n x y
  change (ProSto.Poisson.nonExplosionConstructCmPathLaw _ _ _ _ x) _ = _ at h
  rw [← hmap, Measure.map_apply S.measurable_trajectory hs] at h
  exact h

/-- The source conditional transition P₀,ₙ(x,y)=Pⁿ(x,y), with the chapter's
positive conditioning-mass convention explicit. -/
theorem sourceMarkovProcess_conditional_transition_power [DecidableEq E]
    (S : SourceMarkovProcess Ω E) (n : ℕ) (x y : E) (hpos : S.initialLaw x ≠ 0) :
    S.measure {ω | S.trajectory ω 0 = x ∧ S.trajectory ω n = y} /
      S.measure {ω | S.trajectory ω 0 = x} = countableKernelPower S.transition n x y := by
  have hfinite : S.initialLaw x ≠ ⊤ := by
    let := S.probability
    rw [← S.initial_atom x]
    exact measure_ne_top _ _
  rw [S.initial_atom x, sourceMarkovProcess_initial_final_joint S n x y,
    mul_comm (S.initialLaw x), ENNReal.mul_div_cancel_right hpos hfinite]

/-- Marginal laws are the row-vector product νPⁿ, obtained by the countable
partition into initial states, as in the source. -/
theorem sourceMarkovProcess_marginal [DecidableEq E]
    (S : SourceMarkovProcess Ω E) (n : ℕ) (y : E) :
    S.measure {ω | S.trajectory ω n = y} =
      ∑' x, S.initialLaw x * countableKernelPower S.transition n x y := by
  let events : E → Set Ω := fun x => {ω | S.trajectory ω 0 = x ∧ S.trajectory ω n = y}
  have hset : {ω | S.trajectory ω n = y} = ⋃ x, events x := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun h => ⟨S.trajectory ω 0, rfl, h⟩, fun ⟨x, hx, hy⟩ => hy⟩
  have hdisj : Pairwise (Function.onFun Disjoint events) := by
    intro x z hxz
    change Disjoint (events x) (events z)
    rw [Set.disjoint_left]
    exact fun ω hx hz => hxz (hx.1.symm.trans hz.1)
  have hmeas (x : E) : MeasurableSet (events x) :=
    ((measurableSet_singleton x).preimage (sourceMarkovProcess_coordinate_measurable S 0)).inter
      ((measurableSet_singleton y).preimage (sourceMarkovProcess_coordinate_measurable S n))
  rw [hset, measure_iUnion hdisj hmeas]
  exact tsum_congr (fun x => sourceMarkovProcess_initial_final_joint S n x y)

end ProSto.Markov
