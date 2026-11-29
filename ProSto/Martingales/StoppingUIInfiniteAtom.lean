import ProSto.Martingales.StoppingUI

/-!
# UI stopping theorem: the infinite-time atom

Source: `ch-martingales.tex:2372–2390`. This module isolates the
`{T=∞}` summand in the source's decomposition of the stopped value. The
course's convention `M_T=M_∞` makes this atom an identity of set integrals.
The finite atoms and the closed-martingale representation are handled in
`StoppingUI.lean`; the countable sum and the full conditional-expectation
assembly remain separate.
-/

open MeasureTheory

namespace ProSto.Martingales

/-- The event that a `WithTop ℕ`-valued stopping time is infinite is
measurable in the ambient space: it is the intersection of `{n ≤ T}`. -/
private theorem stoppingUI_infiniteEvent_measurable
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (T : Ω → WithTop ℕ)
    (hT : IsStoppingTime ℱ T) :
    MeasurableSet {ω | T ω = ⊤} := by
  have hEq : {ω | T ω = ⊤} = ⋂ n : ℕ, {ω | (n : WithTop ℕ) ≤ T ω} := by
    ext ω
    cases hω : T ω with
    | top => simp [hω]
    | coe t =>
        simp only [Set.mem_iInter, Set.mem_ofPred_eq]
        rw [hω]
        simp only [WithTop.coe_ne_top]
        constructor
        · intro h
          cases h
        · intro h
          have hnext := h (t + 1)
          exact Nat.not_succ_le_self t (WithTop.coe_le_coe.mp hnext)
  rw [hEq]
  refine MeasurableSet.iInter fun n => ?_
  exact (ℱ.le n) _ (hT.measurableSet_ge n)

private def stoppingUIAtom {Ω : Type*}
    (T : Ω → WithTop ℕ) (A : Set Ω) (k : WithTop ℕ) : Set Ω :=
  A ∩ {ω | T ω = k}

private theorem stoppingUIAtom_measurable
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (T : Ω → WithTop ℕ)
    (hT : IsStoppingTime ℱ T) (A : Set Ω)
    (hA : MeasurableSet[hT.measurableSpace] A) (k : WithTop ℕ) :
    MeasurableSet (stoppingUIAtom T A k) := by
  have hAambient : MeasurableSet A := hT.measurableSpace_le A hA
  cases k with
  | top =>
      exact hAambient.inter (stoppingUI_infiniteEvent_measurable ℱ T hT)
  | coe n =>
      exact hAambient.inter ((ℱ.le n) _ (hT.measurableSet_eq n))

/-- The finite and infinite stopping-time atoms form a measurable disjoint
partition of `A`. This is the source's `{T=n}` plus `{T=∞}` decomposition,
indexed here by `WithTop ℕ`. -/
private theorem stoppingUIAtom_iUnion
    {Ω : Type*} (T : Ω → WithTop ℕ) (A : Set Ω) :
    (⋃ k : WithTop ℕ, stoppingUIAtom T A k) = A := by
  ext ω
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp h
    exact hk.1
  · intro hA
    apply Set.mem_iUnion.mpr
    exact ⟨T ω, hA, rfl⟩

/-- Countable additivity of the stopped-value integral over exactly the
source partition into finite and infinite atoms. Integrability on `A` is an
explicit premise here; deriving it from the source's conditional absolute
integral bound and Tonelli is a later step. -/
theorem stoppingUI_integral_atom_decomposition
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (Mlimit : Ω → ℝ)
    (T : Ω → WithTop ℕ) (hT : IsStoppingTime ℱ T)
    (A : Set Ω) (hA : MeasurableSet[hT.measurableSpace] A)
    (hInt : IntegrableOn (stoppingUIValue M Mlimit T) A μ) :
    ∫ ω in A, stoppingUIValue M Mlimit T ω ∂μ =
      ∑' k : WithTop ℕ,
        ∫ ω in stoppingUIAtom T A k, stoppingUIValue M Mlimit T ω ∂μ := by
  have hMeas : ∀ k, MeasurableSet (stoppingUIAtom T A k) :=
    fun k => stoppingUIAtom_measurable ℱ T hT A hA k
  have hDisj : Pairwise (fun i j => Disjoint
      (stoppingUIAtom T A i) (stoppingUIAtom T A j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro ω hi hj
    exact hij (hi.2.symm.trans hj.2)
  have hUnion := stoppingUIAtom_iUnion T A
  have hRestrict : μ.restrict A =
      μ.restrict (⋃ k : WithTop ℕ, stoppingUIAtom T A k) :=
    congrArg (fun s : Set Ω => μ.restrict s) hUnion.symm
  have hIntUnion : IntegrableOn (stoppingUIValue M Mlimit T)
      (⋃ k : WithTop ℕ, stoppingUIAtom T A k) μ := by
    simpa only [hUnion] using hInt
  calc
    ∫ ω in A, stoppingUIValue M Mlimit T ω ∂μ =
        ∫ ω in ⋃ k : WithTop ℕ, stoppingUIAtom T A k,
          stoppingUIValue M Mlimit T ω ∂μ := by
      rw [hRestrict]
    _ = ∑' k : WithTop ℕ,
        ∫ ω in stoppingUIAtom T A k, stoppingUIValue M Mlimit T ω ∂μ :=
      integral_iUnion hMeas hDisj hIntUnion

/-- Tonelli's decomposition of the absolute stopped-value integral over the
same finite-plus-infinite partition. This is the nonnegative countable-sum
step used in the source's `L¹` estimate. -/
theorem stoppingUI_lintegral_abs_atom_decomposition
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (Mlimit : Ω → ℝ)
    (T : Ω → WithTop ℕ) (hT : IsStoppingTime ℱ T)
    (A : Set Ω) (hA : MeasurableSet[hT.measurableSpace] A) :
    ∫⁻ ω in A, ‖stoppingUIValue M Mlimit T ω‖ₑ ∂μ =
      ∑' k : WithTop ℕ,
        ∫⁻ ω in stoppingUIAtom T A k,
          ‖stoppingUIValue M Mlimit T ω‖ₑ ∂μ := by
  have hMeas : ∀ k, MeasurableSet (stoppingUIAtom T A k) :=
    fun k => stoppingUIAtom_measurable ℱ T hT A hA k
  have hDisj : Pairwise (fun i j => Disjoint
      (stoppingUIAtom T A i) (stoppingUIAtom T A j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro ω hi hj
    exact hij (hi.2.symm.trans hj.2)
  have hUnion := stoppingUIAtom_iUnion T A
  have hRestrict : μ.restrict A =
      μ.restrict (⋃ k : WithTop ℕ, stoppingUIAtom T A k) :=
    congrArg (fun s : Set Ω => μ.restrict s) hUnion.symm
  rw [hRestrict]
  exact lintegral_iUnion hMeas hDisj _

/-- On the infinite-time atom, the stopped value agrees with the terminal
value by the convention `M_T=M_∞` used in the course. -/
theorem stoppingUI_infiniteAtom_setIntegral_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (Mlimit : Ω → ℝ)
    (T : Ω → WithTop ℕ) (hT : IsStoppingTime ℱ T)
    (A : Set Ω) (hA : MeasurableSet[hT.measurableSpace] A) :
    ∫ ω in A ∩ {ω | T ω = ⊤}, stoppingUIValue M Mlimit T ω ∂μ =
      ∫ ω in A ∩ {ω | T ω = ⊤}, Mlimit ω ∂μ := by
  let B : Set Ω := A ∩ {ω | T ω = ⊤}
  have hB : MeasurableSet B := by
    apply (hT.measurableSpace_le A hA).inter
    exact stoppingUI_infiniteEvent_measurable ℱ T hT
  have hStopped (ω : Ω) (hω : ω ∈ B) :
      stoppingUIValue M Mlimit T ω = Mlimit ω := by
    have hTop : T ω = ⊤ := hω.2
    simp [stoppingUIValue, hTop]
  calc
    ∫ ω in B, stoppingUIValue M Mlimit T ω ∂μ = ∫ ω in B, Mlimit ω ∂μ := by
      apply setIntegral_congr_ae hB
      filter_upwards with ω hω
      exact hStopped ω hω

end ProSto.Martingales
