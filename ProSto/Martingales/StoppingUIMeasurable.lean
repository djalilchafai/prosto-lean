import ProSto.Martingales.StoppingUIClosedMartingale

/-!
# Measurability of the stopped UI value

Source: the definition of `F_T` in Mathlib and the fiber decomposition in
`ch-martingales.tex:2372–2390`. On each finite fiber `{T=n}`, the stopped
value is `M_n`; on `{T=∞}`, it is `M∞`. The proof uses adaptedness of `M` and
an explicit `F∞`-measurability interface for `M∞`. The latter is expected
from the course's `marfer` limit construction but is not yet derived in this
project.
-/

open MeasureTheory

namespace ProSto.Martingales

/-- Measurability of `M_T` in `F_T`, proved by partitioning its preimages
into the finite fibers `{T=n}` and the infinite fiber. -/
theorem stoppingUIValue_measurable
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (hM : StronglyAdapted ℱ M)
    (Mlimit : Ω → ℝ) (hMlimit : Measurable[⨆ n, ℱ n] Mlimit)
    (T : Ω → WithTop ℕ) (hT : IsStoppingTime ℱ T) :
    Measurable[hT.measurableSpace] (stoppingUIValue M Mlimit T) := by
  classical
  intro B hB
  let finiteAtom : ℕ → Set Ω := fun n => {ω | T ω = n}
  let finiteValue : ℕ → Set Ω := fun n => {ω | M n ω ∈ B}
  let infiniteAtom : Set Ω := {ω | T ω = ⊤}
  let limitValue : Set Ω := {ω | Mlimit ω ∈ B}
  let preimage : Set Ω := (stoppingUIValue M Mlimit T) ⁻¹' B
  have hFiniteAtom (n : ℕ) : MeasurableSet[ℱ n] (finiteAtom n) :=
    hT.measurableSet_eq n
  have hFiniteValue (n : ℕ) : MeasurableSet[ℱ n] (finiteValue n) :=
    (hM n).measurable hB
  have hLimitValue : MeasurableSet[⨆ n, ℱ n] limitValue := hMlimit hB
  have hFiniteUnion : MeasurableSet[⨆ n, ℱ n] (⋃ n, finiteAtom n) := by
    apply MeasurableSet.iUnion
    intro n
    exact (le_iSup (fun n => ℱ n) n) _ (hFiniteAtom n)
  have hInfiniteEq : infiniteAtom = (⋃ n, finiteAtom n)ᶜ := by
    ext ω
    by_cases htop : T ω = ⊤
    · simp [infiniteAtom, finiteAtom, htop]
    · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp htop
      have hvalue : T ω = (n : WithTop ℕ) := hn.symm
      simp [infiniteAtom, finiteAtom, hvalue]
  have hInfiniteAtom : MeasurableSet[⨆ n, ℱ n] infiniteAtom := by
    rw [hInfiniteEq]
    exact hFiniteUnion.compl
  have hPreimageEq : preimage =
      (infiniteAtom ∩ limitValue) ∪ ⋃ n, (finiteAtom n ∩ finiteValue n) := by
    ext ω
    by_cases htop : T ω = ⊤
    · simp [preimage, stoppingUIValue, infiniteAtom, limitValue,
        finiteAtom, finiteValue, htop]
    · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp htop
      have hvalue : T ω = (n : WithTop ℕ) := hn.symm
      have hIndexNat : WithTop.untopD 0 (n : WithTop ℕ) = n := rfl
      simp [preimage, stoppingUIValue, infiniteAtom, limitValue,
        finiteAtom, finiteValue, hvalue, hIndexNat]
  have hGlobal : MeasurableSet[⨆ n, ℱ n] preimage := by
    rw [hPreimageEq]
    exact hInfiniteAtom.inter hLimitValue |>.union <| MeasurableSet.iUnion fun n =>
      (le_iSup (fun n => ℱ n) n) _ ((hFiniteAtom n).inter (hFiniteValue n))
  refine ⟨hGlobal, fun i => ?_⟩
  have hLocalEq : preimage ∩ {ω | T ω ≤ i} =
      ⋃ n, (finiteAtom n ∩ finiteValue n ∩ {ω | T ω ≤ i}) := by
    ext ω
    by_cases htop : T ω = ⊤
    · simp [preimage, stoppingUIValue, finiteAtom, finiteValue, htop]
    · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp htop
      have hvalue : T ω = (n : WithTop ℕ) := hn.symm
      have hIndexNat : WithTop.untopD 0 (n : WithTop ℕ) = n := rfl
      simp [preimage, stoppingUIValue, finiteAtom, finiteValue,
        hvalue, hIndexNat, Set.mem_iUnion]
  change MeasurableSet[ℱ i] (preimage ∩ {ω | T ω ≤ i})
  rw [hLocalEq]
  apply MeasurableSet.iUnion
  intro n
  by_cases hni : n ≤ i
  · have hFiniteAtI : MeasurableSet[ℱ i] (finiteAtom n) :=
      ℱ.mono hni _ (hFiniteAtom n)
    have hValueAtI : MeasurableSet[ℱ i] (finiteValue n) :=
      ℱ.mono hni _ (hFiniteValue n)
    rw [Set.inter_assoc]
    exact hFiniteAtI.inter (hValueAtI.inter (hT.measurableSet_le i))
  · have hEmpty : finiteAtom n ∩ finiteValue n ∩ {ω | T ω ≤ i} = ∅ := by
      ext ω
      simp only [Set.mem_empty_iff_false, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨hTn, _⟩, hTi⟩
        change T ω = (n : WithTop ℕ) at hTn
        rw [hTn] at hTi
        exact hni (WithTop.coe_le_coe.mp hTi)
      · intro hFalse
        exact False.elim hFalse
    rw [hEmpty]
    exact @MeasurableSet.empty Ω (ℱ i)

/-- The L¹ estimate and conditional-expectation conclusion no longer need an
independent measurability premise once adaptedness and terminal `F∞`
measurability are supplied. -/
theorem stoppingUIValue_ae_eq_condExp_of_adapted
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (hM : StronglyAdapted ℱ M)
    (Mlimit : Ω → ℝ) (hMlimitMeas : Measurable[⨆ n, ℱ n] Mlimit)
    (T : Ω → WithTop ℕ) (hT : IsStoppingTime ℱ T)
    (hMlimitInt : Integrable Mlimit μ)
    (hClosed : ∀ n, μ[Mlimit | ℱ n] =ᵐ[μ] M n) :
    μ[Mlimit | hT.measurableSpace] =ᵐ[μ] stoppingUIValue M Mlimit T := by
  exact stoppingUIValue_ae_eq_condExp μ ℱ M Mlimit T hT hMlimitInt hClosed
    (stoppingUIValue_measurable ℱ M hM Mlimit hMlimitMeas T hT).aestronglyMeasurable

end ProSto.Martingales
