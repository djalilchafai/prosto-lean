import ProSto.Conditioning.DiscreteConditionalAverage
import ProSto.Conditioning.DiscreteConditionalApproximation
import ProSto.Conditioning.DiscreteConditionalIntegrability

/-!
# Approximation identity on every event of the discrete σ-algebra

Source: `ch-conditionnement.tex`, discrete construction of conditional
expectation, lines 261--279. A measurable event for the partition σ-algebra
is represented as a union of atoms. The course first verifies the integral
identity on each positive-mass atom, ignores null atoms, then assembles the
identities over the selected countable family. The residual cell outside the
listed atoms is null, so replacing the event by that subunion does not change
either set integral.

This is the real-valued integrable branch. The positive non-integrable case
with an extended-real conditional expectation remains separate.
-/

namespace ProSto.Conditioning

open MeasureTheory

/-- On every measurable event of the discrete partition σ-algebra, the
integral of the atom-average candidate agrees with the integral of `X`. -/
theorem discreteConditionalCandidate_approximation_on_event
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : ℕ → Set Ω) (X : Ω → ℝ)
    (hB : ∀ n, MeasurableSet (B n))
    (hDisjoint : Pairwise fun i j => Disjoint (B i) (B j))
    (hCover : ∀ᵐ ω ∂μ, ω ∈ ⋃ n, B n)
    (hX : Integrable X μ) (A : Set Ω)
    (hA : MeasurableSet[partitionSigma (discreteAtomIndex B)] A) :
    ∫ ω in A, discreteConditionalCandidate μ B X ω ∂μ =
      ∫ ω in A, X ω ∂μ := by
  classical
  let index := discreteAtomIndex B
  rcases (MeasurableSpace.measurableSet_comap
      (f := index) (m := (⊤ : MeasurableSpace (Option ℕ))).mp hA) with
    ⟨I, _hI, hPreimage⟩
  let S : Set ℕ := {n | some n ∈ I}
  let U : Set Ω := ⋃ n ∈ S, B n
  have hCandidateIntegrable : Integrable (discreteConditionalCandidate μ B X) μ :=
    integrable_discreteConditionalCandidate μ B X hB hDisjoint hCover hX
  have hAtom : ∀ n ∈ S,
      ∫ ω in B n, discreteConditionalCandidate μ B X ω ∂μ =
        ∫ ω in B n, X ω ∂μ := by
    intro n hn
    by_cases hm : 0 < μ.real (B n)
    · have hSource := discrete_conditional_average_integral_on_atom μ X (B n)
        (hB n) hm (hX.integrableOn.mono_set (Set.subset_univ _))
      have hSource' :
          ∫ ω in B n, discreteAtomAverage μ B X n *
              Set.indicator (B n) (fun _ : Ω => (1 : ℝ)) ω ∂μ =
            ∫ ω in B n, X ω ∂μ := by
        simpa [discreteAtomAverage, hm] using hSource
      calc
        ∫ ω in B n, discreteConditionalCandidate μ B X ω ∂μ =
            ∫ ω in B n, discreteAtomAverage μ B X n ∂μ := by
          apply setIntegral_congr_fun (hB n)
          intro ω hω
          exact discreteConditionalCandidate_eq_average_on_atom
            μ B X hDisjoint hω
        _ = ∫ ω in B n,
              discreteAtomAverage μ B X n *
                Set.indicator (B n) (fun _ : Ω => (1 : ℝ)) ω ∂μ := by
          symm
          apply setIntegral_congr_ae (hB n)
          filter_upwards [] with ω hω
          simp [Set.indicator_of_mem hω]
        _ = ∫ ω in B n, X ω ∂μ := hSource'
    · have hm0 : μ.real (B n) = 0 := by
        apply le_antisymm
        · exact le_of_not_gt hm
        · exact measureReal_nonneg
      have hμ0 : μ (B n) = 0 :=
        (measureReal_eq_zero_iff).mp hm0
      rw [setIntegral_measure_zero _ hμ0, setIntegral_measure_zero _ hμ0]
  have hXU : IntegrableOn X U μ :=
    hX.integrableOn.mono_set (Set.subset_univ _)
  have hYU : IntegrableOn (discreteConditionalCandidate μ B X) U μ :=
    hCandidateIntegrable.integrableOn.mono_set (Set.subset_univ _)
  have hUnionIntegral :
      ∫ ω in U, discreteConditionalCandidate μ B X ω ∂μ =
        ∫ ω in U, X ω ∂μ := by
    simpa [U, S] using
      (discrete_conditional_integral_on_union μ B X
        (discreteConditionalCandidate μ B X) S hB hDisjoint hXU hYU hAtom)
  have hUnionAE : A =ᵐ[μ] U := by
    filter_upwards [hCover] with ω hω
    apply propext
    obtain ⟨n, hωn⟩ := Set.mem_iUnion.mp hω
    have hex : ∃ k, ω ∈ B k := ⟨n, hωn⟩
    have hIndex : index ω = some n := by
      unfold index discreteAtomIndex
      rw [dite_eq_left hex]
      congr 1
      by_contra hne
      exact Set.disjoint_left.mp (hDisjoint hne) (Nat.find_spec hex) hωn
    change (ω ∈ A ↔ ω ∈ ⋃ m ∈ S, B m)
    rw [← hPreimage]
    simp only [Set.mem_preimage]
    rw [hIndex]
    constructor
    · intro hnI
      exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨hnI, hωn⟩⟩
    · intro hUω
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hUω
      obtain ⟨hmS, hωm⟩ := Set.mem_iUnion.mp hm
      have hmn : m = n := by
        by_contra hne
        exact Set.disjoint_left.mp (hDisjoint hne) hωm hωn
      simpa [S, hmn] using hmS
  calc
    ∫ ω in A, discreteConditionalCandidate μ B X ω ∂μ =
        ∫ ω in U, discreteConditionalCandidate μ B X ω ∂μ :=
      setIntegral_congr_set hUnionAE
    _ = ∫ ω in U, X ω ∂μ := hUnionIntegral
    _ = ∫ ω in A, X ω ∂μ := (setIntegral_congr_set hUnionAE).symm

end ProSto.Conditioning
