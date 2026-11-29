import ProSto.Conditioning.DiscreteConditionalCandidate

/-!
# Integrability of the discrete atom-average candidate

Source: `ch-conditionnement.tex`, discrete construction of conditional
expectation, lines 261--279. Following the displayed construction, this
module bounds the sum of the absolute atom averages weighted by atom
probabilities by the integral of `|X|`. Countable additivity for the
disjoint atoms gives summability; the integrability-on-a-countable-union
lemma then applies to the candidate, which is constant on each atom. The
course's null residual set transfers integrability from the union to the
whole probability space.

This is only the real-valued integrable branch. It does not construct the
extended-valued conditional expectation for positive non-integrable `X`.
-/

namespace ProSto.Conditioning

open MeasureTheory

/-- On each atom, the candidate takes the corresponding atom-average value. -/
theorem discreteConditionalCandidate_eq_average_on_atom
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (B : ℕ → Set Ω)
    (X : Ω → ℝ) (hDisjoint : Pairwise fun i j => Disjoint (B i) (B j))
    {n : ℕ} {ω : Ω} (hω : ω ∈ B n) :
    discreteConditionalCandidate μ B X ω = discreteAtomAverage μ B X n := by
  classical
  have hex : ∃ k, ω ∈ B k := ⟨n, hω⟩
  have hindex : discreteAtomIndex B ω = some n := by
    unfold discreteAtomIndex
    simp only [dite_eq_left hex]
    congr 1
    by_contra hne
    have hboth := Set.disjoint_left.mp (hDisjoint hne)
      (Nat.find_spec hex) hω
    exact hboth
  simp [discreteConditionalCandidate, hindex]

/-- The atom-average candidate of an integrable variable is integrable when
the measurable disjoint atoms cover the probability space up to a null set.
The proof follows the course's weighted sum of atom averages and the
countable-additivity/Tonelli argument. -/
theorem integrable_discreteConditionalCandidate
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : ℕ → Set Ω) (X : Ω → ℝ)
    (hB : ∀ n, MeasurableSet (B n))
    (hDisjoint : Pairwise fun i j => Disjoint (B i) (B j))
    (hCover : ∀ᵐ ω ∂μ, ω ∈ ⋃ n, B n)
    (hX : Integrable X μ) :
    Integrable (discreteConditionalCandidate μ B X) μ := by
  let U : Set Ω := ⋃ n, B n
  have hAbsU : IntegrableOn (fun ω => |X ω|) U μ := by
    have h := hX.norm.integrableOn.mono_set (show U ⊆ Set.univ from Set.subset_univ _)
    simpa [U, Real.norm_eq_abs] using h
  have hAbsSum : Summable (fun n => ∫ ω in B n, |X ω| ∂μ) := by
    have hhas := hasSum_integral_iUnion (fun n => hB n) hDisjoint hAbsU
    exact hhas.summable
  have hWeightBound : ∀ n,
      μ.real (B n) * |discreteAtomAverage μ B X n| ≤
        ∫ ω in B n, |X ω| ∂μ := by
    intro n
    by_cases hm : 0 < μ.real (B n)
    · have hIntegralBound :
          |∫ ω in B n, X ω ∂μ| ≤ ∫ ω in B n, |X ω| ∂μ := by
        exact abs_integral_le_integral_abs
          (μ := μ.restrict (B n)) (f := X)
      calc
        μ.real (B n) * |discreteAtomAverage μ B X n| =
            |∫ ω in B n, X ω ∂μ| := by
          rw [discreteAtomAverage, ite_eq_left hm, abs_div, abs_of_pos hm]
          field_simp
        _ ≤ ∫ ω in B n, |X ω| ∂μ := hIntegralBound
    · have hm0 : μ.real (B n) = 0 := by
        apply le_antisymm
        · exact le_of_not_gt hm
        · exact measureReal_nonneg
      simp [discreteAtomAverage, hm0]
      exact integral_nonneg fun ω => abs_nonneg (X ω)
  have hWeightNonneg : ∀ n, 0 ≤ μ.real (B n) *
      |discreteAtomAverage μ B X n| := by
    intro n
    positivity
  have hWeightSum : Summable (fun n =>
      μ.real (B n) * |discreteAtomAverage μ B X n|) :=
    Summable.of_nonneg_of_le
      hWeightNonneg
      hWeightBound hAbsSum
  have hCandidateOnAtom : ∀ n, IntegrableOn
      (discreteConditionalCandidate μ B X) (B n) μ := by
    intro n
    have hconst : IntegrableOn (fun _ : Ω => discreteAtomAverage μ B X n)
        (B n) μ := integrableOn_const
    apply (integrableOn_congr_fun
      (fun ω hω => discreteConditionalCandidate_eq_average_on_atom
        μ B X hDisjoint hω) (hB n)).2
    exact hconst
  have hNormIntegral : ∀ n,
      (∫ ω in B n, ‖discreteConditionalCandidate μ B X ω‖ ∂μ) =
        μ.real (B n) * |discreteAtomAverage μ B X n| := by
    intro n
    calc
      ∫ ω in B n, ‖discreteConditionalCandidate μ B X ω‖ ∂μ =
          ∫ ω in B n, ‖discreteAtomAverage μ B X n‖ ∂μ := by
        apply setIntegral_congr_ae (hB n)
        filter_upwards [] with ω hω
        rw [discreteConditionalCandidate_eq_average_on_atom μ B X hDisjoint hω]
      _ = μ.real (B n) * |discreteAtomAverage μ B X n| := by
        rw [setIntegral_const]
        simp [Real.norm_eq_abs, smul_eq_mul]
  have hNormSum : Summable (fun n =>
      ∫ ω in B n, ‖discreteConditionalCandidate μ B X ω‖ ∂μ) := by
    convert hWeightSum using 1
    ext n
    exact hNormIntegral n
  have hOnUnion : IntegrableOn (discreteConditionalCandidate μ B X) U μ := by
    apply integrableOn_iUnion_of_summable_integral_norm hCandidateOnAtom
    simpa [U] using hNormSum
  have hUnionAE : U =ᵐ[μ] Set.univ := by
    filter_upwards [hCover] with ω hω
    simp [U, hω]
  have hOnUniv : IntegrableOn (discreteConditionalCandidate μ B X)
      Set.univ μ := (integrableOn_congr_set_ae hUnionAE).mp hOnUnion
  simpa [IntegrableOn, Measure.restrict_univ] using hOnUniv

end ProSto.Conditioning
