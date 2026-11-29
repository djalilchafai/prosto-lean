import ProSto.Poisson.CtmcActualFiniteRunExponentialLaw

/-! Finite actual jump-history laws depend only on the initial law and Q.
Repeated jump states and absorbing rows have zero finite-prefix mass. -/
open MeasureTheory ProbabilityTheory Set Classical
open scoped ENNReal
set_option autoImplicit false
noncomputable section
namespace ProSto.Poisson
open ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

def sourceCtmcGeneratorPrefixLaw (ν : E → ℝ≥0∞) (Q : E → E → ℝ) (x : ℕ → E) (r : ℕ) :
    Measure (Fin r → ℝ) :=
  if ∀ j,j < r → x (j+1) ≠ x j then
    (ν (x 0) * ∏ j : Fin r, ENNReal.ofReal (- Q (x j.val) (x (j.val+1)) / Q (x j.val) (x j.val))) •
      Measure.pi (fun j : Fin r => expMeasure (- Q (x j.val) (x j.val)))
  else 0

theorem sourceCtmcFiniteJumpStateEvent_empty_of_repeat (x : ℕ → E) (r : ℕ)
    (j : ℕ) (hj : j < r) (he : x (j+1) = x j) : sourceCtmcFiniteJumpStateEvent x r = ∅ := by
  ext z
  simp only [Set.mem_empty_iff_false,iff_false]
  intro hz
  obtain ⟨u,hu,hxu⟩ := hz j (by omega)
  obtain ⟨v,hv,hxv⟩ := hz (j+1) (by omega)
  have hne := sourceCtmcEmbeddedIndex_next_state_ne z j u v hu hv
  exact hne ((hxv.trans he).trans hxu.symm)

theorem sourceCtmc_transition_offdiag_zero_of_diag_one (K : E → E → ℝ≥0∞)
    (hK : ∀ x,∑' y,K x y = 1) (x : E) (hx : K x x = 1) (y : E) (hy : y ≠ x) : K x y = 0 := by
  apply le_antisymm _ bot_le
  calc
    K x y ≤ ∑' z, if z = x then 0 else K x z := by
      simpa only [ite_eq_right hy] using (ENNReal.le_tsum (f := fun z => if z = x then 0 else K x z) y :
        (if y = x then 0 else K x y) ≤ ∑' z, if z = x then 0 else K x z)
    _ = 0 := by rw [sourceCtmc_off_diagonal_sum K hK x,hx,tsub_self]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The complete finite actual jump-state/holding-duration prefix measure
is a function of the original initial law and the generator alone. -/
theorem sourceCtmc_actual_generator_prefix_law (S : SourceMarkovProcess Ω E)
    (A : E × ℕ → Ω → ℝ) (hA : ∀ q,Measurable (A q)) (rate : E → ℝ) (hr : ∀ x,0 < rate x)
    (hlaw : ∀ q,HasLaw (A q) (expMeasure (rate q.1)) S.measure) (hi : iIndepFun A S.measure)
    (hZA : IndepFun S.trajectory (fun ω q => A q ω) S.measure)
    (hnonexplosion : ∀ᵐ ω ∂S.measure,
      nonExplosionTotalTime (sourceCtmcHolding (fun k ω => S.trajectory ω k) A) ω = ∞)
    (x : ℕ → E) (r : ℕ) :
    (S.measure.restrict (S.trajectory ⁻¹' sourceCtmcFiniteJumpStateEvent x r)).map
      (sourceCtmcActualDurationVector S A r) =
      sourceCtmcGeneratorPrefixLaw S.initialLaw (sourceCtmcGenerator rate S.transition) x r := by
  by_cases hxy : ∀ j,j < r → x (j+1) ≠ x j
  · by_cases hn : ∀ j,j < r → S.transition (x j) (x j) < 1
    · rw [sourceCtmc_actual_finite_run_exponential_law S A hA rate hr hlaw hi hZA hnonexplosion x r hxy hn]
      unfold sourceCtmcGeneratorPrefixLaw
      rw [ite_eq_left hxy]
      congr 1
      apply congrArg (fun c : ℝ≥0∞ => S.initialLaw (x 0) * c)
      apply Finset.prod_congr rfl
      intro j _
      have he := sourceCtmcGenerator_exit_destination rate hr S.transition S.transition_row_sum (x j.val)
        (hn j.val j.isLt) (x (j.val+1)) (hxy j.val j.isLt)
      simpa only [sourceCtmcDiscreteExitMeasure_singleton] using he
    · push_neg at hn
      obtain ⟨j,hjr,hnot⟩ := hn
      have hle : S.transition (x j) (x j) ≤ 1 := by rw [← S.transition_row_sum (x j)]; exact ENNReal.le_tsum (x j)
      have hdiag : S.transition (x j) (x j) = 1 := le_antisymm hle hnot
      have hoff := sourceCtmc_transition_offdiag_zero_of_diag_one S.transition S.transition_row_sum
        (x j) hdiag (x (j+1)) (hxy j hjr)
      have hQ : sourceCtmcGenerator rate S.transition (x j) (x j) = 0 :=
        (sourceCtmcGenerator_diagonal_zero_iff rate hr S.transition S.transition_row_sum (x j)).mpr hdiag
      have hprod : (∏ i : Fin r, ENNReal.ofReal
          (-sourceCtmcGenerator rate S.transition (x i.val) (x (i.val+1)) /
            sourceCtmcGenerator rate S.transition (x i.val) (x i.val))) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ (⟨j,hjr⟩ : Fin r))
        simp [hQ]
      have hraw := sourceCtmc_actual_finite_run_mixture S A hA rate hr hlaw hi hZA hnonexplosion x r hxy
      have hzero (m : Fin r → ℕ) :
          (S.initialLaw (x 0) * ∏ k ∈ Finset.range r,
            (S.transition (x k) (x k) ^ sourceCtmcExtendRunCounts m k * S.transition (x k) (x (k+1)))) = 0 := by
        have hp : (∏ k ∈ Finset.range r,
            (S.transition (x k) (x k) ^ sourceCtmcExtendRunCounts m k * S.transition (x k) (x (k+1)))) = 0 := by
          apply Finset.prod_eq_zero (Finset.mem_range.mpr hjr)
          rw [hoff,mul_zero]
        rw [hp,mul_zero]
      simp_rw [hzero,zero_smul] at hraw
      simpa [sourceCtmcGeneratorPrefixLaw,hxy,hprod] using hraw
  · push_neg at hxy
    obtain ⟨j,hjr,he⟩ := hxy
    have hfalse : ¬ ∀ j,j < r → x (j+1) ≠ x j := by
      intro h
      exact h j hjr he
    rw [sourceCtmcFiniteJumpStateEvent_empty_of_repeat x r j hjr he]
    simp [sourceCtmcGeneratorPrefixLaw,hfalse]

end ProSto.Poisson
