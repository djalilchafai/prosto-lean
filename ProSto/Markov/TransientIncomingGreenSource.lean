import ProSto.Markov.SourceMarkovGHOriginalSpace

/-! One table assertion, ch-markov.tex:847, right-hand cell:
for a transient target x and any starting state y,
G*(y,x) = rho(y,x)/(1-rho(x,x)) < infinity.
The diagonal specialization is guarded by the same transience hypothesis.
All canonical path marginals and first-hit strong Markov data are derived. -/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

/-- Exact incoming Green quotient for any starting state and transient target.
No irreducibility, off-diagonal premise, or supplied probabilistic interface. -/
theorem canonical_transient_incomingGreen_source
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' w, K z w = 1) (x y : E)
    (hx : canonicalReturnProbability K hK x x < 1) :
    kernelGreenPotentialStar K y x = canonicalReturnProbability K hK y x /
      (1-canonicalReturnProbability K hK x x) ∧
    kernelGreenPotentialStar K y x < ∞ := by
  have hdiag := kernelGreenPotential_eq_geometric_return_mean K
    (fun z => (canonicalSourceLawFrom K hK z).measure) actualFirstReturn x
    (canonicalSourceLawFrom K hK x).probability actualFirstReturn_isFirstHitFamily
    (canonicalSourceLawFrom_strongMarkovAtActualFirstHit K hK)
    (canonicalSourceLawFrom_marginal K hK) hx
  change kernelGreenPotential K x x = (1-canonicalReturnProbability K hK x x)⁻¹ at hdiag
  have hfactor := kernelGreenPotentialStar_eq_kernelGreenPotential_mul_hitProbability K
    (fun z => (canonicalSourceLawFrom K hK z).measure) actualFirstReturn
    (canonicalSourceLawFrom_marginal K hK) actualFirstReturn_isFirstHitFamily
    (canonicalSourceLawFrom_strongMarkovAtActualFirstHit K hK) y x
  change kernelGreenPotentialStar K y x = kernelGreenPotential K x x *
    canonicalReturnProbability K hK y x at hfactor
  have heq : kernelGreenPotentialStar K y x = canonicalReturnProbability K hK y x /
      (1-canonicalReturnProbability K hK x x) := by
    rw [hfactor, hdiag, div_eq_mul_inv, mul_comm]
  refine ⟨heq, ?_⟩
  rw [heq]
  exact ENNReal.div_lt_top
    (ne_of_lt (lt_of_le_of_lt (canonicalReturnProbability_le_one K hK y x) ENNReal.one_lt_top))
    (ne_of_gt (tsub_pos_iff_lt.mpr hx))

private theorem transientIncoming_afterZero_measurable (x : E) :
    Measurable (pathVisitCountAfterZero x) := by
  unfold pathVisitCountAfterZero
  apply Measurable.tsum
  intro n
  exact Measurable.ite ((measurableSet_singleton x).preimage (measurable_pi_apply (n+1)))
    measurable_const measurable_const

/-- The table assertion on the original arbitrary sample space. The numerator
is its actual positive-hit event probability; the Green potential is also the
actual positive-time occupation expectation. Starting at y is the source P^y
convention, not a trajectory-law assumption. -/
theorem sourceMarkov_transient_incomingGreen_source
    {Ω : Type*} [MeasurableSpace Ω] (S : SourceMarkovProcess Ω E) (x y : E)
    (hstart : S.initialLaw = fun z => if z=y then 1 else 0)
    (hx : canonicalReturnProbability S.transition S.transition_row_sum x x < 1) :
    (∫⁻ ω, pathVisitCountAfterZero x (S.trajectory ω) ∂S.measure) =
      kernelGreenPotentialStar S.transition y x ∧
    kernelGreenPotentialStar S.transition y x =
      S.measure {ω | ∃ n : ℕ, 0<n ∧ S.trajectory ω n=x} /
        (1-canonicalReturnProbability S.transition S.transition_row_sum x x) ∧
    kernelGreenPotentialStar S.transition y x < ∞ := by
  have hc := canonical_transient_incomingGreen_source S.transition S.transition_row_sum x y hx
  refine ⟨?_, ?_, hc.2⟩
  · have hi := lintegral_map (μ := S.measure) (transientIncoming_afterZero_measurable x)
      S.measurable_trajectory
    rw [sourceMarkov_pointStart_pathLaw S S.transition S.transition_row_sum y hstart rfl] at hi
    rw [← hi]
    exact pathGreenPotentialStar_eq_kernelGreenPotentialStar S.transition
      (fun z => (canonicalSourceLawFrom S.transition S.transition_row_sum z).measure)
      (canonicalSourceLawFrom_marginal S.transition S.transition_row_sum) y x
  · rw [hc.1]
    have hp := sourceMarkov_positiveHit_probability S S.transition S.transition_row_sum y hstart rfl x
    change S.measure {ω | ∃ n : ℕ, 0<n ∧ S.trajectory ω n=x} = _ at hp
    rw [hp]

end ProSto.Markov
