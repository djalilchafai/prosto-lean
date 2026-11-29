import ProSto.Brownian.EnglishBrownianInitialModels

/-! A genuine anticipative shift of the constructed source Wiener process.
It satisfies the English definition but violates the separate French clause.
This does not refute the true weak-English centering equivalence. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem englishBrownianAnticipative_not_initialIndependent (d : ℕ) (i : Fin d) :
    ¬ SourceInitialCenteredIndependent (brownianSourceVectorProbability d)
      (englishBrownianAnticipative d) := by
  intro hi
  have hh := (hi 1 (fun _ => 1)).comp
    (measurable_pi_apply i) ((measurable_pi_apply i).comp (measurable_pi_apply (0 : Fin 1)))
  have he0 : (fun ω => englishBrownianAnticipative d 0 ω i) =ᵐ[brownianSourceVectorProbability d]
      (fun ω => -brownianSourceVectorModel d 1 ω i) := by
    filter_upwards [brownianSourceVectorModel_zero_ae d] with ω hω
    simp [englishBrownianAnticipative,hω]
  have he1 : (fun ω => sourceCenteredProcess (englishBrownianAnticipative d) 1 ω i)
      =ᵐ[brownianSourceVectorProbability d] (fun ω => brownianSourceVectorModel d 1 ω i) := by
    filter_upwards [brownianSourceVectorModel_zero_ae d] with ω hω
    simp [sourceCenteredProcess,englishBrownianAnticipative,hω]
  have hind : IndepFun (fun ω => -brownianSourceVectorModel d 1 ω i)
      (fun ω => brownianSourceVectorModel d 1 ω i) (brownianSourceVectorProbability d) :=
    hh.congr he0 he1
  have hm : MemLp (fun ω => brownianSourceVectorModel d 1 ω i) 2 (brownianSourceVectorProbability d) :=
    ((brownianSourceVectorModel_jointGaussian d).hasGaussianLaw_eval (i,1)).memLp_two
  have hc := hind.covariance_eq_zero hm.neg hm
  have hv := brownianSourceVectorModel_covariance d i i 1 1
  change covariance (-(fun ω => brownianSourceVectorModel d 1 ω i))
    (fun ω => brownianSourceVectorModel d 1 ω i) (brownianSourceVectorProbability d) = 0 at hc
  rw [covariance_neg_left] at hc
  simp only [ite_true, min_self, NNReal.coe_one] at hv
  linarith

theorem englishBrownianAnticipative_notFrench (d : ℕ) (i : Fin d) :
    ¬ IsFrenchSourceBrownian d (brownianSourceVectorProbability d) (englishBrownianAnticipative d) :=
  fun h => englishBrownianAnticipative_not_initialIndependent d i h.initial_independent

theorem englishBrownian_initial_independence_source_counterexample :
    IsEnglishSourceBrownian 1 (brownianSourceVectorProbability 1) (englishBrownianAnticipative 1) ∧
    ¬ IsFrenchSourceBrownian 1 (brownianSourceVectorProbability 1) (englishBrownianAnticipative 1) ∧
    IsFrenchSourceBrownian 1 (brownianSourceVectorProbability 1)
      (sourceCenteredProcess (englishBrownianAnticipative 1)) :=
  ⟨englishBrownianAnticipative_isEnglish 1, englishBrownianAnticipative_notFrench 1 0,
    (englishBrownianAnticipative_isEnglish 1).center_isFrench⟩
end ProSto.Brownian
