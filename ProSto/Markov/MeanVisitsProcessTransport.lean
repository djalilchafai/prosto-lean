import ProSto.Markov.MeanVisitsBeforeReturnComplete
import ProSto.Markov.GeneralProcessMarkovToPathLaw

/-!
# Transport of actual-return occupation to a source process

Source: `ch-markov.tex:rec-mux-inv`, with the course's finite-history Markov
definition. The source process may live on any probability space. Its actual
first return is composed with its trajectory map, and its mean occupation is
proved equal to the canonical weight. The path-law equality is derived from
the primitive conditional Markov rule, rather than assumed.
-/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E]
  [MeasurableSpace E] [MeasurableSingletonClass E]

omit [Countable E] in
/-- Measurability needed for the actual change-of-variables integral. -/
theorem measurable_visitsBefore_actualFirstReturn (x y : E) :
    Measurable (visitsBeforeReturn (fun n ω => ω n) (actualFirstReturn x) y) := by
  classical
  apply Measurable.tsum
  intro n
  exact Measurable.ite
    ((measurableSet_before_actualFirstReturn x n).inter
      ((measurableSet_singleton y).preimage (measurable_pi_apply n)))
    measurable_const measurable_const

/-- Expected occupation for any source Markov process agrees with that of
the chain constructed from its stochastic rows and its deterministic initial
state. This transports all weight conclusions in the preceding complete
canonical theorem without an additional chain identity hypothesis. -/
theorem generalProcess_meanVisits_eq_canonical [DecidableEq E]
    (X : Ω → ℕ → E) (hX : Measurable X)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x : E)
    (hInitial : ∀ y, μ {ω | X ω 0 = y} = if y = x then 1 else 0)
    (hMarkov : ∀ (n : ℕ) (a : Fin (n + 1) → E) (y : E),
      μ {ω | ∀ i : Fin (n + 1), X ω i.val = a i} ≠ 0 →
        μ {ω | (∀ i : Fin (n + 1), X ω i.val = a i) ∧ X ω (n + 1) = y} /
          μ {ω | ∀ i : Fin (n + 1), X ω i.val = a i} = K (a (Fin.last n)) y)
    (y : E) :
    meanVisitsBeforeReturn μ (fun n ω => X ω n)
      (fun ω => actualFirstReturn x (X ω)) y =
    meanVisitsBeforeReturn (canonicalSourceLawFrom K hK x).measure
      (fun n ω => ω n) (actualFirstReturn x) y := by
  classical
  let L := canonicalSourceLawFrom K hK x
  have hInit : ∀ y, μ {ω | X ω 0 = y} = L.initialLaw y := by
    intro y
    by_cases hy : y = x <;>
      simpa [L, canonicalSourceLawFrom, canonicalSourceLaw, hy] using hInitial y
  have hEq := generalProcess_map_eq_constructCm_of_markovCondition X hX μ
    L.initialLaw L.initialLaw_sum K hK hInit hMarkov x
  unfold meanVisitsBeforeReturn
  change (∫⁻ ω, visitsBeforeReturn (fun n ω => ω n)
      (actualFirstReturn x) y (X ω) ∂μ) = _
  rw [← lintegral_map (measurable_visitsBefore_actualFirstReturn x y) hX, hEq]
  rfl

end ProSto.Markov
