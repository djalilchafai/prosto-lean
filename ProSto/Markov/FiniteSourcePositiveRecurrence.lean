import ProSto.Markov.CommunicationClassesFullSourceTheorem
import ProSto.Markov.InvariantProbabilityPositiveRecurrence

/-! Source `rec-fini` clause (i): finite recurrent classes have finite actual
mean return even inside a reducible ambient finite chain. -/
open MeasureTheory Set Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

/-- Actual return occupation is supported by the recurrent communication
class because its actual trajectory stays there almost surely. -/
theorem sourceRecurrent_occupation_zero_outside (K : E → E → ℝ≥0∞)
    (hK : ∀ z,∑' y,K z y=1) (x : E) (hx : sourceStateRecurrent K hK x)
    (y : E) (hy : y∉sourceCommunicationClass K x) :
    canonicalReturnOccupationWeight K hK x y=0 := by
  have hae : (fun ω : ℕ → E => visitsBeforeReturn (fun n ω => ω n) (actualFirstReturn x) y ω)
      =ᵐ[(canonicalSourceLawFrom K hK x).measure] fun _ => (0 : ℝ≥0∞) := by
    filter_upwards [sourceRecurrentClass_stays_ae K hK x hx x (sourceCommunicationClass_self K x)] with ω hω
    unfold visitsBeforeReturn
    apply ENNReal.tsum_eq_zero.mpr
    intro n
    have hne : ω n≠y := fun hn => hy (hn ▸ hω n)
    simp [hne]
  unfold canonicalReturnOccupationWeight meanVisitsBeforeReturn
  rw [lintegral_congr_ae hae,lintegral_zero]

/-- Every recurrent excursion has finite expected visits at each state;
back-accessibility inside the class is derived, not assumed globally. -/
theorem sourceRecurrent_occupation_finite (K : E → E → ℝ≥0∞)
    (hK : ∀ z,∑' y,K z y=1) (x : E) (hx : sourceStateRecurrent K hK x) (y : E) :
    canonicalReturnOccupationWeight K hK x y<⊤ := by
  let L := canonicalSourceLawFrom K hK x
  let μ := canonicalReturnOccupationWeight K hK x
  have hnorm : μ x=1 := sourceChain_meanVisits_self L x (canonicalSourceLawFrom_initial_self K hK x)
  by_cases hy : y∈sourceCommunicationClass K x
  · by_cases he : x=y
    · subst y
      change μ x<⊤
      rw [hnorm]
      exact ENNReal.one_lt_top
    · obtain ⟨n,_,hn⟩ := (hy.resolve_left he).2
      have hbound := subinvariantWeight_mul_kernelPower_le K μ
        (sourceChain_meanVisits_subinvariant L x (canonicalSourceLawFrom_initial_self K hK x)) n y x
      rw [hnorm] at hbound
      apply lt_top_iff_ne_top.mpr
      intro htop
      change μ y=⊤ at htop
      rw [htop,ENNReal.top_mul (ne_of_gt hn)] at hbound
      exact (not_le_of_gt ENNReal.one_lt_top) hbound
  · rw [sourceRecurrent_occupation_zero_outside K hK x hx y hy]
    exact ENNReal.zero_lt_top

/-- Finitely many finite excursion occupations sum to a finite actual mean
positive return time, without ambient irreducibility. -/
theorem finite_source_recurrent_meanReturn_lt_top [Finite E]
    (K : E → E → ℝ≥0∞) (hK : ∀ z,∑' y,K z y=1)
    (x : E) (hx : sourceStateRecurrent K hK x) : canonicalMeanReturnTime K hK x<⊤ := by
  let := Fintype.ofFinite E
  rw [canonicalMeanReturnTime_eq_tsum,tsum_fintype]
  exact ENNReal.sum_lt_top.mpr (fun y _ => sourceRecurrent_occupation_finite K hK x hx y)

/-- A canonical ambient invariant probability supported by each recurrent
class, constructed from the actual finite return occupation. -/
theorem finite_source_recurrent_normalizedOccupation [Finite E]
    (K : E → E → ℝ≥0∞) (hK : ∀ z,∑' y,K z y=1)
    (x : E) (hx : sourceStateRecurrent K hK x) :
    InvariantENNWeight K (normalizedReturnOccupation K hK x) ∧
      (∑' y,normalizedReturnOccupation K hK x y)=1 ∧
      ∀ y,y∉sourceCommunicationClass K x → normalizedReturnOccupation K hK x y=0 := by
  have hp := normalizedReturnOccupation_invariant_probability K hK x
    ((sourceStateRecurrent_iff_actual_return K hK x).mp hx)
    (finite_source_recurrent_meanReturn_lt_top K hK x hx)
  refine ⟨hp.1,hp.2,?_⟩
  intro y hy
  simp [normalizedReturnOccupation,sourceRecurrent_occupation_zero_outside K hK x hx y hy]

end ProSto.Markov
