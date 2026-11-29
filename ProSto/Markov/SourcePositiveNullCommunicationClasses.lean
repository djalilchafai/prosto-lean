import ProSto.Markov.SourceClosedClassReductions
import ProSto.Markov.SourcePositiveNullInvariantMeasures

/-! Comparing first positive returns under restriction to a closed class,
without any global irreducibility hypothesis, French lines 1935 and 1952. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

private theorem restricted_class_return_mean (K : E → E → ℝ≥0∞) (hr : ∀ z, ∑' y,K z y=1)
    (C : Set E) (closed : ∀ u∈C, ∀ v, v∉C → K u v=0)
    (hC : ∀ z,∑' y,sourceRestrictedKernel K C z y=1) (x : C) :
    canonicalMeanReturnTime (sourceRestrictedKernel K C) hC x=canonicalMeanReturnTime K hr x := by
  let q := actualReturnKilledMarginal K hr (x:E)
  let q' := actualReturnKilledMarginal (sourceRestrictedKernel K C) hC x
  have outside (n : ℕ) (y : E) (hy : y ∉ C) : q n y=0 := by
    apply measure_mono_null (s := visitBeforeReturnEvent (fun n (ω : ℕ → E) => ω n) (actualFirstReturn (x:E)) n y)
      (t := {ω : ℕ → E | ω n=y}) (fun ω hw => hw.2)
    exact (canonicalSourceLawFrom_marginal K hr x n y).trans
      (sourceKernel_power_zero_outside K C closed x x.prop n y hy)
  have eqn (n : ℕ) (y : C) : q' n y = q n y := by
    induction n generalizing y with
    | zero => simp [q,q',actualReturnKilledMarginal_zero,Subtype.ext_iff]
    | succ n ih =>
      dsimp only [q',q]
      rw [actualReturnKilledMarginal_succ,actualReturnKilledMarginal_succ]
      by_cases hy : y=x
      · simp [hy]
      · have hne : (y:E)≠x := fun e => hy (Subtype.ext e)
        simp only [hy,hne,ite_false]
        change (∑' z : C,K z y * q' n z) = ∑' z : E,K z y * q n z
        simp_rw [ih]
        exact tsum_subtype_eq_of_support_subset (s:=C) (f:=fun z : E => K z y * q n z) (fun z hz => by
          by_contra hn
          exact hz (by simp [outside n z hn]))
  have occ (z : C) : canonicalReturnOccupationWeight (sourceRestrictedKernel K C) hC x z =
      canonicalReturnOccupationWeight K hr x z :=
    (meanVisits_eq_tsum_actualReturnKilledMarginal _ _ _ _).trans
      ((tsum_congr (fun n => eqn n z)).trans (meanVisits_eq_tsum_actualReturnKilledMarginal _ _ _ _).symm)
  rw [canonicalMeanReturnTime_eq_tsum,canonicalMeanReturnTime_eq_tsum]
  simp_rw [occ]
  apply tsum_subtype_eq_of_support_subset
  intro z hz
  by_contra hn
  apply hz
  rw [canonicalReturnOccupationWeight,meanVisits_eq_tsum_actualReturnKilledMarginal]
  exact ENNReal.tsum_eq_zero.mpr (fun n => outside n z hn)

theorem positive_and_null_recurrence_class_properties (K : E → E → ℝ≥0∞) (hr : ∀ z, ∑' y,K z y=1)
    {x y : E} (hxy : sourceKernelCommunicates K x y) :
    (chapterPositiveRecurrent K hr x ↔ chapterPositiveRecurrent K hr y) ∧
    (chapterNullRecurrent K hr x ↔ chapterNullRecurrent K hr y) := by
  have hrec := sourceStateRecurrent_iff_communicates K hr hxy
  by_cases hx : sourceStateRecurrent K hr x
  · let C := sourceCommunicationClass K x
    have hclass : sourceIsRecurrenceClass K hr C :=
      ⟨⟨x,rfl⟩,fun z hz => (sourceStateRecurrent_iff_communicates K hr hz).mp hx⟩
    have closed := (closedSet_iff_no_exit_edge K hr C).mp ((source_recurrenceClass_criterion_and_closed K hr C).2 hclass)
    obtain ⟨hc,hi,hrc,_,_⟩ := recurrence_class_reduces_to_case_one K hr C hclass
    let u : C := ⟨x,sourceCommunicationClass_self K x⟩
    let v : C := ⟨y,hxy⟩
    have hp := canonicalMeanReturnTime_lt_top_iff _ hc hi.2 u v (hrc u) (hrc v)
    have hn := canonicalMeanReturnTime_eq_top_iff _ hc hi.2 u v (hrc u) (hrc v)
    rw [restricted_class_return_mean K hr C closed hc u,restricted_class_return_mean K hr C closed hc v] at hp hn
    simpa only [chapterPositiveRecurrent,chapterNullRecurrent,hx,hrec.mp hx,true_and] using And.intro hp hn
  · simp [chapterPositiveRecurrent,chapterNullRecurrent,hx,mt hrec.mpr hx]

end ProSto.Markov
