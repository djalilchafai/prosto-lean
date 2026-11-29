import ProSto.Brownian.EnglishStrongLawBlockFields
import ProSto.Brownian.EnglishBrownianNaturalZeroStartCompanion

/-! Independent unit-interval increment fields and their actual tail
zero–one law on the original probability space. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem english_strong_law_unit_fields_independent {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → Fin 1 → ℝ)
    (hB : IsFrenchSourceBrownian 1 P B) :
    let G := englishBrownianUnitField (fun t ω => B t ω 0)
    iIndep G P ∧ ∀ A : Set Ω, MeasurableSet[limsup G atTop] A → P A = 0 ∨ P A = 1 := by
  classical
  let F := Filtration.natural B (fun r => (hB.measurable r).stronglyMeasurable)
  let G := englishBrownianUnitField (fun t ω => B t ω 0)
  let : MeasurableSpace Ω := mΩ
  have hbefore (k n : ℕ) (hk : k < n) : G k ≤ F n := by
    apply iSup_le
    intro u
    have he : (k:ℝ≥0)+u ≤ n := (add_le_add_right u.property (k:ℝ≥0)).trans (by exact_mod_cast hk)
    have had (t : ℝ≥0) (ht : t ≤ n) : Measurable[F n] (fun ω => B t ω 0) :=
      (measurable_pi_apply 0).comp (((Filtration.stronglyAdapted_natural
        (fun r => (hB.measurable r).stronglyMeasurable) t).measurable).mono (F.mono ht) le_rfl)
    exact ((had _ he).sub (had _ (by exact_mod_cast hk.le))).comap_le
  have hafter (n : ℕ) : Indep (G n) (F n) P := by
    apply indep_of_indep_of_le_left (hB.shifted_future_independent_natural n)
    apply iSup_le
    intro u
    let e := fun p : ℝ≥0 → Fin 1 → ℝ => p u 0
    have hm : Measurable e := (measurable_pi_apply 0).comp (measurable_pi_apply _)
    simpa only [e,MeasurableSpace.comap_comp,Function.comp_def,sourceShiftedBrownian,Pi.sub_apply]
      using (MeasurableSpace.comap_mono (g := fun ω t => sourceShiftedBrownian B n t ω) hm.comap_le)
  have hi : iIndep G P := by
    apply (iIndep_iff G P).mpr
    intro I
    induction I using Finset.induction_on_max with
    | empty => simp
    | insert n I less ih =>
      intro A hm
      have hn : n ∉ I := fun hn => (less n hn).false
      have hsub (i : ℕ) (h : i ∈ I) := hm i (Finset.mem_insert_of_mem h)
      have hI : MeasurableSet[F n] (⋂ i ∈ I, A i) := MeasurableSet.biInter (to_countable _)
        fun i h => hbefore i n (less i h) _ (hsub i h)
      rw [Finset.set_biInter_insert,Finset.prod_insert hn,
        (Indep_iff _ _ _).mp (hafter n) _ _ (hm n (Finset.mem_insert_self n I)) hI,ih hsub]
  exact ⟨hi,fun A h => measure_zero_or_one_of_measurableSet_limsup_atTop
    (fun n => (hbefore n (n+1) (Nat.lt_succ_self n)).trans (F.le _)) hi h⟩

end ProSto.Brownian
