import Mathlib

/-! Mutual independence from actual increasing past fields. This elementary
finite-intersection induction will be applied to the derived embedding-step
law and next-past measurability, not assumed as an embedding hypothesis.
-/

open MeasureTheory ProbabilityTheory Set

noncomputable section
namespace ProSto.Basics

theorem iidRealLIL_sequential_independence {Ω V : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace V] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : ℕ → MeasurableSpace Ω) (hF : Monotone F) (X : ℕ → Ω → V)
    (hm : ∀ n, Measurable[F (n+1)] (X n))
    (hi : ∀ n, Indep (MeasurableSpace.comap (X n) inferInstance) (F n) P) :
    iIndepFun X P := by
  apply (iIndepFun_iff _ _ _).mpr
  intro S
  induction S using Finset.induction_on_max with
  | empty =>
      intro s hs
      simp
  | insert a S hmax ih =>
      intro s hs
      have ha : a ∉ S := fun h => (lt_irrefl a) (hmax a h)
      have hsa := hs a (Finset.mem_insert_self a S)
      have hprev : MeasurableSet[F a] (⋂ i ∈ S, s i) := by
        apply MeasurableSet.iInter
        intro i
        apply MeasurableSet.iInter
        intro hiS
        exact hF (Nat.succ_le_of_lt (hmax i hiS)) _
          ((hm i).comap_le _ (hs i (Finset.mem_insert_of_mem hiS)))
      have he : (⋂ i ∈ insert a S, s i) = s a ∩ (⋂ i ∈ S, s i) := by ext ω; simp
      rw [he, Finset.prod_insert ha, (Indep_iff _ _ P).mp (hi a) _ _ hsa hprev,
        ih (fun i hiS => hs i (Finset.mem_insert_of_mem hiS))]

end ProSto.Basics
