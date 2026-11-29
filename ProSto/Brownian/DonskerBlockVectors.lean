import ProSto.Brownian.DonskerDisjointBlockIndependence

/-! Original independent increment rows indexed by an ordered observation
schedule. Floors may coincide, producing genuine empty blocks. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Brownian

theorem donskerBlockSum_eq_Ico {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ)
    (s t : ℝ≥0) (ω : Ω) :
    donskerBlockSum X n s t ω =
      ∑ k ∈ Finset.Ico (donskerFloorClock n s) (donskerFloorClock n t), X k ω :=
  (Finset.sum_Ico_eq_sum_range (fun k => X k ω) (donskerFloorClock n s) (donskerFloorClock n t)).symm

theorem donskerBlockSum_eq_sub {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ)
    (s t : ℝ≥0) (hst : s ≤ t) (ω : Ω) :
    donskerBlockSum X n s t ω = (∑ k ∈ Finset.range (donskerFloorClock n t), X k ω) -
      (∑ k ∈ Finset.range (donskerFloorClock n s), X k ω) := by
  rw [donskerBlockSum_eq_Ico]
  exact Finset.sum_Ico_eq_sub _ (donskerFloorClock_mono n hst)

theorem donsker_ordered_block_sets_disjoint {k : ℕ} (u : Fin (k+1) → ℝ≥0)
    (hu : Monotone u) (n : ℕ) :
    Pairwise (fun i j : Fin k => Disjoint
      (Finset.Ico (donskerFloorClock n (u i.castSucc)) (donskerFloorClock n (u i.succ)))
      (Finset.Ico (donskerFloorClock n (u j.castSucc)) (donskerFloorClock n (u j.succ)))) := by
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro a hai haj
  simp only [Finset.mem_Ico] at hai haj
  rcases lt_or_gt_of_ne hij with h | h
  · have hs : i.succ ≤ j.castSucc := by exact_mod_cast h
    have hh := donskerFloorClock_mono n (hu hs)
    omega
  · have hs : j.succ ≤ i.castSucc := by exact_mod_cast h
    have hh := donskerFloorClock_mono n (hu hs)
    omega

theorem donsker_increment_row_independent {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X P)
    (heq : ∀ n, IdentDistrib (X n) (X 0) P P)
    {k : ℕ} (u : Fin (k+1) → ℝ≥0) (hu : Monotone u) (v : ℝ) (n : ℕ) :
    iIndepFun (fun i : Fin k => fun ω =>
      donskerBlockSum X n (u i.castSucc) (u i.succ) ω / Real.sqrt ((n : ℝ)*v)) P := by
  have hh := donsker_disjoint_sums_independent P X hm hi heq
    (fun i : Fin k => Finset.Ico (donskerFloorClock n (u i.castSucc)) (donskerFloorClock n (u i.succ)))
    (donsker_ordered_block_sets_disjoint u hu n)
  have hd := hh.comp (fun _ y => y / Real.sqrt ((n : ℝ)*v)) (fun _ => by fun_prop)
  simpa only [Function.comp_def, donskerBlockSum_eq_Ico] using hd

end ProSto.Brownian
