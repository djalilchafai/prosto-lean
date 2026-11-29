import ProSto.Brownian.DonskerIncrementFiniteDimensional
import ProSto.Brownian.DonskerCumulative

/-! The continuous cumulative-sum map turns the TLC block vector into
all of the printed (as yet uninterpolated) position coordinates. -/
open MeasureTheory ProbabilityTheory Filter WithLp
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Brownian

theorem donsker_partial_fdd {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X P)
    (heq : ∀ n, IdentDistrib (X n) (X 0) P P) (hL2 : MemLp (X 0) 2 P)
    (hc : (∫ ω, X 0 ω ∂P) = 0) (hv : 0 < Var[X 0; P])
    (Q : Measure Ω') [IsProbabilityMeasure Q] (B : ℝ≥0 → Ω' → ℝ)
    (hB : IsBrownianReal B Q) (hBm : ∀ t, Measurable (B t))
    {k : ℕ} (u : Fin (k+1) → ℝ≥0) (hu : StrictMono u) (hu0 : u 0 = 0) :
    TendstoInDistribution (fun n ω => toLp 2 (fun i : Fin k =>
      (∑ j ∈ Finset.range (donskerFloorClock n (u i.succ)), X j ω) /
        Real.sqrt ((n : ℝ)*Var[X 0; P]))) atTop
      (fun ω => toLp 2 (fun i : Fin k => B (u i.succ) ω)) (fun _ => P) Q := by
  let g : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) :=
    fun z => toLp 2 (donskerCumulative k z.ofLp)
  have hg : Continuous g := (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)).comp
    ((donskerCumulative_continuous k).comp (PiLp.continuous_ofLp 2 (fun _ : Fin k => ℝ)))
  have hs := (donsker_increment_fdd P X hm hi heq hL2 hc hv Q B hB hBm u hu).continuous_comp hg
  have hprefix (n : ℕ) (ω : Ω) :
      donskerCumulative k (fun i : Fin k => donskerBlockSum X n (u i.castSucc) (u i.succ) ω /
        Real.sqrt ((n : ℝ)*Var[X 0; P])) =
      fun i => (∑ j ∈ Finset.range (donskerFloorClock n (u i.succ)), X j ω) /
        Real.sqrt ((n : ℝ)*Var[X 0; P]) := by
    let f : Fin (k+1) → ℝ := fun i =>
      (∑ j ∈ Finset.range (donskerFloorClock n (u i)), X j ω) / Real.sqrt ((n : ℝ)*Var[X 0; P])
    have he : (fun i : Fin k => donskerBlockSum X n (u i.castSucc) (u i.succ) ω /
        Real.sqrt ((n : ℝ)*Var[X 0; P])) = fun i => f i.succ - f i.castSucc := by
      funext i
      rw [donskerBlockSum_eq_sub X n _ _ (hu.monotone (Fin.castSucc_le_succ i))]
      exact sub_div _ _ _
    rw [he, donskerCumulative_adjacent]
    funext i
    have hf0 : f 0 = 0 := by simp [f, hu0, donskerFloorClock]
    change f i.succ - f 0 = f i.succ
    rw [hf0, sub_zero]
  apply TendstoInDistribution.congr (h := hs)
  · intro n
    filter_upwards [] with ω
    change toLp 2 (donskerCumulative k _) = toLp 2 _
    rw [hprefix]
  · filter_upwards [hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hz
    change toLp 2 (donskerCumulative k (fun i : Fin k => B (u i.succ) ω-B (u i.castSucc) ω)) = _
    rw [donskerCumulative_adjacent k (fun j => B (u j) ω)]
    congr 1
    funext i
    simp only [hu0, hz, sub_zero]

end ProSto.Brownian
