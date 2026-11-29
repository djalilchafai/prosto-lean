import ProSto.Basics.IidRealLILSuccessiveExitFinite

/-! Actual recursively constructed embedding times on the auxiliary
Brownian space. Random interval endpoints are known at time zero; stopping,
monotonicity, finiteness and reconstruction of every increment are derived.
No iid embedded-increment or clock-law hypothesis appears here.
-/

open MeasureTheory ProbabilityTheory Set Filter ProSto.Brownian
open scoped NNReal ENNReal Topology

noncomputable section
namespace ProSto.Basics

def iidRealLILEmbeddingTimes {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (a b : ℕ → Ω → ℝ≥0) : ℕ → Ω → ℝ≥0∞
  | 0 => fun _ => 0
  | n+1 => iidRealLILSuccessiveExit B (iidRealLILEmbeddingTimes B a b n) (a n) (b n)

theorem iidRealLILEmbeddingTimes_monotone {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (a b : ℕ → Ω → ℝ≥0) (ω : Ω) : Monotone (fun n => iidRealLILEmbeddingTimes B a b n ω) := by
  apply monotone_nat_of_le_succ
  intro n
  exact iidRealLILSuccessiveExit_ge B _ _ _ ω

theorem iidRealLILEmbeddingTimes_stopping {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (hF : BrownianCompleteFiltration P F)
    (B : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable[F t] (B t))
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω))
    (a b : ℕ → Ω → ℝ≥0) (ha : ∀ n, Measurable[F 0] (a n))
    (hb : ∀ n, Measurable[F 0] (b n)) (n : ℕ) :
    IsStoppingTime F (iidRealLILEmbeddingTimes B a b n) := by
  induction n with
  | zero => exact isStoppingTime_const F 0
  | succ n ih => exact iidRealLILSuccessiveExit_isStoppingTime P F hF B hm hc _ ih _ _ (ha n) (hb n)

theorem iidRealLILEmbeddingTimes_finite {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (F : Filtration ℝ≥0 mΩ) (hF : BrownianCompleteFiltration P F)
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P)
    (hFB : IsSourceFilteredBrownian 1 P F (fun t ω (_ : Fin 1) => B t ω))
    (a b : ℕ → Ω → ℝ≥0) (ha : ∀ n, Measurable[F 0] (a n))
    (hb : ∀ n, Measurable[F 0] (b n)) :
    ∀ᵐ ω ∂P, ∀ n, iidRealLILEmbeddingTimes B a b n ω < ∞ := by
  have hBadapt (t : ℝ≥0) : Measurable[F t] (B t) :=
    (measurable_pi_apply (0 : Fin 1)).comp (hFB.adapted t)
  have hm (t : ℝ≥0) : Measurable (B t) := (hBadapt t).mono (F.le t) le_rfl
  apply ae_all_iff.mpr
  intro n
  induction n with
  | zero => exact Filter.Eventually.of_forall fun _ => by simp [iidRealLILEmbeddingTimes]
  | succ n ih =>
      exact (iidRealLILSuccessiveExit_finite_shift P F B hB hm hFB _
        (iidRealLILEmbeddingTimes_stopping P F hF B hBadapt hB.cont a b ha hb n)
        ih (a n) (b n)).mono fun _ h => h.1

theorem iidRealLILEmbeddingTimes_increment_reconstruction {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (F : Filtration ℝ≥0 mΩ) (hF : BrownianCompleteFiltration P F)
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P)
    (hFB : IsSourceFilteredBrownian 1 P F (fun t ω (_ : Fin 1) => B t ω))
    (a b : ℕ → Ω → ℝ≥0) (ha : ∀ n, Measurable[F 0] (a n))
    (hb : ∀ n, Measurable[F 0] (b n)) :
    ∀ᵐ ω ∂P, ∀ n,
      iidRealLILEmbeddingTimes B a b (n+1) ω = iidRealLILEmbeddingTimes B a b n ω +
        iidRealLILIntervalExit (iidRealLILShiftedAfterStop B (iidRealLILEmbeddingTimes B a b n))
          (a n ω) (b n ω) ω ∧
      B (iidRealLILEmbeddingTimes B a b (n+1) ω).toNNReal ω -
          B (iidRealLILEmbeddingTimes B a b n ω).toNNReal ω =
        iidRealLILShiftedAfterStop B (iidRealLILEmbeddingTimes B a b n)
          (iidRealLILIntervalExit (iidRealLILShiftedAfterStop B (iidRealLILEmbeddingTimes B a b n))
            (a n ω) (b n ω) ω).toNNReal ω := by
  have hBadapt (t : ℝ≥0) : Measurable[F t] (B t) :=
    (measurable_pi_apply (0 : Fin 1)).comp (hFB.adapted t)
  have hm (t : ℝ≥0) : Measurable (B t) := (hBadapt t).mono (F.le t) le_rfl
  have hfin := iidRealLILEmbeddingTimes_finite P F hF B hB hFB a b ha hb
  apply ae_all_iff.mpr
  intro n
  exact (iidRealLILSuccessiveExit_finite_shift P F B hB hm hFB _
    (iidRealLILEmbeddingTimes_stopping P F hF B hBadapt hB.cont a b ha hb n)
    (hfin.mono fun _ h => h n) (a n) (b n)).mono fun _ h => h.2

end ProSto.Basics
