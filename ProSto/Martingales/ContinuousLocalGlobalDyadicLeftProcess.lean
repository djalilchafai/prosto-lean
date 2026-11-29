import ProSto.Martingales.ContinuousLocalPhysicalDyadicLeftProcesses

/-! Actual global physical dyadic left sums and original-filtration
adaptation. Adaptation uses only that of the input process, not a martingale,
completeness, raw continuity or a supplied limit-adaptation contract. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

lemma continuousLocal_simpleLeftSum_stronglyAdapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ) (hm : StronglyAdapted F M)
    (a : ℕ → ℝ≥0) (ha : Monotone a) (N : ℕ) :
    StronglyAdapted F (continuousLocal_simpleLeftSum M a N) := by
  intro t
  have hterm (i : ℕ) : StronglyMeasurable[F t]
      (fun ω => M (a i) ω*(M (min t (a (i+1))) ω-M (min t (a i)) ω)) := by
    by_cases hti : t ≤ a i
    · have he : (fun ω => M (a i) ω*(M (min t (a (i+1))) ω-M (min t (a i)) ω))=
          (fun _ => (0 : ℝ)) := by
        funext ω
        simp [min_eq_left hti,min_eq_left (hti.trans (ha (Nat.le_succ i)))]
      rw [he]
      exact stronglyMeasurable_const
    · exact ((hm (a i)).mono (F.mono (le_of_not_ge hti))).mul
        (((hm _).mono (F.mono (min_le_left _ _))).sub ((hm _).mono (F.mono (min_le_left _ _))))
  induction N with
  | zero =>
    convert (stronglyMeasurable_const : StronglyMeasurable[F t] (fun _ : Ω => (0 : ℝ))) using 1
    funext ω
    simp [continuousLocal_simpleLeftSum]
  | succ N ih =>
    convert ih.add (hterm N) using 1
    funext ω
    simp [continuousLocal_simpleLeftSum,Finset.sum_range_succ]

def continuousLocal_globalDyadicLeft {Ω : Type*} (M : ℝ≥0 → Ω → ℝ) (n : ℕ)
    (t : ℝ≥0) : Ω → ℝ := continuousLocal_physicalLeftProcess M (Nat.ceil (t : ℝ)) n t

lemma continuousLocal_globalDyadicLeft_on_horizon {Ω : Type*} (M : ℝ≥0 → Ω → ℝ)
    (n T : ℕ) (t : ℝ≥0) (ht : t ≤ (T : ℝ≥0)) :
    continuousLocal_globalDyadicLeft M n t=continuousLocal_physicalLeftProcess M T n t := by
  have hceil : Nat.ceil (t : ℝ) ≤ T := Nat.ceil_le.2 (show (t : ℝ) ≤ (T : ℝ) from ht)
  have hup : t ≤ (Nat.ceil (t : ℝ) : ℝ≥0) := by exact_mod_cast Nat.le_ceil (t : ℝ)
  exact continuousLocal_physicalLeftProcess_consistent M (Nat.ceil (t : ℝ)) T n hceil t hup

lemma continuousLocal_globalDyadicLeft_zero {Ω : Type*} (M : ℝ≥0 → Ω → ℝ)
    (n : ℕ) (ω : Ω) : continuousLocal_globalDyadicLeft M n 0 ω=0 := by
  exact congrFun (continuousLocal_simpleLeftSum_zero M (continuousLocal_physicalDyadicTime n)
    (Nat.ceil ((0 : ℝ≥0) : ℝ)*(2 : ℕ)^n)) ω

lemma continuousLocal_globalDyadicLeft_stronglyAdapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ) (hm : StronglyAdapted F M) (n : ℕ) :
    StronglyAdapted F (continuousLocal_globalDyadicLeft M n) := by
  intro t
  exact continuousLocal_simpleLeftSum_stronglyAdapted F M hm (continuousLocal_physicalDyadicTime n)
    (continuousLocal_physicalDyadicTime_mono n) (Nat.ceil (t : ℝ)*(2 : ℕ)^n) t

end
end ProSto.Martingales
