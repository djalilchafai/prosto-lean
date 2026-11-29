import ProSto.Martingales.ContinuousLocalRawStoppedLocal

/-! A nonnegative continuous-local process with actual zero initial value
vanishes indistinguishably. The true localized expectations and escape to
each finite time are used directly; no supermartingale or zero-limit
contract is supplied. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Martingales
noncomputable section

 theorem continuousLocal_nonnegative_zero_start_is_zero {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {U : ℝ≥0 → Ω → ℝ} (hU : IsSourceContinuousLocalMartingale F P U)
    (h0 : ∀ ω, U 0 ω=0) (hpos : ∀ᵐ ω ∂P, ∀ t, 0 ≤ U t ω) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, U t ω=0 := by
  rcases hU with ⟨hu,huc,L,hL⟩
  have hstop (n : ℕ) : Martingale (stoppedProcess U (L.time n)) F P := by
    convert hL n using 1
    funext t ω
    unfold stoppedProcess
    simp only [h0,sub_zero]
  have hzero (n : ℕ) (t : ℝ≥0) : stoppedProcess U (L.time n) t =ᵐ[P] (fun _ => (0 : ℝ)) := by
    have hp : ∀ᵐ ω ∂P, 0 ≤ stoppedProcess U (L.time n) t ω :=
      hpos.mono (fun ω hω => by unfold stoppedProcess;exact hω _)
    have hi : (∫ ω, stoppedProcess U (L.time n) t ω ∂P)=0 := by
      have hh := (hstop n).setIntegral_eq (show (0 : ℝ≥0) ≤ t from bot_le) MeasurableSet.univ
      simp only [Measure.restrict_univ,continuousLocal_raw_stopped_zero] at hh
      have hz : U 0=(fun _ => (0 : ℝ)) := funext h0
      rw [hz,integral_zero] at hh
      exact hh.symm
    exact (integral_eq_zero_iff_of_nonneg_ae hp ((hstop n).integrable t)).1 hi
  have htime (t : ℝ≥0) : U t =ᵐ[P] (fun _ => (0 : ℝ)) := by
    have hall : ∀ᵐ ω ∂P, ∀ n : ℕ, stoppedProcess U (L.time n) t ω=0 :=
      ae_all_iff.mpr (fun n => hzero n t)
    filter_upwards [hall,L.diverges_ae] with ω hω hdiv
    obtain ⟨n,hn⟩ := (hdiv t).exists
    exact (stoppedProcess_eq_of_le hn).symm.trans (hω n)
  have hdense : ∀ᵐ ω ∂P, ∀ q : ℕ, U (TopologicalSpace.denseSeq ℝ≥0 q) ω=0 :=
    ae_all_iff.mpr (fun q => htime _)
  filter_upwards [hdense,huc] with ω hω hcω
  have he := (TopologicalSpace.denseRange_denseSeq ℝ≥0).equalizer hcω continuous_const (funext hω)
  exact congrFun he

end
end ProSto.Martingales
