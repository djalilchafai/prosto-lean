import ProSto.Martingales.MartingaleCltBoundedArrayTheorem
import ProSto.Martingales.MartingaleCltTruncationSourceLemma

/-! Full active `tlcmart`, ch-martingales.tex:2693–2709 and its active
conditional-characteristic/Lindeberg/localization proof at 2930–3083.
Original square-integrable martingale and original bracket/Lindeberg
convergence in probability are the only probabilistic premises. The actual
source localization, variance-square limit, characteristic remainder and
compensated exponential estimates are all derived. No centered initial value,
fourth moment, independent increments or target limit is assumed. -/
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
set_option autoImplicit false
noncomputable section
namespace ProSto.Martingales
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]

theorem tlcmart_full_source_theorem
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ P)
    (hL2 : ∀ k, MemLp (M k) 2 P) (σ : ℕ → ℝ) (hs : ∀ n, 0 < σ n)
    (hσ : Tendsto σ atTop atTop)
    (hV : TendstoInMeasure P (fun n ω => obliqueBracket ℱ P M n ω/(σ n)^2)
      atTop (fun _ => 1))
    (hL : ∀ δ : ℝ, 0 < δ → TendstoInMeasure P
      (martingaleCltOriginalLindeberg P ℱ M σ δ) atTop (0 : Ω → ℝ)) :
    TendstoInDistribution (fun n ω => M n ω/σ n) atTop id (fun _ => P) (gaussianReal 0 1) := by
  obtain ⟨hYs,hY2,hYmean,hYbound,hYvar,hYL,htransfer⟩ :=
    tlcm_trunc_localization_original_source P ℱ M hM hL2 σ hs hσ hV hL
  apply htransfer
  exact martingaleClt_bounded_array_theorem P (fun _ => ℱ)
    (fun n => martingaleCltLocalizedIncrement P ℱ (martingaleCltNormalizedIncrement M σ n) 2)
    hYs hY2 hYmean 2 (by norm_num) (fun n => (hYbound n).mono fun _ h => h.2) hYvar hYL

end ProSto.Martingales
