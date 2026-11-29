import ProSto.Martingales.ContinuousLocalIntrinsicBracketActualQV
import ProSto.Martingales.ContinuousLocalSourceDeterministicStop
import ProSto.Martingales.DoobDecompositionBracket
import ProSto.Brownian.BmvarSourceMeshLimit

/-! Unit-clock continuous martingales have exact conditional second
increment moments and genuine all-mesh quadratic variation. -/
open MeasureTheory ProbabilityTheory Filter Set ProSto.Martingales
open scoped Topology NNReal ENNReal
namespace ProSto.Brownian
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}

theorem levy_scalar_increment_inputs (hM : Martingale M F P) (h2 : ∀ t, MemLp (M t) 2 P)
    (hSq : Martingale (fun t ω => (M t ω)^2-(t:ℝ)) F P) {s t : ℝ≥0} (hle : s ≤ t) :
    P[(fun ω => M t ω-M s ω) | F s] =ᵐ[P] (fun _ => 0) ∧
    P[(fun ω => (M t ω-M s ω)^2) | F s] =ᵐ[P] (fun _ => (t:ℝ)-s) := by
  let q : ℕ → ℝ≥0 := fun n => if n=0 then s else t
  have hq : Monotone q := by intro n m h; by_cases hn : n=0 <;> by_cases hm : m=0 <;> simp_all [q]
  let G : Filtration ℕ mΩ := ⟨fun k => F (q k),fun _ _ h => F.mono (hq h),fun k => F.le _⟩
  have hN : Martingale (fun n => M (q n)) G P := ⟨fun n => hM.1 _,fun n m hn => hM.2 _ _ (hq hn)⟩
  have hd : P[(fun ω => (M t ω-M s ω)^2) | F s] =ᵐ[P] P[(fun ω => (M t ω)^2-(M s ω)^2) | F s] := by
    simpa only [obliqueBracketIncrement,G,q,ite_true,ite_false,Nat.succ_ne_zero,Nat.zero_add] using
      obliqueBracketIncrement_eq_condExp_square_sub G (fun n => M (q n)) hN (fun n => h2 _) 0
  have hself := condExp_of_stronglyMeasurable (F.le s) (hM.1 s) (hM.integrable s)
  have hself2 := condExp_of_stronglyMeasurable (F.le s) ((hM.1 s).pow 2) (h2 s).integrable_sq
  change P[(fun ω => (M s ω)^2) | F s] = fun ω => (M s ω)^2 at hself2
  constructor
  · filter_upwards [condExp_sub (hM.integrable t) (hM.integrable s) (F s), hM.2 s t hle] with ω hd hm
    change P[M t - M s | F s] ω = 0
    rw [hd,Pi.sub_apply,hm,hself,sub_self]
  · filter_upwards [hd,condExp_sub (h2 t).integrable_sq (h2 s).integrable_sq (F s),
      condExp_sub (h2 t).integrable_sq (integrable_const (μ := P) (t:ℝ)) (F s),
      hSq.2 s t hle] with ω h1 h2' h3 h4
    change P[(fun ω => (M t ω-M s ω)^2) | F s] ω = _
    change P[(fun ω => (M t ω)^2) - fun ω => (M s ω)^2 | F s] ω =
      P[(fun ω => (M t ω)^2) | F s] ω - P[(fun ω => (M s ω)^2) | F s] ω at h2'
    change P[(fun ω => (M t ω)^2) - fun _ => (t:ℝ) | F s] ω =
      P[(fun ω => (M t ω)^2) | F s] ω - P[fun _ : Ω => (t:ℝ) | F s] ω at h3
    change P[(fun ω => (M t ω)^2) - fun _ => (t:ℝ) | F s] ω = (M s ω)^2-(s:ℝ) at h4
    rw [condExp_const (μ := P) (F.le s) (t:ℝ)] at h3
    rw [hself2] at h2'
    calc
      _ = _ := h1
      _ = _ := h2'
      _ = _ := by linarith

theorem levy_scalar_unit_quadratic_variation (hM : Martingale M F P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (h0 : M 0 =ᵐ[P] 0)
    (hSq : Martingale (fun t ω => (M t ω)^2-(t:ℝ)) F P) :
    IsSourceContinuousQuadraticVariation F P M (fun t _ => (t:ℝ)) := by
  have hN := hSq.congr (g := fun t ω => (M t ω-M 0 ω)^2-(t:ℝ))
    (fun t => (((hM.1 t).sub ((hM.1 0).mono (F.mono bot_le))).pow 2).sub stronglyMeasurable_const)
    (fun t => h0.mono (fun ω hω => by change M 0 ω=0 at hω; simp [hω]))
  apply continuousLocal_intrinsicBracket_actualQV P F M _
  exact ⟨continuousSourceMartingale_isLocal hM hc,fun t => stronglyMeasurable_const,
    ae_of_all _ fun _ => NNReal.continuous_coe,ae_of_all _ fun _ => rfl,ae_of_all _ fun _ _ _ h => h,
    continuousSourceMartingale_isLocal hN (hc.mono fun ω h => ((h.sub continuous_const).pow 2).sub NNReal.continuous_coe)⟩

end ProSto.Brownian
