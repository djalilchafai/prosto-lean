import ProSto.Brownian.SourceLevyDeterministicBracket
import ProSto.Brownian.SourceLevyMartingaleCharacterization
import ProSto.Brownian.SourceCoordinatePredictableCovariation

/-! The standard matrix bracket of the actual vector coordinates, expressed
by the diagonal and polarized pair-sum clocks, characterizes filtered
Brownian motion even with arbitrary measurable random initial values. -/
open MeasureTheory ProbabilityTheory Set Filter ProSto.Martingales
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}

theorem levy_filtered_brownian_iff_local_coordinate_brackets :
    IsSourceFilteredBrownianFromStart d P F B ↔
    (∀ i, IsSourceContinuousBracket F P (fun t ω => B t ω i) (fun t _ => (t:ℝ))) ∧
    (∀ i j, IsSourceContinuousBracket F P (fun t ω => B t ω i+B t ω j)
      (fun t _ => (t:ℝ)*(2+2*(if i=j then 1 else 0)))) := by
  let Y := fun t ω => B t ω-B 0 ω
  constructor
  · intro hB
    have hY : IsSourceFilteredBrownianFromStart d P F Y := hB.centered_original
    have h0 (i : Fin d) : MemLp (fun ω => Y 0 ω i) 2 P := by simp [Y]
    have ha (i : Fin d) : StronglyMeasurable[F 0] (fun ω => B 0 ω i) :=
      ((measurable_pi_apply i).comp (hB.adapted 0)).stronglyMeasurable
    constructor
    · intro i
      have hb := (hY.two_coordinate_bracket i i (h0 i) (h0 i) 1 0).1
      have hd : IsSourceContinuousBracket F P (fun t ω => Y t ω i) (fun t _ => (t:ℝ)) := by
        simpa using hb
      simpa only [Y,Pi.sub_apply,sub_add_cancel] using continuousSourceBracket_initial_shift hd _ (ha i)
    · intro i j
      have hb := (hY.two_coordinate_bracket i j (h0 i) (h0 j) 1 1).1
      have hs : IsSourceContinuousBracket F P (fun t ω => Y t ω i+Y t ω j)
          (fun t _ => (t:ℝ)*(2+2*(if i=j then 1 else 0))) := by
        simpa only [one_mul,one_pow,mul_one,show (1:ℝ)+1=2 by norm_num] using hb
      convert continuousSourceBracket_initial_shift hs (fun ω => B 0 ω i+B 0 ω j) ((ha i).add (ha j)) using 1
      funext t ω
      dsimp [Y];ring
  · rintro ⟨hD,hS⟩
    have hdiag (i : Fin d) : Martingale (fun t ω => Y t ω i) F P ∧
        Martingale (fun t ω => (Y t ω i)^2-(t:ℝ)) F P := by
      have hd : IsSourceContinuousBracket F P (fun t ω => B t ω i) (fun t _ => (t:ℝ)*1) := by
        simpa using hD i
      simpa only [Y,Pi.sub_apply,mul_one] using levy_deterministic_bracket_centered_martingales hd
    have hprod (i j : Fin d) : Martingale (fun t ω => Y t ω i*Y t ω j-(t:ℝ)*(if i=j then 1 else 0)) F P := by
      have hs := (levy_deterministic_bracket_centered_martingales (hS i j)).2
      convert ((hs.sub (hdiag i).2).sub (hdiag j).2).smul (1/2:ℝ) using 1
      funext t ω
      dsimp [Y]; ring
    have ha (t) : Measurable[F t] (B t) := by
      have hai (i : Fin d) : Measurable[F t] (fun ω => B t ω i) := ((hD i).local_martingale.1 t).measurable
      letI : MeasurableSpace Ω := F t
      exact Measurable.of_eval hai
    have hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω) := by
      filter_upwards [ae_all_iff.2 (fun i => (hD i).local_martingale.2.1)] with ω hω
      exact continuous_pi hω
    have hY : IsSourceFilteredBrownianFromStart d P F Y := levy_filtered_brownian_of_coordinate_martingales
      (hc.mono fun ω hh => hh.sub continuous_const) (fun i => (hdiag i).1) hprod
    have he (s t : ℝ≥0) : (fun ω => Y t ω-Y s ω) = (fun ω => B t ω-B s ω) := by
      funext ω;dsimp [Y];abel
    exact ⟨ha,hc,fun s t hst => (he s t) ▸ hY.increment_law s t hst,
      fun s t hst => (he s t) ▸ hY.increment_indep s t hst⟩

end ProSto.Brownian
