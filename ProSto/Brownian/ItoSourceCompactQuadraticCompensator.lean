import ProSto.Brownian.ItoSourceRealEnergyClasses
import ProSto.Brownian.ItoSourceL1MartingaleLimit
import ProSto.Brownian.ItoSourceCompactMartingaleLimit

/-! Quadratic compensation passes from actual elementary sums to the
compact continuous completion. This comparison lemma keeps all derived
approximation interfaces explicit; source endpoints supply them from
primitive adapted finite-energy data. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section

theorem itoSource_compact_quadratic_compensator_isMartingale
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) {T : ℝ≥0}
    (a : ℕ → ItoSourceDyadicElement P F T)
    (L : Lp ℝ 2 (itoSourceTimeProbability P T))
    (hL : (L : ℝ × Ω → ℝ) =ᵐ[itoSourceTimeProbability P T]
      (fun p => H (Real.toNNReal p.1) p.2))
    (ha : Tendsto (fun n => (a n).timeLp) atTop (𝓝 L))
    (X : Lp C(Icc (0 : ℝ≥0) T,ℝ) 2 P)
    (hX : Tendsto (fun n => (a n).compactLp hB j) atTop (𝓝 X))
    (R : ℝ≥0 → Ω → ℝ) (hR : StronglyAdapted F R)
    (hRX : ∀ t, R t =ᵐ[P] (fun ω => X ω (itoSourceCompactPoint T t))) :
    Martingale (fun t ω => (R t ω)^2-sourceItoRealEnergy H (min t T) ω) F P := by
  let E (t : ℝ≥0) : Lp C(Icc (0 : ℝ≥0) T,ℝ) 2 P →L[ℝ] Lp ℝ 2 P :=
    (ContinuousMap.evalCLM ℝ (itoSourceCompactPoint T t) : C(Icc (0 : ℝ≥0) T,ℝ) →L[ℝ] ℝ).compLpL 2 P
  let Z (t : ℝ≥0) : Lp ℝ 1 P := sourceItoSquareLp P (E t X)-
    sourceItoTimeEnergyLp P (min_le_right t T) L
  let Q (n : ℕ) := (a n).compensatedSquare (B := B) j
  have hQ (n : ℕ) : Martingale (Q n) F P := (a n).compensatedSquare_martingale hB j
  have hP (t : ℝ≥0) : Tendsto (fun n => (a n).processLp hB j t) atTop (𝓝 (E t X)) := by
    have hh := (E t).continuous.tendsto X |>.comp hX
    simpa only [E,Function.comp_def,ItoSourceDyadicElement.compactLp_eval_any] using hh
  have hZ (t : ℝ≥0) : Tendsto (fun n => (hQ n |>.integrable t).toL1 (Q n t)) atTop (𝓝 (Z t)) := by
    have hs := sourceItoSquareLp_tendsto P _ _ (hP t)
    have he := sourceItoTimeEnergyLp_tendsto P (min_le_right t T) _ _ ha
    have hh := hs.sub he
    have hfun : (fun n => (hQ n |>.integrable t).toL1 (Q n t)) =
        (fun n => sourceItoSquareLp P ((a n).processLp hB j t)-
          sourceItoTimeEnergyLp P (min_le_right t T) (a n).timeLp) :=
      funext (fun n => (a n).compensatedSquare_L1_class hB j t)
    rw [hfun]
    exact hh
  have hRaw : StronglyAdapted F (fun t ω => (R t ω)^2-sourceItoRealEnergy H (min t T) ω) := by
    intro t
    have hA := (sourceItoRealEnergy_adapted F H hH (min t T)).mono (F.mono (min_le_left t T)) le_rfl
    exact ((hR t).measurable.pow_const 2 |>.sub hA).stronglyMeasurable
  have hRZ (t : ℝ≥0) : (fun ω => (R t ω)^2-sourceItoRealEnergy H (min t T) ω) =ᵐ[P] (Z t : Ω → ℝ) := by
    have hEval := (ContinuousMap.evalCLM ℝ (itoSourceCompactPoint T t) :
      C(Icc (0 : ℝ≥0) T,ℝ) →L[ℝ] ℝ).coeFn_compLpL X
    have hRE : R t =ᵐ[P] (E t X : Ω → ℝ) := (hRX t).trans hEval.symm
    have hS := sourceItoSquareLp_ae P (E t X)
    have hA := sourceItoTimeEnergyLp_ae_realEnergy P H hc (min_le_right t T) L hL
    have hSub := Lp.coeFn_sub (sourceItoSquareLp P (E t X))
      (sourceItoTimeEnergyLp P (min_le_right t T) L)
    filter_upwards [hRE,hS,hA,hSub] with ω hr hs he hsub
    change (R t ω)^2-sourceItoRealEnergy H (min t T) ω=
      (sourceItoSquareLp P (E t X)-sourceItoTimeEnergyLp P (min_le_right t T) L) ω
    rw [hsub]
    simp only [Pi.sub_apply]
    rw [hs,he,hr]
  exact itoSource_L1_martingale_limit P F Q hQ Z hZ _ hRaw hRZ

end
end ProSto.Brownian
