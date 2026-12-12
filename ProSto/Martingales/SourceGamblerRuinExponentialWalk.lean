import ProSto.Martingales.SourceGamblerRuinWalk
import ProSto.Martingales.SourceWaldExponential

/-! The exponential gain martingales for the printed signed stake law. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace ProSto.Martingales
variable {Ω : Type*} [m : MeasurableSpace Ω]

theorem source_ruin_exponential_walk (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (Z n)) (hi : iIndepFun Z P)
    (p : unitInterval) (hl : ∀ k, HasLaw (Z k) (bernoulliMeasure 1 (-1) p) P) (α : ℝ) :
    let S := simpleWalkPath Z
    let F := Filtration.natural S (fun n => (simpleWalkPath_measurable Z hm n).stronglyMeasurable)
    let L := (p:ℝ)*Real.exp α+(1-p)*Real.exp (-α)
    0<L ∧ (∫ ω, Real.exp (α*Z 0 ω) ∂P)=L ∧
    (∀ n ω, Real.exp (α*S n ω-(n:ℝ)*Real.log L) = Real.exp (α*S n ω)/L^n) ∧
    Martingale (fun n ω => Real.exp (α*S n ω-(n:ℝ)*Real.log L)) F P ∧
    Martingale (fun n ω => Real.exp (α*S n ω)/L^n) F P := by
  intro S F L
  have hint : Integrable (fun ω => Real.exp (α*Z 0 ω)) P := (hl 0).integrable_comp (integrable_bernoulliMeasure _ _ _ (fun z => Real.exp (α*z)))
  have hL : (∫ ω, Real.exp (α*Z 0 ω) ∂P)=L := by
    apply ((hl 0).integral_comp (f:=fun z => Real.exp (α*z)) (by fun_prop)).trans
    rw [integral_bernoulliMeasure]
    simp [L,smul_eq_mul]
  have hpos : 0<L := hL ▸ mgf_pos hint
  have ratio (n : ℕ) (ω : Ω) : Real.exp (α*S n ω-(n:ℝ)*Real.log L)=Real.exp (α*S n ω)/L^n := by
    rw [Real.exp_sub,Real.exp_natCast_mul,Real.exp_log hpos]
  have H := source_wald_exponential P Z hm hi (fun n => (hl n).identDistrib (hl 0)) 0 (-α)
    (by simpa only [neg_neg] using hint)
  have M : Martingale (fun n ω => Real.exp (α*S n ω-(n:ℝ)*Real.log L)) F P := by
    simpa [S,F,hL] using H
  exact ⟨hpos,hL,ratio,M,(funext fun n => funext (ratio n)) ▸ M⟩

theorem source_ruin_ratio_martingale (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (Z n)) (hi : iIndepFun Z P)
    (p : unitInterval) (hp : 0<(p:ℝ)) (hp₁ : (p:ℝ)<1)
    (hl : ∀ k, HasLaw (Z k) (bernoulliMeasure 1 (-1) p) P) :
    let S := simpleWalkPath Z
    let F := Filtration.natural S (fun n => (simpleWalkPath_measurable Z hm n).stronglyMeasurable)
    let r := (1-(p:ℝ))/p
    (r≠1 ↔ (p:ℝ)≠1/2) ∧ Martingale (fun n ω => r^(S n ω)) F P := by
  intro S F r
  have hq : 0<1-(p:ℝ) := sub_pos.mpr hp₁
  have hr : 0<r := div_pos hq hp
  have hL : (p:ℝ)*Real.exp (Real.log r)+(1-p)*Real.exp (-Real.log r)=1 := by
    rw [Real.exp_neg,Real.exp_log hr]
    dsimp [r]; field_simp; ring
  have eq1 : r=1 ↔ (p:ℝ)=1/2 := by
    rw [show r=(1-(p:ℝ))/p from rfl,div_eq_iff hp.ne']
    constructor <;> intro h <;> linarith
  have H := (source_ruin_exponential_walk P Z hm hi p hl (Real.log r)).2.2.2.1
  exact ⟨not_congr eq1,by simpa [hL,Real.rpow_def_of_pos hr,S,F] using H⟩

end ProSto.Martingales
