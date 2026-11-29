import ProSto.Martingales.MandelbrotCascadeExtendedSecondMomentFactorization
import ProSto.Martingales.MandelbrotCascadeFiltration
import ProSto.Martingales.MandelbrotCascadeSubtreeLaws

/-! Unconditional extended nonnegative second-moment recurrence,
exam2025:489–496. Infinity and zero are retained throughout. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Martingales

def mandelbrotCascadeExtendedLevelMoment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : List Bool → Ω → ℝ) (root : ℝ) (k : ℕ) : ℝ≥0∞ :=
  mandelbrotCascadeExtendedSecondMoment P (mandelbrotCascadeTotalEnergy W root k)

theorem mandelbrotCascadeExtended_total_measurable
    {Ω : Type*} [MeasurableSpace Ω] (W : List Bool → Ω → ℝ)
    (hm : ∀ v,Measurable (W v)) (root : ℝ) (k : ℕ) :
    Measurable (mandelbrotCascadeTotalEnergy W root k) :=
  (mandelbrotCascadeTotalEnergy_adapted W hm root k).mono
    ((mandelbrotCascadeFiltration W hm).le k) le_rfl

theorem mandelbrotCascadeExtended_secondMoment_recurrence
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : List Bool → Ω → ℝ) (hm : ∀ v,Measurable (W v)) (hi : iIndepFun W P)
    (hint : ∀ v,Integrable (W v) P) (hmean : ∀ v,(∫ ω,W v ω ∂P)=1)
    (hW : ∀ v, 0≤ᵐ[P] W v)
    (heq : ∀ v w, v≠[] → w≠[] → IdentDistrib (W v) (W w) P P)
    (root : ℝ) (hroot : 0≤root) (k : ℕ) :
    mandelbrotCascadeExtendedLevelMoment P W root (k+1) =
      (mandelbrotCascadeExtendedSecondMoment P (W [false])/2)*mandelbrotCascadeExtendedLevelMoment P W root k +
      ENNReal.ofReal (root^2)/2 := by
  let X := W [false]
  let Y := W [true]
  let A := mandelbrotCascadeTotalEnergy (mandelbrotCascadeShiftWeights W false) root k
  let B := mandelbrotCascadeTotalEnergy (mandelbrotCascadeShiftWeights W true) root k
  have hmA : Measurable A := mandelbrotCascadeExtended_total_measurable _ (fun v => hm (false::v)) root k
  have hmB : Measurable B := mandelbrotCascadeExtended_total_measurable _ (fun v => hm (true::v)) root k
  have hpA : 0≤ᵐ[P] A := mandelbrotCascadeTotalEnergy_nonnegative P _ (fun v => hW (false::v)) root hroot k
  have hpB : 0≤ᵐ[P] B := mandelbrotCascadeTotalEnergy_nonnegative P _ (fun v => hW (true::v)) root hroot k
  have hdata (b : Bool) := mandelbrotCascadeTotalEnergy_expectation P (mandelbrotCascadeShiftWeights W b)
    (fun v => hm (b::v)) (mandelbrotCascadeShiftWeights_independent P W hi b)
    (fun v => hint (b::v)) (fun v => hmean (b::v)) root k
  have hLA : IdentDistrib A (mandelbrotCascadeTotalEnergy W root k) P P :=
    mandelbrotCascadeSubtreeTotal_identDistrib P W hi heq root k false
  have hLB : IdentDistrib B (mandelbrotCascadeTotalEnergy W root k) P P :=
    mandelbrotCascadeSubtreeTotal_identDistrib P W hi heq root k true
  have hAB : IndepFun A B P := mandelbrotCascadeSubtreeTotal_independent P W hm hi root k false true (by decide)
  have htop : IndepFun (fun ω => (A ω,B ω)) (fun ω => (X ω,Y ω)) P :=
    mandelbrotCascadeSubtreeTotals_independent_top_weights P W hm hi root k
  have hXA : IndepFun X A P := htop.symm.comp measurable_fst measurable_fst
  have hYB : IndepFun Y B P := htop.symm.comp measurable_snd measurable_snd
  have hXY : IndepFun X Y P := hi.indepFun (show [false]≠[true] by decide)
  have hXYAB : IndepFun (fun ω => X ω*Y ω) (fun ω => A ω*B ω) P :=
    htop.symm.comp (show Measurable (fun p : ℝ × ℝ => p.1*p.2) by fun_prop)
      (show Measurable (fun p : ℝ × ℝ => p.1*p.2) by fun_prop)
  have hclipXY : (∫⁻ ω,ENNReal.ofReal (X ω*Y ω) ∂P)=1 := by
    rw [mandelbrotCascadeExtended_nonnegative_product_mean P X Y (hint _) (hint _) hXY (hW _) (hW _)]
    simp only [X,Y,hmean,mul_one,ENNReal.ofReal_one]
  have hclipAB : (∫⁻ ω,ENNReal.ofReal (A ω*B ω) ∂P)=ENNReal.ofReal (root^2) := by
    rw [mandelbrotCascadeExtended_nonnegative_product_mean P A B (hdata false).1 (hdata true).1 hAB hpA hpB,
      (hdata false).2,(hdata true).2,pow_two]
  have hMA := mandelbrotCascadeExtended_identDistrib hLA
  have hMB := mandelbrotCascadeExtended_identDistrib hLB
  have hMY : mandelbrotCascadeExtendedSecondMoment P Y=mandelbrotCascadeExtendedSecondMoment P X :=
    mandelbrotCascadeExtended_identDistrib (heq [true] [false] (by decide) (by decide))
  have hsplit : mandelbrotCascadeTotalEnergy W root (k+1) =
      (fun ω => X ω/2*A ω+Y ω/2*B ω) := by
    funext ω
    simpa [A,B,X,Y,Fintype.univ_bool,add_comm] using mandelbrotCascadeTotalEnergy_subtree_identity W root k ω
  unfold mandelbrotCascadeExtendedLevelMoment
  rw [hsplit,mandelbrotCascadeExtended_square_split P X Y A B (hm _) (hm _) hmA hmB (hW _) (hW _) hpA hpB,
    mandelbrotCascadeExtended_square_product P X A (hm _) hmA hXA,
    mandelbrotCascadeExtended_square_product P Y B (hm _) hmB hYB,
    mandelbrotCascadeExtended_clip_product P (fun ω => X ω*Y ω) (fun ω => A ω*B ω)
      ((hm _).mul (hm _)) (hmA.mul hmB) hXYAB,
    hclipXY,hclipAB,hMA,hMB,hMY,one_mul]
  have hhalf : (1/4:ℝ≥0∞)+(1/4)=1/2 := by
    have h4 : (1/4:ℝ≥0∞)=ENNReal.ofReal (1/4:ℝ) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<4)]
      norm_num
    have h2 : (1/2:ℝ≥0∞)=ENNReal.ofReal (1/2:ℝ) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2)]
      norm_num
    rw [h4,h2,← ENNReal.ofReal_add (by norm_num : (0:ℝ)≤1/4) (by norm_num : (0:ℝ)≤1/4)]
    norm_num
  calc
    _ = ((1/4:ℝ≥0∞)+(1/4))*mandelbrotCascadeExtendedSecondMoment P X*
        mandelbrotCascadeExtendedSecondMoment P (mandelbrotCascadeTotalEnergy W root k)+
        (1/2:ℝ≥0∞)*ENNReal.ofReal (root^2) := by ring
    _ = _ := by rw [hhalf]; simp only [div_eq_mul_inv,one_mul]; ring

theorem mandelbrotCascadeExtended_level_zero
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : List Bool → Ω → ℝ) (root : ℝ) :
    mandelbrotCascadeExtendedLevelMoment P W root 0=ENNReal.ofReal (root^2) := by
  simp [mandelbrotCascadeExtendedLevelMoment,mandelbrotCascadeExtendedSecondMoment,
    mandelbrotCascadeTotalEnergy,mandelbrotCascadeVertexEnergy,mandelbrotCascadeLevel]

theorem mandelbrotCascadeExtended_zero_root
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : List Bool → Ω → ℝ) (k : ℕ) :
    mandelbrotCascadeExtendedLevelMoment P W 0 k=0 := by
  simp [mandelbrotCascadeExtendedLevelMoment,mandelbrotCascadeExtendedSecondMoment,
    mandelbrotCascadeTotalEnergy,mandelbrotCascadeVertexEnergy]

end ProSto.Martingales
