import ProSto.Martingales.MandelbrotCascadeLevelExpectations
import ProSto.Martingales.IIDStrongLawReverseSourceTheorem
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The original positive-domain logarithmic branch argument, exam2025:186–193,467–473.
`mandelbrotCascadeLogIntegrable` records the domain of the ordinary real logarithm
as well as L1; Lean's totalized value log(0)=0 is not the source's log-domain assumption. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
noncomputable section
namespace ProSto.Martingales

def mandelbrotCascadeLogIntegrable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U : Ω → ℝ) : Prop :=
  (∀ᵐ ω ∂P, 0 < U ω) ∧ Integrable (fun ω => Real.log (U ω)) P

theorem mandelbrotCascade_log_mean_negative
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Ω → ℝ) (hint : Integrable U P)
    (hmean : (∫ ω, U ω ∂P) = 1) (hlog : mandelbrotCascadeLogIntegrable P U)
    (hne : ¬ (U =ᵐ[P] fun _ => 1)) :
    (∫ ω, Real.log (U ω) ∂P) < 0 := by
  let D := fun ω => U ω - 1 - Real.log (U ω)
  have hdint : Integrable D P := (hint.sub (integrable_const 1)).sub hlog.2
  have hdn : 0 ≤ᵐ[P] D := hlog.1.mono (fun ω hω =>
    sub_nonneg.mpr (Real.log_le_sub_one_of_pos hω))
  have hde : (∫ ω, D ω ∂P) = -(∫ ω, Real.log (U ω) ∂P) := by
    have h1 : (∫ ω, U ω - 1 ∂P) = 0 := by
      calc
        _ = (∫ ω, U ω ∂P) - ∫ _ : Ω, (1:ℝ) ∂P :=
          integral_sub hint (integrable_const 1)
        _ = 0 := by simp [hmean]
    calc
      _ = (∫ ω, U ω - 1 ∂P) - ∫ ω, Real.log (U ω) ∂P :=
        integral_sub (f := fun ω => U ω - 1) (g := fun ω => Real.log (U ω))
          (hint.sub (integrable_const 1)) hlog.2
      _ = _ := by rw [h1]; simp

  by_contra hn
  have hdz : (∫ ω, D ω ∂P) = 0 := by
    have hp := integral_nonneg_of_ae hdn
    rw [hde] at hp ⊢
    linarith
  have hdae := (integral_eq_zero_iff_of_nonneg_ae hdn hdint).mp hdz
  apply hne
  filter_upwards [hlog.1,hdae] with ω hp hz
  by_contra he
  have hh := Real.log_lt_sub_one_of_pos hp he
  change U ω - 1 - Real.log (U ω) = 0 at hz
  linarith

def mandelbrotCascadeBranchWeight {Ω : Type*} (W : List Bool → Ω → ℝ)
    (i : ℕ) : Ω → ℝ := W (List.replicate (i+1) false)

def mandelbrotCascadeBranchEnergy {Ω : Type*} (W : List Bool → Ω → ℝ)
    (root : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  root * ∏ j ∈ Finset.range k, mandelbrotCascadeBranchWeight W j ω

theorem mandelbrotCascadeBranchWeight_index_injective :
    Function.Injective (fun i : ℕ => List.replicate (i+1) false) := by
  intro i j h
  have hh := congrArg List.length h
  simp only [List.length_replicate] at hh
  omega

theorem mandelbrotCascadeBranchEnergy_renormalized {Ω : Type*}
    (W : List Bool → Ω → ℝ) (root : ℝ) (k : ℕ) (ω : Ω) :
    mandelbrotCascadeBranchEnergy W root k ω =
      (2:ℝ)^k * mandelbrotCascadeVertexEnergy W root (fun _ : Fin k => false) ω := by
  have hp (j : Fin k) : mandelbrotCascadePrefix (fun _ : Fin k => false) j =
      List.replicate (j.val+1) false := by
    simp [mandelbrotCascadePrefix, List.ofFn_const]
  unfold mandelbrotCascadeBranchEnergy mandelbrotCascadeVertexEnergy
  simp_rw [hp]
  rw [Fin.prod_univ_eq_prod_range (fun j => W (List.replicate (j+1) false) ω) k]
  unfold mandelbrotCascadeBranchWeight
  field_simp

theorem mandelbrotCascadeBranchEnergy_tendsto_zero
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : List Bool → Ω → ℝ) (hm : ∀ v, Measurable (W v)) (hi : iIndepFun W P)
    (heq : ∀ i, IdentDistrib (mandelbrotCascadeBranchWeight W i)
      (mandelbrotCascadeBranchWeight W 0) P P)
    (hint : Integrable (mandelbrotCascadeBranchWeight W 0) P)
    (hmean : (∫ ω, mandelbrotCascadeBranchWeight W 0 ω ∂P) = 1)
    (hlog : mandelbrotCascadeLogIntegrable P (mandelbrotCascadeBranchWeight W 0))
    (hne : ¬ (mandelbrotCascadeBranchWeight W 0 =ᵐ[P] fun _ => 1)) (root : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun k => mandelbrotCascadeBranchEnergy W root k ω) atTop (𝓝 0) := by
  let Z := fun i ω => Real.log (mandelbrotCascadeBranchWeight W i ω)
  have hz (i : ℕ) : Measurable (Z i) := Real.measurable_log.comp (hm _)
  have hzi : iIndepFun Z P :=
    (hi.precomp mandelbrotCascadeBranchWeight_index_injective).comp
      (fun _ => Real.log) (fun _ => Real.measurable_log)
  have hze (i : ℕ) : IdentDistrib (Z i) (Z 0) P P := (heq i).comp Real.measurable_log
  have hs := (iidStrongLaw_reverse_source Z hz hzi hze hlog.2).1
  have hb := mandelbrotCascade_log_mean_negative P _ hint hmean hlog hne
  have hpos (i : ℕ) : ∀ᵐ ω ∂P, 0 < mandelbrotCascadeBranchWeight W i ω :=
    (heq i).symm.ae_snd measurableSet_Ioi hlog.1
  filter_upwards [hs,ae_all_iff.mpr hpos] with ω hω hp
  have hsum : Tendsto (fun n => ∑ j ∈ Finset.range n, Z j ω) atTop atBot := by
    have hmul := tendsto_natCast_atTop_atTop.atTop_mul_neg hb hω
    apply hmul.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn))
  have hh := (Real.tendsto_exp_atBot.comp hsum).const_mul root
  simp only [mul_zero] at hh
  apply hh.congr'
  filter_upwards with n
  unfold mandelbrotCascadeBranchEnergy
  simp only [Function.comp_apply]
  rw [Real.exp_sum]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  exact Real.exp_log (hp j)

/-- Actual renormalized branch, with expectation at every finite depth and
almost-sure decay under the source's ordinary-logarithm L1 condition. -/
theorem mandelbrotCascadeBranchEnergy_source
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : List Bool → Ω → ℝ) (hm : ∀ v, Measurable (W v)) (hi : iIndepFun W P)
    (heq : ∀ v w, v ≠ [] → w ≠ [] → IdentDistrib (W v) (W w) P P)
    (hint : ∀ v, Integrable (W v) P) (hmean : ∀ v, (∫ ω, W v ω ∂P) = 1)
    (hlog : mandelbrotCascadeLogIntegrable P (W [false]))
    (hne : ¬ (W [false] =ᵐ[P] fun _ => 1)) (root : ℝ) :
    (∀ k, Integrable (mandelbrotCascadeBranchEnergy W root k) P ∧
      (∫ ω, mandelbrotCascadeBranchEnergy W root k ω ∂P) = root) ∧
    (∀ᵐ ω ∂P, Tendsto (fun k => (2:ℝ)^k *
      mandelbrotCascadeVertexEnergy W root (fun _ : Fin k => false) ω) atTop (𝓝 0)) := by
  have hidentity (k : ℕ) : mandelbrotCascadeBranchEnergy W root k =
      fun ω => (2:ℝ)^k * mandelbrotCascadeVertexEnergy W root (fun _ : Fin k => false) ω :=
    funext (mandelbrotCascadeBranchEnergy_renormalized W root k)
  constructor
  · intro k
    rw [hidentity]
    constructor
    · exact (mandelbrotCascadeVertexEnergy_integrable P W hm hi hint root _).const_mul _
    · rw [integral_const_mul,mandelbrotCascadeVertexEnergy_expectation P W hm hi hmean]
      field_simp
  · have hbr (i : ℕ) : IdentDistrib (mandelbrotCascadeBranchWeight W i)
        (mandelbrotCascadeBranchWeight W 0) P P :=
      heq _ _ (by simp) (by simp)
    have hz := mandelbrotCascadeBranchEnergy_tendsto_zero P W hm hi hbr
      (hint _) (hmean _) (by simpa [mandelbrotCascadeBranchWeight] using hlog)
      (by simpa [mandelbrotCascadeBranchWeight] using hne) root
    filter_upwards [hz] with ω hω
    simpa only [mandelbrotCascadeBranchEnergy_renormalized] using hω

end ProSto.Martingales
