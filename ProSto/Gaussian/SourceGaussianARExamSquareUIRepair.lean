import ProSto.Gaussian.SourceGaussianARExamNoProbabilityLimit
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The unqualified uniform-integrability to L² inference in the midterm
solution, its concrete counterexample, and the exact Gaussian repair. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace ProSto.Gaussian

/-- The uniform measure on (0,1] and shrinking spikes of height √(n+1).
They converge pointwise to zero and are bounded in L² and uniformly
integrable in L¹. Their L² norms are identically one. -/
theorem gaussian_ar_exam_square_UI_counterexample :
    let P := (volume : Measure ℝ).restrict (Ioc 0 1)
    let X := fun (n : ℕ) => (Ioc 0 (1/((n:ℝ)+1))).indicator (fun _ => Real.sqrt ((n:ℝ)+1))
    IsProbabilityMeasure P ∧ (∀ x, Tendsto (fun n => X n x) atTop (𝓝 0)) ∧
      TendstoInMeasure P X atTop (fun _ => 0) ∧ UniformIntegrable X 1 P ∧
      (∀ n, eLpNorm (X n) 2 P = 1) ∧
      ¬ Tendsto (fun n => eLpNorm (X n - fun _ => 0) 2 P) atTop (𝓝 0) := by
  intro P X
  let hP : IsProbabilityMeasure P := ⟨by simp [P,Real.volume_Ioc]⟩
  have hmem (n : ℕ) : MemLp (X n) 2 P := (memLp_const _).indicator measurableSet_Ioc.nullMeasurableSet
  have hpoint (x : ℝ) : Tendsto (fun n => X n x) atTop (𝓝 0) := by
    apply Tendsto.congr' (f₁ := fun _ => 0) _ tendsto_const_nhds
    by_cases hx : 0 < x
    · filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hx)] with n hn
      exact (Set.indicator_of_notMem (fun h => (not_le_of_gt hn) h.2 : x ∉ Ioc 0 (1/((n:ℝ)+1))) _).symm
    · exact Eventually.of_forall fun n => (Set.indicator_of_notMem (fun h => hx h.1 : x ∉ Ioc 0 (1/((n:ℝ)+1))) _).symm
  have hnorm (n : ℕ) : eLpNorm (X n) 2 P = 1 := by
    let a : ℝ := (n:ℝ)+1
    have h1 : 1 ≤ a := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have ha : 0 < a := lt_of_lt_of_le zero_lt_one h1
    let s := Ioc 0 (1/a)
    have hs : MeasurableSet s := measurableSet_Ioc
    have hsub : s ⊆ Ioc 0 1 := fun _ hx => ⟨hx.1,hx.2.trans (one_div_le_one_div_of_le zero_lt_one h1 |>.trans_eq (by norm_num))⟩
    have hmass : P s = ENNReal.ofReal (1/a) := by
      rw [Measure.restrict_apply hs,inter_eq_left.mpr hsub,Real.volume_Ioc,sub_zero]
    have hreal : P.real s = 1/a := by rw [measureReal_def,hmass,ENNReal.toReal_ofReal (by positivity)]
    have hsq : (fun x => X n x ^ 2) = s.indicator (fun _ => a) := by
      funext x
      change (s.indicator (fun _ => Real.sqrt a) x)^2 = s.indicator (fun _ => a) x
      by_cases hx : x ∈ s
      · simp only [Set.indicator_of_mem hx,Real.sq_sqrt ha.le]
      · simp only [Set.indicator_of_notMem hx,zero_pow (by decide : 2≠0)]
    have hI : (∫ x, X n x^2 ∂P) = 1 := by
      rw [show (fun x => X n x^2) = _ from hsq,integral_indicator_const _ hs,hreal]
      change 1/a*a=1
      field_simp
    let U := (hmem n).toLp (X n)
    have hr : ∫ x, (U x)^2 ∂P = ∫ x, X n x^2 ∂P := by
      apply integral_congr_ae
      filter_upwards [(hmem n).coeFn_toLp] with x hx
      rw [hx]
    have hsqnorm := ProSto.Martingales.l2Source_norm_sq_eq_integral_sq U
    rw [hr,hI] at hsqnorm
    have hnu : ‖U‖=1 := by nlinarith [norm_nonneg U]
    have hlp : lpNorm (X n) 2 P = 1 := by simpa only [U,Lp.norm_toLp,toReal_eLpNorm] using hnu
    rw [← ofReal_lpNorm (hmem n),hlp,ENNReal.ofReal_one]
  have hbd (i : ℕ) : eLpNorm (X i) 2 P ≤ (1:ℝ≥0∞) := (hnorm i).le
  have hUI : UniformIntegrable X 1 P := ⟨ProSto.Martingales.continuousLocal_unifIntegrable_of_uniform_two P X
    (fun i => (hmem i).aestronglyMeasurable) 1 (by norm_num) hbd,
    lt_of_le_of_lt (iSup_le fun i => (eLpNorm_le_eLpNorm_of_exponent_le (f:=X i)
      (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans (hbd i)) ENNReal.one_lt_top⟩
  refine ⟨hP,hpoint,tendstoInMeasure_of_tendsto_ae (fun i => (hmem i).aestronglyMeasurable)
    (Eventually.of_forall hpoint),hUI,hnorm,?_⟩
  intro h
  have h' : Tendsto (fun _ : ℕ => (1:ℝ≥0∞)) atTop (𝓝 0) := by
    simpa only [show (fun _ : ℝ => (0:ℝ)) = 0 from rfl,sub_zero,hnorm] using h
  have := tendsto_nhds_unique tendsto_const_nhds h'
  norm_num at this

/-- For the actual standard normal innovations both the square-UI
hypothesis and the L² upgrade hold. Distinct observations stay separated
at squared L² distance two. -/
theorem gaussian_ar_exam_square_UI_corrected_argument
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ε : ℕ → Ω → ℝ) (hi : iIndepFun ε P) (hl : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) :
    let U := fun n => (show MemLp (ε n) 2 P from (hl n).memLp (memLp_id_gaussianReal 2)).toLp (ε n)
    UniformIntegrable ε 1 P ∧ UniformIntegrable (fun n ω => ε n ω^2) 1 P ∧
      (∀ Z, TendstoInMeasure P ε atTop Z → MemLp Z 2 P ∧
        Tendsto (fun n => eLpNorm (ε n - Z) 2 P) atTop (𝓝 0)) ∧
      ∀ n m, n≠m → ‖U n - U m‖^2 = 2 := by
  obtain ⟨_,hs,hsep⟩ := gaussian_ar_exam_innovation_L2_separation P ε hi hl
  refine ⟨?_,hs,gaussian_ar_exam_innovation_probability_implies_L2 P ε hi hl,hsep⟩
  exact MemLp.uniformIntegrable_of_identDistrib (by norm_num) (by norm_num)
    (show MemLp (ε 0) 1 P from ((hl 0).memLp (memLp_id_gaussianReal 2)).mono_exponent (by norm_num))
    (fun n => (hl n).identDistrib (hl 0))

/-- The repaired source proof for the shifted innovations of the original
recursion, including the L² separation used to contradict convergence. -/
theorem gaussian_ar_exam_square_UI_recursion_proof
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (θ : ℝ) (ε : ℕ → Ω → ℝ) (hm : ∀ k, Measurable (ε k))
    (hi : iIndepFun ε P) (hl : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) :
    let X := gaussianARFromInnovations θ ε
    let e := fun k => ε (k+1)
    let U := fun n => (show MemLp (e n) 2 P from (hl (n+1)).memLp (memLp_id_gaussianReal 2)).toLp (e n)
    UniformIntegrable (fun n ω => e n ω^2) 1 P ∧
      (∀ Z, TendstoInMeasure P X atTop Z →
        TendstoInMeasure P e atTop (fun ω => (1-θ)*Z ω) ∧
        Tendsto (fun n => eLpNorm (e n - fun ω => (1-θ)*Z ω) 2 P) atTop (𝓝 0)) ∧
      (∀ n m, n≠m → ‖U n - U m‖^2=2) ∧ ¬ ∃ Z, TendstoInMeasure P X atTop Z := by
  obtain ⟨_,hs,hup,hsep⟩ := gaussian_ar_exam_square_UI_corrected_argument P (fun n => ε (n+1))
    (hi.precomp Nat.succ_injective) (fun n => hl (n+1))
  refine ⟨hs,?_,hsep,(gaussian_ar_exam_no_probability_limit P θ ε hm hi hl).1⟩
  intro Z h
  have he := gaussian_ar_exam_innovations_of_convergence P θ ε hm Z h
  exact ⟨he,(hup _ he).2⟩

end ProSto.Gaussian
