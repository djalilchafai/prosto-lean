import ProSto.Gaussian.SourceGaussianARExamWeightedConvergence
import ProSto.Gaussian.SourceGaussianARExamDoob

/-! Marginals and the innovation filtration for the scalar AR(1) midterm. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section
namespace ProSto.Gaussian

/-- Exact variance of the scalar recursion through observation time n. -/
def gaussianARExamVariance (θ : ℝ) (n : ℕ) : ℝ := ∑ j ∈ Finset.range (n+1), θ^(2*j)

theorem gaussian_ar_exam_scalar_marginal {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (θ : ℝ) (ε : ℕ → Ω → ℝ)
    (hm : ∀ k, Measurable (ε k)) (hi : iIndepFun ε P) (hl : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P)
    (n : ℕ) :
    let X := gaussianARFromInnovations θ ε
    (∀ ω, X n ω = ∑ j ∈ Finset.range (n+1), θ^(n-j)*ε j ω) ∧
      (∫ ω, X n ω ∂P) = 0 ∧ Var[X n;P] = gaussianARExamVariance θ n ∧
      HasLaw (X n) (gaussianReal 0 (gaussianARExamVariance θ n).toNNReal) P := by
  intro X
  obtain ⟨_,_,hs,hG,_⟩ := source_gaussian_ar_innovation_recursion P θ ε hi hl
  let f (j : ℕ) := fun ω => θ^j*ε j ω
  let S := gaussianARExamWeighted θ ε n
  have he : (∑ j ∈ Finset.range (n+1), f j) = S := by funext ω; simp [S,gaussianARExamWeighted,f]
  have hf (j : ℕ) : MemLp (f j) 2 P := ((hl j).memLp (memLp_id_gaussianReal 2)).const_mul _
  have hid : IdentDistrib (X n) S P P :=
    ⟨(hG.hasGaussianLaw_eval n).aemeasurable,(gaussian_ar_weighted_memLp P θ ε hl n).aemeasurable,
     (gaussian_ar_exam_reversed_marginals P θ ε hi hl n).2.2.2⟩
  have hmean : (∫ ω, X n ω ∂P) = 0 := by
    rw [hid.integral_eq, ← he]
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ (fun j _ => (hf j).integrable (by norm_num))]
    apply Finset.sum_eq_zero
    intro j _
    simp [f, integral_const_mul, (hl j).integral_eq, integral_id_gaussianReal]
  have hv : Var[X n;P] = gaussianARExamVariance θ n := by
    rw [hid.variance_eq, ← he, IndepFun.variance_sum (fun j _ => hf j)
      (fun _ _ _ _ hne => (hi.indepFun hne).comp (by fun_prop) (by fun_prop))]
    apply Finset.sum_congr rfl
    intro j _
    rw [show f j = (fun ω => θ^j*ε j ω) from rfl,variance_const_mul,(hl j).variance_eq,variance_id_gaussianReal]
    simp [pow_mul']
  refine ⟨hs n,hmean,hv,(hG.hasGaussianLaw_eval n).aemeasurable,?_⟩
  rw [(hG.hasGaussianLaw_eval n).map_eq_gaussianReal,hmean,hv]

theorem gaussian_ar_exam_L2_bounded_iff {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (θ : ℝ) (ε : ℕ → Ω → ℝ)
    (hm : ∀ k, Measurable (ε k)) (hi : iIndepFun ε P) (hl : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) :
    BddAbove (Set.range (fun n => lpNorm (gaussianARFromInnovations θ ε n) 2 P)) ↔ |θ| < 1 := by
  have e (n : ℕ) : lpNorm (gaussianARFromInnovations θ ε n) 2 P = lpNorm (gaussianARExamWeighted θ ε n) 2 P := by
    have hx := (gaussian_ar_exam_scalar_marginal P θ ε hm hi hl n).2.2.2
    have hy := gaussian_ar_weighted_memLp P θ ε hl n
    have hid : IdentDistrib (gaussianARFromInnovations θ ε n) (gaussianARExamWeighted θ ε n) P P :=
      ⟨hx.aemeasurable,hy.aemeasurable,(gaussian_ar_exam_reversed_marginals P θ ε hi hl n).2.2.2⟩
    exact congrArg ENNReal.toReal (hid.eLpNorm_eq (p := 2))
  simpa only [e] using (gaussian_ar_weighted_martingale_cauchy_bounded P θ ε hm hi hl).2.2

/-- Conditional drift in the filtration of the innovations, including
adaptation, integrability and the exact conditional response. -/
theorem gaussian_ar_exam_innovation_drift {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (θ : ℝ) (ε : ℕ → Ω → ℝ)
    (hm : ∀ k, Measurable (ε k)) (hi : iIndepFun ε P) (hl : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) :
    let X := gaussianARFromInnovations θ ε
    let F := Filtration.natural ε (fun n => (hm n).stronglyMeasurable)
    StronglyAdapted F X ∧ (∀ n, Integrable (X n) P) ∧
      (∀ n, P[X (n+1) | F n] =ᵐ[P] fun ω => θ*X n ω) ∧
      ∀ n, P[X (n+1)-X n | F n] =ᵐ[P] fun ω => (θ-1)*X n ω := by
  intro X F
  have he (k : ℕ) := (hl k).integrable ((memLp_id_gaussianReal 2).integrable (by norm_num))
  have hadε : StronglyAdapted F ε := Filtration.stronglyAdapted_natural _
  have had : StronglyAdapted F X := by
    intro k
    induction k with
    | zero => exact hadε 0
    | succ k hk => exact ((hk.mono (F.mono (Nat.le_succ k))).const_mul θ).add (hadε (k+1))
  have hI (k : ℕ) : Integrable (X k) P := by
    induction k with
    | zero => exact he 0
    | succ k hk => exact (hk.const_mul θ).add (he (k+1))
  have hp (n : ℕ) : P[X (n+1) | F n] =ᵐ[P] fun ω => θ*X n ω := by
    have hnew := iIndepFun.condExp_natural_ae_eq_of_lt (fun n => (hm n).stronglyMeasurable) hi (Nat.lt_succ_self n)
    have hz := (hl (n+1)).integral_eq.trans integral_id_gaussianReal
    have hx := condExp_of_stronglyMeasurable (F.le n) ((had n).const_mul θ) ((hI n).const_mul θ)
    filter_upwards [condExp_add ((hI n).const_mul θ) (he (n+1)) (F n),hnew] with ω ha hn
    change P[(fun w => θ*X n w) + ε (n+1) | F n] ω = θ*X n ω
    rw [ha,hx]
    change θ * X n ω + P[ε (n+1) | F n] ω = _
    rw [hn,hz,add_zero]
  refine ⟨had,hI,hp,?_⟩
  intro n
  have hx := condExp_of_stronglyMeasurable (F.le n) (had n) (hI n)
  filter_upwards [condExp_sub (hI (n+1)) (hI n) (F n), hp n] with ω ha hn
  rw [ha]
  change P[X (n+1) | F n] ω - P[X n | F n] ω = _
  rw [hx,hn]
  ring

/-- On the original innovation filtration each of the three martingale
conditions holds exactly at θ=1. -/
theorem gaussian_ar_exam_martingale_orders {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (θ : ℝ) (ε : ℕ → Ω → ℝ)
    (hm : ∀ k, Measurable (ε k)) (hi : iIndepFun ε P) (hl : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) :
    let X := gaussianARFromInnovations θ ε
    let F := Filtration.natural ε (fun n => (hm n).stronglyMeasurable)
    (Martingale X F P ↔ θ=1) ∧ (Submartingale X F P ↔ θ=1) ∧ (Supermartingale X F P ↔ θ=1) := by
  intro X F
  obtain ⟨had,hI,hpred,_⟩ := gaussian_ar_exam_innovation_drift P θ ε hm hi hl
  have hmart (h : θ=1) : Martingale X F P := by
    apply martingale_nat had hI
    intro n
    simpa only [h,one_mul] using (hpred n).symm
  have sign (a : ℝ) (ha : ∀ᵐ ω ∂P, 0 ≤ a*ε 0 ω) : a=0 := by
    have hI0 := (hI 0).const_mul a
    have hzero : (∫ ω, a*ε 0 ω ∂P) = 0 := by rw [integral_const_mul,(hl 0).integral_eq,integral_id_gaussianReal,mul_zero]
    have hz := (integral_eq_zero_iff_of_nonneg_ae ha hI0).mp hzero
    by_contra hne
    have hε : ε 0 =ᵐ[P] fun _ => 0 := by
      filter_upwards [hz] with ω hω
      exact (mul_eq_zero.mp hω).resolve_left hne
    let := nullSingletonClass_gaussianReal (μ := 0) (one_ne_zero : (1 : NNReal) ≠ 0)
    have hns : ∀ᵐ ω ∂P, ε 0 ω ≠ 0 :=
      (hl 0).ae_iff (by fun_prop) |>.mpr ((gaussianReal 0 1).ae_ne 0)
    obtain ⟨ω,ha,hb⟩ := (hns.and hε).exists
    exact ha hb
  have hsub (hs : Submartingale X F P) : θ=1 := by
    have hz := sign (θ-1) (by
      filter_upwards [hs.ae_le_condExp (Nat.zero_le 1), hpred 0] with ω hle he
      change X 0 ω ≤ P[X 1 | F 0] ω at hle
      rw [he] at hle
      change 0 ≤ (θ-1)*X 0 ω
      linarith)
    linarith
  have hsup (hs : Supermartingale X F P) : θ=1 := by
    have hz := sign (1-θ) (by
      filter_upwards [hs.condExp_ae_le (Nat.zero_le 1), hpred 0] with ω hle he
      change P[X 1 | F 0] ω ≤ X 0 ω at hle
      rw [he] at hle
      change 0 ≤ (1-θ)*X 0 ω
      linarith)
    linarith
  exact ⟨⟨fun h => hsub h.submartingale,hmart⟩,⟨hsub,fun h => (hmart h).submartingale⟩,
    ⟨hsup,fun h => (hmart h).supermartingale⟩⟩

end ProSto.Gaussian
