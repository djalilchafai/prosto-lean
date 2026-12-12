import ProSto.Poisson.SourceExam2425DiffusionJumps

/-!
# Examen 2024-2025, exercice « Diffusion et sauts », questions 3 et 4

Source: examen-prosto-2024-2025.tex:129-132 (questions) and 523-554 (solution).
Same original model as `SourceExam2425DiffusionJumps`.
-/

open MeasureTheory ProbabilityTheory Filter Complex
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Poisson

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {E Z : ℕ → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {rate : ℝ} {μ : Measure ℝ}

omit [IsProbabilityMeasure P] in
theorem exam2425_eLpNorm_two_eq {f : Ω → ℝ} (hf : MemLp f 2 P) :
    eLpNorm f 2 P = ENNReal.ofReal (Real.sqrt (∫ ω, (f ω)^2 ∂P)) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  congr 1
  rw [Real.sqrt_eq_rpow]
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs]
  congr 1
  · congr 1; funext ω
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  · norm_num


namespace Exam2425DiffusionJumpModel

/-- Fixed-size sums of the iid marks: `E((Z₁+⋯+Zₙ)²) = n(σ²+m²)+n(n-1)m²`. -/
theorem fixedSum_second_moment (h : Exam2425DiffusionJumpModel P E Z B rate μ)
    (hμ2 : MemLp (fun x : ℝ => x) 2 μ) (n : ℕ) :
    MemLp (fun ω => ∑ i ∈ Finset.range n, Z i ω) 2 P ∧
    (∫ ω, (∑ i ∈ Finset.range n, Z i ω)^2 ∂P) =
      n * (Var[id; μ] + (∫ x, x ∂μ)^2) + n * (n - 1) * (∫ x, x ∂μ)^2 := by
  have hL : ∀ i, MemLp (Z i) 2 P := fun i => (h.mark_law i).memLp hμ2
  have hS : MemLp (fun ω => ∑ i ∈ Finset.range n, Z i ω) 2 P := by
    exact memLp_finsetSum (Finset.range n) (fun i _ => hL i)
  refine ⟨hS, ?_⟩
  have hvar := IndepFun.variance_sum (X := Z) (s := Finset.range n) (μ := P)
    (fun i _ => hL i) (fun i _ j _ hij => h.mark_independent.indepFun hij)
  have hVi : ∀ i, Var[Z i; P] = Var[id; μ] := fun i => (h.mark_law i).variance_eq
  have hEi : ∀ i, (∫ ω, Z i ω ∂P) = ∫ x, x ∂μ := fun i => (h.mark_law i).integral_eq
  simp only [hVi, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hvar
  have hsum_fun : (∑ i ∈ Finset.range n, Z i) = fun ω => ∑ i ∈ Finset.range n, Z i ω := by
    funext ω; simp [Finset.sum_apply]
  rw [hsum_fun, variance_eq_sub hS] at hvar
  have hmean : (∫ ω, ∑ i ∈ Finset.range n, Z i ω ∂P) = n * ∫ x, x ∂μ := by
    rw [integral_finsetSum _ (fun i _ => (hL i).integrable one_le_two)]
    simp [hEi]
  rw [hmean] at hvar
  have hsq : (∫ ω, (∑ i ∈ Finset.range n, Z i ω)^2 ∂P) =
      P[(fun ω => ∑ i ∈ Finset.range n, Z i ω) ^ 2] := rfl
  rw [hsq]
  linear_combination hvar

theorem count_real_moments (h : Exam2425DiffusionJumpModel P E Z B rate μ) (t : ℝ≥0) :
    Integrable (fun ω => (sourcePoissonCount (fun i => E i ω) t : ℝ)) P ∧
    Integrable (fun ω => (sourcePoissonCount (fun i => E i ω) t : ℝ)^2) P ∧
    (∫ ω, (sourcePoissonCount (fun i => E i ω) t : ℝ) ∂P) = rate * t ∧
    (∫ ω, (sourcePoissonCount (fun i => E i ω) t : ℝ)^2 ∂P) = (rate * t)^2 + rate * t := by
  let r : ℝ≥0 := ⟨rate * t, mul_nonneg h.rate_pos.le t.prop⟩
  have hcast : HasLaw (Nat.cast : ℕ → ℝ) (realPoissonUnitLaw r) (poissonMeasure r) :=
    ⟨by fun_prop, rfl⟩
  have hh : HasLaw (fun ω => (sourcePoissonCount (fun i => E i ω) t : ℝ))
      (realPoissonUnitLaw r) P := hcast.comp (h.count_law t)
  have h2 := poissonBus_real_poisson_second r
  refine ⟨hh.integrable (integrable_id_realPoissonUnitLaw r),
    hh.integrable_comp (f := fun x : ℝ => x^2) h2.1, ?_, ?_⟩
  · rw [hh.integral_eq, integral_id_realPoissonUnitLaw]; rfl
  · have := hh.integral_comp (f := fun x : ℝ => x^2) (by fun_prop)
    simp only [Function.comp_def] at this
    rw [this, h2.2]; rfl

/-- The compound sum has a finite second moment when `μ` does. -/
theorem compound_sq_integrable (h : Exam2425DiffusionJumpModel P E Z B rate μ)
    (hμ2 : MemLp (fun x : ℝ => x) 2 μ) (t : ℝ≥0) :
    Integrable (fun ω => (insuranceCompoundPoissonSum E Z t ω)^2) P := by
  set N : Ω → ℕ := fun ω => sourcePoissonCount (fun i => E i ω) t with hNdef
  have hN : Measurable N := h.count_measurable t
  let A : Ω → (ℕ → ℝ) := fun ω i => Z i ω
  have hA : Measurable A := measurable_pi_iff.mpr h.mark_measurable
  let r : ℝ≥0 := ⟨rate * t, mul_nonneg h.rate_pos.le t.prop⟩
  have hjoint : P.map (fun ω => (N ω, A ω)) = (P.map N).prod (P.map A) :=
    (h.count_indep_marks t).map_prod_eq_prod_map_map hN.aemeasurable hA.aemeasurable
  let H : ℕ × (ℕ → ℝ) → ℝ := fun p => (insuranceCompoundRandomSum p)^2
  have hH : Measurable H := insuranceCompoundRandomSum_measurable.pow_const 2
  suffices hInt : Integrable H (P.map (fun ω => (N ω, A ω))) by
    exact (integrable_map_measure hH.aestronglyMeasurable (hN.prodMk hA).aemeasurable).mp hInt
  have : IsProbabilityMeasure (P.map A) :=
    (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).2 inferInstance
  rw [hjoint, (h.count_law t).map_eq, integrable_prod_iff hH.aestronglyMeasurable]
  have hfix : ∀ n : ℕ, Integrable (fun a => H (n, a)) (P.map A) ∧
      (∫ a, ‖H (n, a)‖ ∂P.map A) =
        n * (Var[id; μ] + (∫ x, x ∂μ)^2) + n * (n - 1) * (∫ x, x ∂μ)^2 := by
    intro n
    have hm : Measurable (fun a : ℕ → ℝ => H (n, a)) := hH.comp (measurable_const.prodMk measurable_id)
    obtain ⟨hS, hmom⟩ := h.fixedSum_second_moment hμ2 n
    refine ⟨(integrable_map_measure hm.aestronglyMeasurable hA.aemeasurable).mpr ?_, ?_⟩
    · exact hS.integrable_sq
    · rw [integral_map hA.aemeasurable hm.norm.aestronglyMeasurable]
      simp only [H, insuranceCompoundRandomSum, Real.norm_eq_abs, abs_pow, sq_abs, A]
      exact hmom
  refine ⟨Filter.Eventually.of_forall (fun n => (hfix n).1), ?_⟩
  have hN1 : Integrable (fun n : ℕ => (n : ℝ)) (poissonMeasure r) :=
    (integrable_map_measure (f := (Nat.cast : ℕ → ℝ)) (g := id)
      (by fun_prop) (by fun_prop)).mp (integrable_id_realPoissonUnitLaw r)
  have hN2 : Integrable (fun n : ℕ => (n : ℝ)^2) (poissonMeasure r) :=
    (integrable_map_measure (f := (Nat.cast : ℕ → ℝ)) (g := fun x : ℝ => x^2)
      (by fun_prop) (by fun_prop)).mp (poissonBus_real_poisson_second r).1
  have hq : Integrable (fun n : ℕ => (n : ℝ) * Var[id; μ] + (n : ℝ)^2 * (∫ x, x ∂μ)^2)
      (poissonMeasure r) := (hN1.mul_const _).add (hN2.mul_const _)
  refine hq.congr (Filter.Eventually.of_forall (fun n => ?_))
  simp only
  rw [(hfix n).2]
  ring

/-- Solution 533-540, conditional step:
`E((∑_{k ≤ N_t} Z_k)² | N_t) = N_t(σ²+m²) + N_t(N_t-1)m²`. -/
theorem compound_sq_condExp (h : Exam2425DiffusionJumpModel P E Z B rate μ)
    (hμ2 : MemLp (fun x : ℝ => x) 2 μ) (t : ℝ≥0) :
    P[(fun ω => (insuranceCompoundPoissonSum E Z t ω)^2) |
        MeasurableSpace.comap (fun ω => sourcePoissonCount (fun i => E i ω) t) inferInstance]
      =ᵐ[P] (fun ω => (sourcePoissonCount (fun i => E i ω) t : ℝ) * (Var[id; μ] + (∫ x, x ∂μ)^2) +
        (sourcePoissonCount (fun i => E i ω) t : ℝ) *
          ((sourcePoissonCount (fun i => E i ω) t : ℝ) - 1) * (∫ x, x ∂μ)^2) := by
  set N : Ω → ℕ := fun ω => sourcePoissonCount (fun i => E i ω) t with hNdef
  have hN : Measurable N := h.count_measurable t
  let f : Ω → ℝ := fun ω => (insuranceCompoundPoissonSum E Z t ω)^2
  let g : ℕ → Ω → ℝ := fun n ω => (∑ i ∈ Finset.range n, Z i ω)^2
  let q : ℕ → ℝ := fun n => n * (Var[id; μ] + (∫ x, x ∂μ)^2) + n * (n - 1) * (∫ x, x ∂μ)^2
  have hm : MeasurableSpace.comap N inferInstance ≤ ‹MeasurableSpace Ω› := hN.comap_le
  have hf : Integrable f P := h.compound_sq_integrable hμ2 t
  have hgm (n : ℕ) : Measurable (g n) :=
    (Finset.measurable_sum _ (fun i _ => h.mark_measurable i)).pow_const 2
  have hg (n : ℕ) : Integrable (g n) P := (h.fixedSum_second_moment hμ2 n).1.integrable_sq
  have hfixed (n : ℕ) : P[g n | MeasurableSpace.comap N inferInstance] =ᵐ[P] (fun _ => q n) := by
    let Aₙ : (ℕ → ℝ) → ℝ := fun a => (∑ i ∈ Finset.range n, a i)^2
    have hAₙ : Measurable Aₙ := by dsimp [Aₙ]; fun_prop
    have hind : IndepFun (g n) N P := (h.count_indep_marks t).symm.comp hAₙ measurable_id
    have hh := condExp_indep_eq (hgm n).comap_le hm
      (show StronglyMeasurable[MeasurableSpace.comap (g n) inferInstance] (g n) from
        (comap_measurable (g n)).stronglyMeasurable) hind
    have he := (h.fixedSum_second_moment hμ2 n).2
    exact hh.trans (Filter.Eventually.of_forall (fun _ => he))
  have hlocal (n : ℕ) : ∀ᵐ ω ∂P, N ω = n →
      P[f | MeasurableSpace.comap N inferInstance] ω = q n := by
    let s : Set Ω := {ω | N ω = n}
    have hs : MeasurableSet[MeasurableSpace.comap N inferInstance] s :=
      ⟨{n}, measurableSet_singleton n, rfl⟩
    have he : s.indicator f = s.indicator (g n) := by
      funext ω
      by_cases hn : ω ∈ s
      · rw [Set.indicator_of_mem hn, Set.indicator_of_mem hn]
        have hn' : N ω = n := hn
        simp only [f, g, insuranceCompoundPoissonSum]
        rw [show sourcePoissonCount (fun j => E j ω) t = n from hn']
      · rw [Set.indicator_of_notMem hn, Set.indicator_of_notMem hn]
    have hh := (condExp_indicator hf hs).symm.trans
      ((condExp_congr_ae (Filter.Eventually.of_forall (congrFun he))).trans
        (condExp_indicator (hg n) hs))
    filter_upwards [hh, hfixed n] with ω hw hfω hn
    have hn' : ω ∈ s := hn
    rw [Set.indicator_of_mem hn', Set.indicator_of_mem hn'] at hw
    exact hw.trans hfω
  filter_upwards [ae_all_iff.mpr hlocal] with ω hω
  exact hω (N ω) rfl

/-- Solution 533-540: `E((X_t-B_t)²) = λt(σ²+m²)+(λt)²m²`. -/
theorem compound_sq_expectation (h : Exam2425DiffusionJumpModel P E Z B rate μ)
    (hμ2 : MemLp (fun x : ℝ => x) 2 μ) (t : ℝ≥0) :
    (∫ ω, (exam2425Process E Z B t ω - B t ω)^2 ∂P) =
        ∫ ω, (P[(fun ω => (insuranceCompoundPoissonSum E Z t ω)^2) |
          MeasurableSpace.comap (fun ω => sourcePoissonCount (fun i => E i ω) t)
            inferInstance]) ω ∂P ∧
    (∫ ω, (P[(fun ω => (insuranceCompoundPoissonSum E Z t ω)^2) |
          MeasurableSpace.comap (fun ω => sourcePoissonCount (fun i => E i ω) t)
            inferInstance]) ω ∂P) =
        ∫ ω, ((sourcePoissonCount (fun i => E i ω) t : ℝ) * (Var[id; μ] + (∫ x, x ∂μ)^2) +
          (sourcePoissonCount (fun i => E i ω) t : ℝ) *
            ((sourcePoissonCount (fun i => E i ω) t : ℝ) - 1) * (∫ x, x ∂μ)^2) ∂P ∧
    (∫ ω, ((sourcePoissonCount (fun i => E i ω) t : ℝ) * (Var[id; μ] + (∫ x, x ∂μ)^2) +
          (sourcePoissonCount (fun i => E i ω) t : ℝ) *
            ((sourcePoissonCount (fun i => E i ω) t : ℝ) - 1) * (∫ x, x ∂μ)^2) ∂P) =
        rate * t * (Var[id; μ] + (∫ x, x ∂μ)^2) + (rate * t)^2 * (∫ x, x ∂μ)^2 := by
  have hN : Measurable (fun ω => sourcePoissonCount (fun i => E i ω) t) := h.count_measurable t
  obtain ⟨h1, h2, he1, he2⟩ := h.count_real_moments t
  refine ⟨?_, integral_congr_ae (h.compound_sq_condExp hμ2 t), ?_⟩
  · rw [integral_condExp hN.comap_le]
    congr 1; funext ω; simp [exam2425Process]
  · have hexp : ∀ ω, ((sourcePoissonCount (fun i => E i ω) t : ℝ) * (Var[id; μ] + (∫ x, x ∂μ)^2) +
          (sourcePoissonCount (fun i => E i ω) t : ℝ) *
            ((sourcePoissonCount (fun i => E i ω) t : ℝ) - 1) * (∫ x, x ∂μ)^2) =
        (sourcePoissonCount (fun i => E i ω) t : ℝ) * Var[id; μ] +
          (sourcePoissonCount (fun i => E i ω) t : ℝ)^2 * (∫ x, x ∂μ)^2 := fun ω => by ring
    simp_rw [hexp]
    rw [integral_add (h1.mul_const _) (h2.mul_const _), integral_mul_const, integral_mul_const,
      he1, he2]
    ring

/-- Solution 530: `E(B_t²) = t → 0`, hence `B_t → 0` in `L²`. -/
theorem brownian_L2_smallTime (h : Exam2425DiffusionJumpModel P E Z B rate μ) :
    (∀ t : ℝ≥0, MemLp (B t) 2 P ∧ (∫ ω, (B t ω)^2 ∂P) = t) ∧
    Tendsto (fun t : ℝ≥0 => ∫ ω, (B t ω)^2 ∂P) (𝓝 0) (𝓝 0) ∧
    Tendsto (fun t : ℝ≥0 => eLpNorm (B t) 2 P) (𝓝 0) (𝓝 0) := by
  have hmom : ∀ t : ℝ≥0, MemLp (B t) 2 P ∧ (∫ ω, (B t ω)^2 ∂P) = t := by
    intro t
    have hlaw := h.brownian.hasLaw_eval t
    refine ⟨hlaw.memLp (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top), ?_⟩
    have he := hlaw.integral_comp (f := fun x : ℝ => x^2) (by fun_prop)
    simp only [Function.comp_def] at he
    rw [he]
    have hv := variance_eq_integral (μ := gaussianReal 0 t) (X := id) aemeasurable_id
    rw [variance_id_gaussianReal] at hv
    simp only [id, integral_id_gaussianReal, sub_zero] at hv
    exact hv.symm
  have hint : (fun t : ℝ≥0 => ∫ ω, (B t ω)^2 ∂P) = fun t : ℝ≥0 => (t : ℝ) := by
    funext t; exact (hmom t).2
  have hlim : Tendsto (fun t : ℝ≥0 => ∫ ω, (B t ω)^2 ∂P) (𝓝 0) (𝓝 0) := by
    rw [hint]
    have := (NNReal.continuous_coe.tendsto (0 : ℝ≥0))
    simpa using this
  refine ⟨hmom, hlim, ?_⟩
  have he : (fun t : ℝ≥0 => eLpNorm (B t) 2 P) =
      fun t => ENNReal.ofReal (Real.sqrt (∫ ω, (B t ω)^2 ∂P)) := by
    funext t; exact exam2425_eLpNorm_two_eq (hmom t).1
  rw [he]
  have hc : Tendsto (fun x : ℝ => ENNReal.ofReal (Real.sqrt x)) (𝓝 0) (𝓝 0) := by
    have := (ENNReal.continuous_ofReal.comp Real.continuous_sqrt).tendsto 0
    simpa [Function.comp_def] using this
  exact hc.comp hlim

/-- Solution 531-540 and Question 3 (`L²` part): if `μ` has a second moment,
`X_t - B_t → 0` and `X_t → 0` in `L²` as `t → 0`. -/
theorem process_L2_smallTime (h : Exam2425DiffusionJumpModel P E Z B rate μ)
    (hμ2 : MemLp (fun x : ℝ => x) 2 μ) :
    (∀ t : ℝ≥0, MemLp (fun ω => exam2425Process E Z B t ω - B t ω) 2 P) ∧
    Tendsto (fun t : ℝ≥0 => ∫ ω, (exam2425Process E Z B t ω - B t ω)^2 ∂P) (𝓝 0) (𝓝 0) ∧
    Tendsto (fun t : ℝ≥0 => eLpNorm (fun ω => exam2425Process E Z B t ω - B t ω) 2 P)
      (𝓝 0) (𝓝 0) ∧
    (∀ t : ℝ≥0, MemLp (exam2425Process E Z B t) 2 P) ∧
    Tendsto (fun t : ℝ≥0 => eLpNorm (exam2425Process E Z B t) 2 P) (𝓝 0) (𝓝 0) := by
  have hdiff : ∀ t : ℝ≥0, (fun ω => exam2425Process E Z B t ω - B t ω) =
      insuranceCompoundPoissonSum E Z t := by
    intro t; funext ω; simp [exam2425Process]
  have hS2 : ∀ t : ℝ≥0, MemLp (fun ω => exam2425Process E Z B t ω - B t ω) 2 P := by
    intro t
    rw [hdiff t]
    exact (memLp_two_iff_integrable_sq (h.compound_measurable t).aestronglyMeasurable).mpr
      (h.compound_sq_integrable hμ2 t)
  have hval : ∀ t : ℝ≥0, (∫ ω, (exam2425Process E Z B t ω - B t ω)^2 ∂P) =
      rate * t * (Var[id; μ] + (∫ x, x ∂μ)^2) + (rate * t)^2 * (∫ x, x ∂μ)^2 := by
    intro t
    obtain ⟨a, b, c⟩ := h.compound_sq_expectation hμ2 t
    rw [a, b, c]
  have hlim : Tendsto (fun t : ℝ≥0 => ∫ ω, (exam2425Process E Z B t ω - B t ω)^2 ∂P)
      (𝓝 0) (𝓝 0) := by
    simp_rw [hval]
    have hc : Continuous (fun t : ℝ≥0 => rate * (t : ℝ) * (Var[id; μ] + (∫ x, x ∂μ)^2) +
        (rate * (t : ℝ))^2 * (∫ x, x ∂μ)^2) := by fun_prop
    simpa using hc.tendsto 0
  have hc : Tendsto (fun x : ℝ => ENNReal.ofReal (Real.sqrt x)) (𝓝 0) (𝓝 0) := by
    have := (ENNReal.continuous_ofReal.comp Real.continuous_sqrt).tendsto 0
    simpa [Function.comp_def] using this
  have hSn : Tendsto (fun t : ℝ≥0 => eLpNorm (fun ω => exam2425Process E Z B t ω - B t ω) 2 P)
      (𝓝 0) (𝓝 0) := by
    have he : (fun t : ℝ≥0 => eLpNorm (fun ω => exam2425Process E Z B t ω - B t ω) 2 P) =
        fun t => ENNReal.ofReal (Real.sqrt (∫ ω, (exam2425Process E Z B t ω - B t ω)^2 ∂P)) := by
      funext t; exact exam2425_eLpNorm_two_eq (hS2 t)
    rw [he]; exact hc.comp hlim
  obtain ⟨hBm, -, hBn⟩ := h.brownian_L2_smallTime
  have hsplit : ∀ t : ℝ≥0, exam2425Process E Z B t =
      B t + (fun ω => exam2425Process E Z B t ω - B t ω) := by
    intro t; funext ω; simp
  have hX2 : ∀ t : ℝ≥0, MemLp (exam2425Process E Z B t) 2 P := by
    intro t; rw [hsplit t]; exact (hBm t).1.add (hS2 t)
  refine ⟨hS2, hlim, hSn, hX2, ?_⟩
  have hsum := hBn.add hSn
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => bot_le) (fun t => ?_)
  conv_lhs => rw [hsplit t]
  exact eLpNorm_add_le (f := B t) (g := fun ω => exam2425Process E Z B t ω - B t ω)
    (μ := P) (p := 2) one_le_two

/-- Solution 523-526 with its footnote: `N_t → 0` as `t → 0`; the first jump time
`T₁` has law `Exp(λ)`, `N_t = N_0 = 0` for `t < T₁`, and `T₁ > 0` a.s. -/
theorem count_smallTime (h : Exam2425DiffusionJumpModel P E Z B rate μ) :
    HasLaw (fun ω => sourcePoissonArrival (fun i => E i ω) 1) (expMeasure rate) P ∧
    ∀ᵐ ω ∂P, 0 < sourcePoissonArrival (fun i => E i ω) 1 ∧
      (∀ t : ℝ≥0, (t : ℝ) < sourcePoissonArrival (fun i => E i ω) 1 →
        sourcePoissonCount (fun i => E i ω) t = 0 ∧
        sourcePoissonCount (fun i => E i ω) t = sourcePoissonCount (fun i => E i ω) 0) ∧
      Tendsto (fun t : ℝ≥0 => sourcePoissonCount (fun i => E i ω) t) (𝓝 0) (𝓝 0) := by
  have harr : ∀ w : ℕ → ℝ, sourcePoissonArrival w 1 = w 0 := fun w => by
    simp [sourcePoissonArrival]
  refine ⟨?_, ?_⟩
  · have hfun : (fun ω => sourcePoissonArrival (fun i => E i ω) 1) = E 0 := by
      funext ω; exact harr _
    rw [hfun]; exact h.wait_law 0
  filter_upwards [sourcePoisson_clock_good_ae P E rate h.rate_pos h.wait_law h.wait_independent]
    with ω hω
  have hzero : ∀ t : ℝ≥0, (t : ℝ) < sourcePoissonArrival (fun i => E i ω) 1 →
      sourcePoissonCount (fun i => E i ω) t = 0 := by
    intro t ht
    apply (sourcePoissonCount_eq_iff_bracket _ t t.prop hω.1 hω.2 0).mpr
    refine ⟨?_, ht⟩
    simp [sourcePoissonArrival]
  have hpos : 0 < sourcePoissonArrival (fun i => E i ω) 1 := by rw [harr]; exact hω.1 0
  refine ⟨hpos, fun t ht => ⟨hzero t ht, ?_⟩, ?_⟩
  · rw [hzero t ht]
    have := hzero 0 (by simpa using hpos)
    simpa using this.symm
  · apply tendsto_nhds_of_eventually_eq
    have hnhds : {t : ℝ≥0 | (t : ℝ) < sourcePoissonArrival (fun i => E i ω) 1} ∈ 𝓝 (0 : ℝ≥0) :=
      (NNReal.continuous_coe.isOpen_preimage _ isOpen_Iio).mem_nhds (by simp only [Set.mem_ofPred_eq, NNReal.coe_zero]; exact hpos)
    filter_upwards [hnhds] with t ht
    exact hzero t ht

/-- Solution 528 and Question 3 (a.s. part): `B_t → B_0 = 0` and `X_t → 0` a.s. as `t → 0`. -/
theorem process_smallTime_ae (h : Exam2425DiffusionJumpModel P E Z B rate μ) :
    ∀ᵐ ω ∂P, B 0 ω = 0 ∧ Tendsto (fun t : ℝ≥0 => B t ω) (𝓝 0) (𝓝 0) ∧
      Tendsto (fun t : ℝ≥0 => exam2425Process E Z B t ω) (𝓝 0) (𝓝 0) := by
  filter_upwards [h.count_smallTime.2, h.brownian.tendsto_nhds_zero,
    h.brownian.eval_zero_ae_eq_zero] with ω hN hB hB0
  refine ⟨hB0, hB, ?_⟩
  have hS : ∀ᶠ t : ℝ≥0 in 𝓝 0, insuranceCompoundPoissonSum E Z t ω = 0 := by
    filter_upwards [hN.2.2 ((isOpen_discrete ({0} : Set ℕ)).mem_nhds (Set.mem_singleton 0))]
      with t ht
    have ht' : sourcePoissonCount (fun i => E i ω) t = 0 := ht
    simp [insuranceCompoundPoissonSum, ht']
  have h2 := hB.add (tendsto_nhds_of_eventually_eq hS)
  rw [add_zero] at h2
  exact h2

/-- Pathwise: a real function cannot have `liminf |f| = -∞`. -/
theorem _root_.ProSto.Poisson.exam2425_abs_liminf_ne_bot (f : ℝ≥0 → ℝ) :
    0 ≤ Filter.liminf (fun t : ℝ≥0 => ((|f t| : ℝ) : EReal)) atTop ∧
    Filter.liminf (fun t : ℝ≥0 => ((|f t| : ℝ) : EReal)) atTop ≠ ⊥ := by
  have h0 : (0 : EReal) ≤ Filter.liminf (fun t : ℝ≥0 => ((|f t| : ℝ) : EReal)) atTop :=
    Filter.le_liminf_of_le (h := Filter.Eventually.of_forall
      (fun t => by exact_mod_cast abs_nonneg (f t)))
  exact ⟨h0, fun hb => by rw [hb] at h0; exact absurd h0 (by decide)⟩

/-- Question 4 and solution 541-554: `limsup N_{|B_t|} = +∞` and `liminf N_{|B_t|} = 0` a.s.,
with the intermediate pathwise facts printed in the solution. -/
theorem oscillation (h : Exam2425DiffusionJumpModel P E Z B rate μ) :
    ∀ᵐ ω ∂P,
      Filter.limsup (fun t : ℝ≥0 => ((|B t ω| : ℝ) : EReal)) atTop = ⊤ ∧
      Tendsto (fun t : ℝ≥0 => sourcePoissonCount (fun i => E i ω) t) atTop atTop ∧
      Filter.limsup (fun t : ℝ≥0 =>
        (sourcePoissonCount (fun i => E i ω) (|B t ω|) : ℕ∞)) atTop = ⊤ ∧
      Filter.liminf (fun t : ℝ≥0 => (B t ω : EReal)) atTop = ⊥ ∧
      Continuous (fun t => B t ω) ∧
      ¬ BddAbove {t : ℝ≥0 | B t ω = 0} ∧
      Filter.liminf (fun t : ℝ≥0 => ((|B t ω| : ℝ) : EReal)) atTop = 0 ∧
      (⨅ t : ℝ≥0, (sourcePoissonCount (fun i => E i ω) t : ℕ∞)) = 0 ∧
      sourcePoissonCount (fun i => E i ω) 0 = 0 ∧
      Filter.liminf (fun t : ℝ≥0 =>
        (sourcePoissonCount (fun i => E i ω) (|B t ω|) : ℕ∞)) atTop = 0 := by
  filter_upwards [ProSto.Brownian.bmprop_full_source_paths h.brownian h.brownian_measurable,
    sourcePoisson_clock_good_ae P E rate h.rate_pos h.wait_law h.wait_independent,
    h.count_smallTime.2, h.brownian.cont] with ω hBm hGood hsmall hcont
  obtain ⟨-, ⟨-, -, -, hliminf⟩, hlevel, -⟩ := hBm
  have hfreq : ∀ a : ℝ, ∃ᶠ t : ℝ≥0 in atTop, B t ω = a := by
    intro a
    rw [Filter.frequently_atTop]
    intro R
    have hnb := hlevel a
    rw [not_bddAbove_iff] at hnb
    obtain ⟨t, ht, hRt⟩ := hnb R
    exact ⟨t, hRt.le, ht⟩
  have hN := sourcePoissonCount_tendsto_atTop _ hGood.1 hGood.2
  have hN0 : sourcePoissonCount (fun i => E i ω) 0 = 0 :=
    (hsmall.2.1 0 (by simpa using hsmall.1)).1
  -- limsup |B| = ⊤
  have hlimsupB : Filter.limsup (fun t : ℝ≥0 => ((|B t ω| : ℝ) : EReal)) atTop = ⊤ := by
    rw [EReal.eq_top_iff_forall_lt]
    intro y
    set c : ℝ := abs y + 1 with hc
    have hcpos : 0 < c := by positivity
    have hle : ((c : ℝ) : EReal) ≤
        Filter.limsup (fun t : ℝ≥0 => ((|B t ω| : ℝ) : EReal)) atTop :=
      Filter.le_limsup_of_frequently_le ((hfreq c).mono fun t ht => by
        rw [ht, abs_of_pos hcpos])
    refine lt_of_lt_of_le ?_ hle
    exact_mod_cast (show y < c by linarith [le_abs_self y])
  -- limsup N_{|B|} = ⊤
  have hlimsupN : Filter.limsup (fun t : ℝ≥0 =>
      (sourcePoissonCount (fun i => E i ω) (|B t ω|) : ℕ∞)) atTop = ⊤ := by
    rw [ENat.eq_top_iff_forall_ge]
    intro K
    obtain ⟨M, hM⟩ := (hN.eventually_ge_atTop K).exists
    exact Filter.le_limsup_of_frequently_le ((hfreq (M : ℝ)).mono fun t ht => by
      have habs : |B t ω| = (M : ℝ) := by rw [ht]; exact abs_of_nonneg M.prop
      rw [habs]
      exact_mod_cast hM)
  -- zeros unbounded
  have hzeros : ¬ BddAbove {t : ℝ≥0 | B t ω = 0} := hlevel 0
  have hliminfB : Filter.liminf (fun t : ℝ≥0 => ((|B t ω| : ℝ) : EReal)) atTop = 0 := by
    apply le_antisymm
    · exact Filter.liminf_le_of_frequently_le ((hfreq 0).mono fun t ht => by simp [ht])
    · exact (ProSto.Poisson.exam2425_abs_liminf_ne_bot (fun t => B t ω)).1
  have hinf : (⨅ t : ℝ≥0, (sourcePoissonCount (fun i => E i ω) t : ℕ∞)) = 0 := by
    apply le_antisymm _ (zero_le)
    refine (iInf_le _ (0 : ℝ≥0)).trans ?_
    simp [hN0]
  have hliminfN : Filter.liminf (fun t : ℝ≥0 =>
      (sourcePoissonCount (fun i => E i ω) (|B t ω|) : ℕ∞)) atTop = 0 := by
    apply le_antisymm _ (zero_le)
    exact Filter.liminf_le_of_frequently_le ((hfreq 0).mono fun t ht => by simp [ht, hN0])
  exact ⟨hlimsupB, hN, hlimsupN, hliminf, hcont, hzeros, hliminfB, hinf, hN0, hliminfN⟩

end Exam2425DiffusionJumpModel


/-! ### Source endpoints -/

/-- Question 3: `X_t → 0` a.s. as `t → 0`, and in `L²` when `μ` has a second moment. -/
theorem source_exam2425_diffusion_smallTime
    (h : Exam2425DiffusionJumpModel P E Z B rate μ) :
    (∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => exam2425Process E Z B t ω) (𝓝 0) (𝓝 0)) ∧
    (MemLp (fun x : ℝ => x) 2 μ →
      (∀ t : ℝ≥0, MemLp (exam2425Process E Z B t) 2 P) ∧
      Tendsto (fun t : ℝ≥0 => eLpNorm (exam2425Process E Z B t) 2 P) (𝓝 0) (𝓝 0)) := by
  refine ⟨?_, fun hμ2 => ?_⟩
  · filter_upwards [h.process_smallTime_ae] with ω hω using hω.2.2
  · obtain ⟨-, -, -, h4, h5⟩ := h.process_L2_smallTime hμ2
    exact ⟨h4, h5⟩

/-- Solution 523-526 and its footnote. -/
theorem source_exam2425_diffusion_count_smallTime
    (h : Exam2425DiffusionJumpModel P E Z B rate μ) :
    HasLaw (fun ω => sourcePoissonArrival (fun i => E i ω) 1) (expMeasure rate) P ∧
    ∀ᵐ ω ∂P, 0 < sourcePoissonArrival (fun i => E i ω) 1 ∧
      (∀ t : ℝ≥0, (t : ℝ) < sourcePoissonArrival (fun i => E i ω) 1 →
        sourcePoissonCount (fun i => E i ω) t = 0 ∧
        sourcePoissonCount (fun i => E i ω) t = sourcePoissonCount (fun i => E i ω) 0) ∧
      Tendsto (fun t : ℝ≥0 => sourcePoissonCount (fun i => E i ω) t) (𝓝 0) (𝓝 0) :=
  h.count_smallTime

/-- Solution 528. -/
theorem source_exam2425_diffusion_smallTime_ae
    (h : Exam2425DiffusionJumpModel P E Z B rate μ) :
    ∀ᵐ ω ∂P, B 0 ω = 0 ∧ Tendsto (fun t : ℝ≥0 => B t ω) (𝓝 0) (𝓝 0) ∧
      Tendsto (fun t : ℝ≥0 => exam2425Process E Z B t ω) (𝓝 0) (𝓝 0) :=
  h.process_smallTime_ae

/-- Solution 530. -/
theorem source_exam2425_diffusion_brownian_L2
    (h : Exam2425DiffusionJumpModel P E Z B rate μ) :
    (∀ t : ℝ≥0, MemLp (B t) 2 P ∧ (∫ ω, (B t ω)^2 ∂P) = t) ∧
    Tendsto (fun t : ℝ≥0 => ∫ ω, (B t ω)^2 ∂P) (𝓝 0) (𝓝 0) ∧
    Tendsto (fun t : ℝ≥0 => eLpNorm (B t) 2 P) (𝓝 0) (𝓝 0) :=
  h.brownian_L2_smallTime

/-- Solution 531-540: with `m` the mean and `σ² = Var(μ)`, the conditional identity,
the printed chain of expectations and `X_t - B_t → 0` in `L²`. -/
theorem source_exam2425_diffusion_jump_L2
    (h : Exam2425DiffusionJumpModel P E Z B rate μ) (hμ2 : MemLp (fun x : ℝ => x) 2 μ) :
    (∀ t : ℝ≥0,
      P[(fun ω => (insuranceCompoundPoissonSum E Z t ω)^2) |
          MeasurableSpace.comap (fun ω => sourcePoissonCount (fun i => E i ω) t) inferInstance]
        =ᵐ[P] (fun ω => (sourcePoissonCount (fun i => E i ω) t : ℝ) *
            (Var[id; μ] + (∫ x, x ∂μ)^2) +
          (sourcePoissonCount (fun i => E i ω) t : ℝ) *
            ((sourcePoissonCount (fun i => E i ω) t : ℝ) - 1) * (∫ x, x ∂μ)^2)) ∧
    (∀ t : ℝ≥0,
      (∫ ω, (exam2425Process E Z B t ω - B t ω)^2 ∂P) =
          ∫ ω, (P[(fun ω => (insuranceCompoundPoissonSum E Z t ω)^2) |
            MeasurableSpace.comap (fun ω => sourcePoissonCount (fun i => E i ω) t)
              inferInstance]) ω ∂P ∧
      (∫ ω, (P[(fun ω => (insuranceCompoundPoissonSum E Z t ω)^2) |
            MeasurableSpace.comap (fun ω => sourcePoissonCount (fun i => E i ω) t)
              inferInstance]) ω ∂P) =
          ∫ ω, ((sourcePoissonCount (fun i => E i ω) t : ℝ) * (Var[id; μ] + (∫ x, x ∂μ)^2) +
            (sourcePoissonCount (fun i => E i ω) t : ℝ) *
              ((sourcePoissonCount (fun i => E i ω) t : ℝ) - 1) * (∫ x, x ∂μ)^2) ∂P ∧
      (∫ ω, ((sourcePoissonCount (fun i => E i ω) t : ℝ) * (Var[id; μ] + (∫ x, x ∂μ)^2) +
            (sourcePoissonCount (fun i => E i ω) t : ℝ) *
              ((sourcePoissonCount (fun i => E i ω) t : ℝ) - 1) * (∫ x, x ∂μ)^2) ∂P) =
          rate * t * (Var[id; μ] + (∫ x, x ∂μ)^2) + (rate * t)^2 * (∫ x, x ∂μ)^2) ∧
    (∀ t : ℝ≥0, MemLp (fun ω => exam2425Process E Z B t ω - B t ω) 2 P) ∧
    Tendsto (fun t : ℝ≥0 => ∫ ω, (exam2425Process E Z B t ω - B t ω)^2 ∂P) (𝓝 0) (𝓝 0) ∧
    Tendsto (fun t : ℝ≥0 => eLpNorm (fun ω => exam2425Process E Z B t ω - B t ω) 2 P)
      (𝓝 0) (𝓝 0) := by
  obtain ⟨h1, h2, h3, -, -⟩ := h.process_L2_smallTime hμ2
  exact ⟨fun t => h.compound_sq_condExp hμ2 t, fun t => h.compound_sq_expectation hμ2 t,
    h1, h2, h3⟩

/-- Question 4 and solution 541-554. -/
theorem source_exam2425_diffusion_oscillation
    (h : Exam2425DiffusionJumpModel P E Z B rate μ) :
    ∀ᵐ ω ∂P,
      Filter.limsup (fun t : ℝ≥0 => ((|B t ω| : ℝ) : EReal)) atTop = ⊤ ∧
      Tendsto (fun t : ℝ≥0 => sourcePoissonCount (fun i => E i ω) t) atTop atTop ∧
      Filter.limsup (fun t : ℝ≥0 =>
        (sourcePoissonCount (fun i => E i ω) (|B t ω|) : ℕ∞)) atTop = ⊤ ∧
      Filter.liminf (fun t : ℝ≥0 => (B t ω : EReal)) atTop = ⊥ ∧
      Continuous (fun t => B t ω) ∧
      ¬ BddAbove {t : ℝ≥0 | B t ω = 0} ∧
      Filter.liminf (fun t : ℝ≥0 => ((|B t ω| : ℝ) : EReal)) atTop = 0 ∧
      (⨅ t : ℝ≥0, (sourcePoissonCount (fun i => E i ω) t : ℕ∞)) = 0 ∧
      sourcePoissonCount (fun i => E i ω) 0 = 0 ∧
      Filter.liminf (fun t : ℝ≥0 =>
        (sourcePoissonCount (fun i => E i ω) (|B t ω|) : ℕ∞)) atTop = 0 :=
  h.oscillation

/-- Solution 550, literal `liminf |B_t| = -∞`: FALSE for every path (the liminf of a
nonnegative function is `≥ 0`); corrected companion: `liminf B_t = -∞` a.s. (and
`liminf |B_t| = 0` a.s.), on a model that genuinely exists. -/
theorem source_exam2425_diffusion_abs_liminf_counterexample
    (h : Exam2425DiffusionJumpModel P E Z B rate μ) :
    (∀ ω, Filter.liminf (fun t : ℝ≥0 => ((|B t ω| : ℝ) : EReal)) atTop ≠ ⊥) ∧
    (∀ᵐ ω ∂P, Filter.liminf (fun t : ℝ≥0 => (B t ω : EReal)) atTop = ⊥ ∧
      Filter.liminf (fun t : ℝ≥0 => ((|B t ω| : ℝ) : EReal)) atTop = 0) := by
  refine ⟨fun ω => (exam2425_abs_liminf_ne_bot (fun t => B t ω)).2, ?_⟩
  filter_upwards [h.oscillation] with ω hω
  exact ⟨hω.2.2.2.1, hω.2.2.2.2.2.2.1⟩

end ProSto.Poisson
