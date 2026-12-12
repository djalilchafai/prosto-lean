import ProSto.Martingales.SourceMartingaleCltIndependentSums
import Mathlib.Probability.CentralLimitTheorem

/-! ch-martingales.tex lines 2789–2802: condition (i) of Theorem `tlcmart` cannot
be replaced by `P(⟨M⟩_n > 0) = 1` for `n` large. Counterexample:
`M_n = A Σ_{k=1}^n ε_k`, `F_n = σ(A, ε_1, …, ε_n)`, `A ∼ (δ_1+δ_2)/2` independent of
the iid Rademacher `ε_k ∼ (δ_{-1}+δ_1)/2`. Then `⟨M⟩_n = nA² > 0` a.s., the
Lindeberg condition holds with `σ_n = √n` (increments bounded by `2`), (i) fails,
and `M_n/√n` converges in law to the mixture `½N(0,1) + ½N(0,4)`, not to `N(0,1)`.

The probability space is constructed explicitly: `Ω = ℝ^ℕ` with the product of the
laws of `A = ω 0` and `ε_k = ω k` (`k ≥ 1`). -/
open MeasureTheory ProbabilityTheory Filter Complex
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Martingales

/-- Two-point law `(δ_a + δ_b)/2`. -/
def sourceTwoPoint (a b : ℝ) : Measure ℝ := (1/2 : ℝ≥0∞) • (Measure.dirac a + Measure.dirac b)

instance (a b : ℝ) : IsProbabilityMeasure (sourceTwoPoint a b) := by
  constructor
  simp only [sourceTwoPoint, smul_apply, add_apply, measure_univ, smul_eq_mul]
  rw [← two_mul, ← mul_assoc, ENNReal.div_mul_cancel (by norm_num) (by norm_num), one_mul]

theorem sourceTwoPoint_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    (a b : ℝ) (f : ℝ → E) :
    ∫ x, f x ∂sourceTwoPoint a b = (1/2 : ℝ) • (f a + f b) := by
  rw [sourceTwoPoint, integral_smul_measure, integral_add_measure
    (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top), integral_dirac, integral_dirac]
  congr 1
  simp

theorem sourceTwoPoint_ae (a b : ℝ) : ∀ᵐ x ∂sourceTwoPoint a b, x = a ∨ x = b := by
  rw [ae_iff, sourceTwoPoint, smul_apply, add_apply]
  have h1 : Measure.dirac a {x : ℝ | ¬(x = a ∨ x = b)} = 0 := by
    rw [Measure.dirac_apply' _ (by measurability)]; simp
  have h2 : Measure.dirac b {x : ℝ | ¬(x = a ∨ x = b)} = 0 := by
    rw [Measure.dirac_apply' _ (by measurability)]; simp
  rw [h1, h2]; simp

/-- Laws of the coordinates: `A ∼ (δ_1+δ_2)/2` and `ε_k ∼ (δ_{-1}+δ_1)/2`. -/
def sourceAmplitudeLaw : ℕ → Measure ℝ
  | 0 => sourceTwoPoint 1 2
  | _+1 => sourceTwoPoint (-1) 1

instance (k : ℕ) : IsProbabilityMeasure (sourceAmplitudeLaw k) := by
  cases k <;> (simp only [sourceAmplitudeLaw]; infer_instance)

/-- The probability space of the counterexample. -/
def sourceAmplitudeP : Measure (ℕ → ℝ) := Measure.infinitePi sourceAmplitudeLaw

instance : IsProbabilityMeasure sourceAmplitudeP := by
  unfold sourceAmplitudeP; infer_instance

/-- Coordinates `W_0 = A`, `W_k = ε_k`. -/
def sourceAmpW (k : ℕ) (ω : ℕ → ℝ) : ℝ := ω k

theorem sourceAmpW_measurable (k : ℕ) : Measurable (sourceAmpW k) := measurable_pi_apply k

/-- `F_n = σ(A, ε_1, …, ε_n) = σ(W_0, …, W_n)`. -/
def sourceAmpF : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → ℝ)) where
  seq n := simpleWalkIncrementFiltration sourceAmpW sourceAmpW_measurable (n+1)
  mono' _ _ h := (simpleWalkIncrementFiltration sourceAmpW sourceAmpW_measurable).mono (by omega)
  le' n := (simpleWalkIncrementFiltration sourceAmpW sourceAmpW_measurable).le (n+1)

/-- `M_n = A (ε_1 + ⋯ + ε_n)`. -/
def sourceAmpM (n : ℕ) (ω : ℕ → ℝ) : ℝ := ω 0 * ∑ k ∈ Finset.range n, ω (k+1)

theorem sourceAmp_coord_measurable {i n : ℕ} (h : i ≤ n) :
    Measurable[sourceAmpF n] (sourceAmpW i) := by
  have hm : Measurable[sourceAmpF n] (simpleWalkIncrementHistory sourceAmpW (n+1)) := by
    change Measurable[simpleWalkPastSigma (simpleWalkIncrementHistory sourceAmpW (n+1))] _
    rw [simpleWalkPastSigma_eq_comap]; exact comap_measurable _
  exact (measurable_pi_apply (⟨i, by omega⟩ : Fin (n+1))).comp hm

theorem sourceAmp_law (k : ℕ) : sourceAmplitudeP.map (sourceAmpW k) = sourceAmplitudeLaw k :=
  Measure.infinitePi_map_eval _ k

theorem sourceAmp_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (k : ℕ) (f : ℝ → E) (hf : StronglyMeasurable f) :
    ∫ ω, f (sourceAmpW k ω) ∂sourceAmplitudeP = ∫ x, f x ∂sourceAmplitudeLaw k := by
  rw [← sourceAmp_law k, integral_map (sourceAmpW_measurable k).aemeasurable
    hf.aestronglyMeasurable]

theorem sourceAmp_ae (k : ℕ) :
    ∀ᵐ ω ∂sourceAmplitudeP, sourceAmpW k ω ∈ ({x | (k = 0 ∧ (x = 1 ∨ x = 2)) ∨
      (k ≠ 0 ∧ (x = -1 ∨ x = 1))} : Set ℝ) := by
  apply ae_of_ae_map (sourceAmpW_measurable k).aemeasurable
  rw [sourceAmp_law k]
  cases k with
  | zero => filter_upwards [sourceTwoPoint_ae 1 2] with x hx; simp [hx]
  | succ k => filter_upwards [sourceTwoPoint_ae (-1) 1] with x hx; simp [hx]

theorem sourceAmp_A_ae : ∀ᵐ ω ∂sourceAmplitudeP, ω 0 = 1 ∨ ω 0 = 2 := by
  filter_upwards [sourceAmp_ae 0] with ω h
  simpa [sourceAmpW] using h

theorem sourceAmp_eps_ae : ∀ᵐ ω ∂sourceAmplitudeP, ∀ k, ω (k+1) = -1 ∨ ω (k+1) = 1 := by
  apply ae_all_iff.mpr
  intro k
  filter_upwards [sourceAmp_ae (k+1)] with ω h
  simpa [sourceAmpW] using h

theorem sourceAmp_indep : iIndepFun sourceAmpW sourceAmplitudeP :=
  iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)

theorem sourceAmpM_bound : ∀ᵐ ω ∂sourceAmplitudeP, ∀ n, |sourceAmpM n ω| ≤ 2 * n := by
  filter_upwards [sourceAmp_A_ae, sourceAmp_eps_ae] with ω hA hε n
  have hA' : |ω 0| ≤ 2 := by rcases hA with h | h <;> rw [h] <;> norm_num
  have hS : |∑ k ∈ Finset.range n, ω (k+1)| ≤ n := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k ∈ Finset.range n, |ω (k+1)| ≤ ∑ k ∈ Finset.range n, (1:ℝ) :=
          Finset.sum_le_sum fun k _ => by rcases hε k with h | h <;> rw [h] <;> norm_num
      _ = n := by simp
  rw [sourceAmpM, abs_mul]
  nlinarith [abs_nonneg (ω 0), abs_nonneg (∑ k ∈ Finset.range n, ω (k+1))]

theorem sourceAmpM_memLp (n : ℕ) : MemLp (sourceAmpM n) 2 sourceAmplitudeP := by
  refine MemLp.of_bound ?_ (2 * n) ?_
  · exact (Measurable.mul (measurable_pi_apply 0)
      (Finset.measurable_sum (f := fun k (ω : ℕ → ℝ) => ω (k+1)) (Finset.range n)
        fun k _ => measurable_pi_apply (k+1))).aestronglyMeasurable
  · filter_upwards [sourceAmpM_bound] with ω h
    simpa [Real.norm_eq_abs] using h n

theorem sourceAmpM_measurable (n : ℕ) : Measurable[sourceAmpF n] (sourceAmpM n) := by
  have hA := sourceAmp_coord_measurable (n := n) (Nat.zero_le n)
  have hS : Measurable[sourceAmpF n] (fun ω : ℕ → ℝ => ∑ k ∈ Finset.range n, ω (k+1)) :=
    Finset.measurable_sum _ fun k hk =>
      sourceAmp_coord_measurable (n := n) (i := k+1) (by have := Finset.mem_range.mp hk; omega)
  exact hA.mul hS

/-- `E(ε_{n+1} | F_n) = 0` (independence). -/
theorem sourceAmp_eps_condExp (n : ℕ) :
    sourceAmplitudeP[sourceAmpW (n+1) | sourceAmpF n] =ᵐ[sourceAmplitudeP] 0 := by
  have hind := simpleWalkIncrement_independent_past sourceAmplitudeP sourceAmpW
    sourceAmpW_measurable sourceAmp_indep (n+1)
  have hb : (borel ℝ) = (inferInstance : MeasurableSpace ℝ) := BorelSpace.measurable_eq.symm
  rw [hb] at hind
  have hW : Measurable[MeasurableSpace.comap (sourceAmpW (n+1)) inferInstance] (sourceAmpW (n+1)) :=
    comap_measurable _
  have h := condExp_indep_eq (sourceAmpW_measurable (n+1)).comap_le (sourceAmpF.le n)
    hW.stronglyMeasurable hind
  have h0 : ∫ ω, sourceAmpW (n+1) ω ∂sourceAmplitudeP = 0 := by
    have := sourceAmp_integral (n+1) id stronglyMeasurable_id
    simp only [id] at this
    rw [this]
    simp [sourceAmplitudeLaw, sourceTwoPoint_integral]
  rw [h0] at h
  exact h

theorem sourceAmp_martingale : Martingale sourceAmpM sourceAmpF sourceAmplitudeP := by
  apply martingale_of_condExp_sub_eq_zero_nat
  · exact fun n => (sourceAmpM_measurable n).stronglyMeasurable
  · exact fun n => (sourceAmpM_memLp n).integrable one_le_two
  · intro n
    have hdiff : sourceAmpM (n+1) - sourceAmpM n = sourceAmpW 0 * sourceAmpW (n+1) := by
      funext ω; simp [sourceAmpM, sourceAmpW, Finset.sum_range_succ]; ring
    rw [hdiff]
    have hAm := (sourceAmp_coord_measurable (n := n) (Nat.zero_le n)).stronglyMeasurable
    have hint : Integrable (sourceAmpW 0 * sourceAmpW (n+1)) sourceAmplitudeP := by
      rw [← hdiff]
      exact ((sourceAmpM_memLp (n+1)).integrable one_le_two).sub
        ((sourceAmpM_memLp n).integrable one_le_two)
    have hεint : Integrable (sourceAmpW (n+1)) sourceAmplitudeP := by
      refine Integrable.of_bound (sourceAmpW_measurable (n+1)).aestronglyMeasurable 1 ?_
      filter_upwards [sourceAmp_eps_ae] with ω h
      rcases h n with h | h <;> simp [sourceAmpW, h]
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hAm hint hεint,
      sourceAmp_eps_condExp n] with ω h1 h2
    rw [h1]; simp [h2]

/-- `⟨M⟩_n = n A²` a.s. -/
theorem sourceAmp_bracket (n : ℕ) :
    obliqueBracket sourceAmpF sourceAmplitudeP sourceAmpM n =ᵐ[sourceAmplitudeP]
      fun ω => n * (ω 0)^2 := by
  have hk : ∀ k, obliqueBracketIncrement sourceAmpF sourceAmplitudeP sourceAmpM k
      =ᵐ[sourceAmplitudeP] fun ω => (ω 0)^2 := by
    intro k
    have hsq : (fun ω => (sourceAmpM (k+1) ω - sourceAmpM k ω)^2) =ᵐ[sourceAmplitudeP]
        fun ω => (ω 0)^2 := by
      filter_upwards [sourceAmp_eps_ae] with ω hε
      simp only [sourceAmpM, Finset.sum_range_succ]
      rcases hε k with h | h <;> rw [h] <;> ring
    have hAm : StronglyMeasurable[sourceAmpF k] (fun ω : ℕ → ℝ => (ω 0)^2) :=
      ((sourceAmp_coord_measurable (n := k) (Nat.zero_le k)).pow_const 2).stronglyMeasurable
    have hAint : Integrable (fun ω : ℕ → ℝ => (ω 0)^2) sourceAmplitudeP := by
      refine Integrable.of_bound ((measurable_pi_apply 0).pow_const 2).aestronglyMeasurable 4 ?_
      filter_upwards [sourceAmp_A_ae] with ω h
      rcases h with h | h <;> simp [h] <;> norm_num
    unfold obliqueBracketIncrement
    exact (condExp_congr_ae hsq).trans
      (by rw [condExp_of_stronglyMeasurable (sourceAmpF.le k) hAm hAint])
  filter_upwards [ae_all_iff.mpr hk] with ω hω
  simp only [obliqueBracket, Finset.sum_apply]
  rw [Finset.sum_congr rfl fun k _ => hω k]
  simp

/-- The mixture `½N(0,1) + ½N(0,4)`. -/
def sourceGaussianMixture : Measure ℝ :=
  (1/2 : ℝ≥0∞) • (gaussianReal 0 1 + gaussianReal 0 4)

instance : IsProbabilityMeasure sourceGaussianMixture := by
  constructor
  simp only [sourceGaussianMixture, smul_apply, add_apply, measure_univ,
    smul_eq_mul]
  rw [← two_mul, ← mul_assoc, ENNReal.div_mul_cancel (by norm_num) (by norm_num), one_mul]

theorem sourceGaussianMixture_charFun (t : ℝ) :
    charFun sourceGaussianMixture t =
      (1/2 : ℝ) • (cexp (-(t^2/2 : ℝ)) + cexp (-((2*t)^2/2 : ℝ))) := by
  rw [sourceGaussianMixture, charFun_apply_real, integral_smul_measure,
    integral_add_measure, ← charFun_apply_real, ← charFun_apply_real,
    charFun_gaussianReal, charFun_gaussianReal]
  · simp only [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    congr 2 <;> congr 1 <;> push_cast <;> ring
  · exact (integrable_const (1:ℝ)).mono' (by fun_prop) (Eventually.of_forall fun x => by
      rw [← Complex.ofReal_mul, norm_exp_ofReal_mul_I])
  · exact (integrable_const (1:ℝ)).mono' (by fun_prop) (Eventually.of_forall fun x => by
      rw [← Complex.ofReal_mul, norm_exp_ofReal_mul_I])

/-- Increments are bounded by `2`, so the Lindeberg condition holds with `σ_n = √n`. -/
theorem sourceAmp_lindeberg (δ : ℝ) (hδ : 0 < δ) :
    TendstoInMeasure sourceAmplitudeP
      (martingaleCltOriginalLindeberg sourceAmplitudeP sourceAmpF sourceAmpM
        (fun n => Real.sqrt n) δ) atTop (0 : (ℕ → ℝ) → ℝ) := by
  refine (source_bounded_increments_lindeberg sourceAmplitudeP sourceAmpF sourceAmpM
    (fun n => Real.sqrt n) (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) 2
    (fun k => ?_) δ hδ).2
  filter_upwards [sourceAmp_A_ae, sourceAmp_eps_ae] with ω hA hε
  have he : sourceAmpM (k+1) ω - sourceAmpM k ω = ω 0 * ω (k+1) := by
    simp [sourceAmpM, Finset.sum_range_succ]; ring
  rw [he]
  rcases hA with h | h <;> rcases hε k with h' | h' <;> rw [h, h'] <;> norm_num

theorem sourceAmp_prob_A_two : sourceAmplitudeP {ω | ω 0 = 2} = 1/2 := by
  have h := sourceAmp_law 0
  have hs : MeasurableSet ({2} : Set ℝ) := measurableSet_singleton 2
  have e : {ω : ℕ → ℝ | ω 0 = 2} = sourceAmpW 0 ⁻¹' {2} := by ext ω; simp [sourceAmpW]
  rw [e, ← Measure.map_apply (sourceAmpW_measurable 0) hs, h]
  simp only [sourceAmplitudeLaw, sourceTwoPoint, smul_apply, add_apply,
    smul_eq_mul]
  rw [Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs]
  simp

/-- `T_n = (ε_1 + ⋯ + ε_n)/√n`. -/
def sourceAmpT (n : ℕ) (ω : ℕ → ℝ) : ℝ :=
  (Real.sqrt n)⁻¹ * ∑ k ∈ Finset.range n, sourceAmpW (k+1) ω

theorem sourceAmpT_measurable (n : ℕ) : Measurable (sourceAmpT n) :=
  measurable_const.mul (Finset.measurable_sum (f := fun k => sourceAmpW (k+1)) (Finset.range n)
    fun k _ => sourceAmpW_measurable (k+1))

theorem sourceAmp_indep_A_T (n : ℕ) :
    IndepFun (sourceAmpW 0) (sourceAmpT n) sourceAmplitudeP := by
  classical
  let S1 : Finset ℕ := (Finset.range n).map ⟨fun k => k+1, add_left_injective 1⟩
  have hd : Disjoint ({0} : Finset ℕ) S1 := by
    rw [Finset.disjoint_singleton_left]; simp [S1]
  have h := sourceAmp_indep.indepFun_finset {0} S1 hd sourceAmpW_measurable
  have h2 := h.comp (φ := fun v : ({0} : Finset ℕ) → ℝ => v ⟨0, by simp⟩)
    (ψ := fun v : S1 → ℝ => (Real.sqrt n)⁻¹ * ∑ j : S1, v j)
    (show Measurable (fun v : ({0} : Finset ℕ) → ℝ => v ⟨0, by simp⟩) from
      measurable_pi_apply _) (measurable_const.mul
      (Finset.measurable_sum (f := fun (j : S1) (v : S1 → ℝ) => v j) Finset.univ fun j _ =>
      measurable_pi_apply j))
  have hT : sourceAmpT n = (fun v : S1 → ℝ => (Real.sqrt n)⁻¹ * ∑ j : S1, v j) ∘
      (fun a (i : S1) => sourceAmpW i a) := by
    funext ω
    simp only [Function.comp_apply, sourceAmpT]
    congr 1
    rw [Finset.sum_coe_sort S1 (fun j => sourceAmpW j ω), Finset.sum_map]
    rfl
  rw [hT]
  exact h2

theorem sourceAmp_charFun (n : ℕ) (t : ℝ) :
    charFun (sourceAmplitudeP.map (fun ω => sourceAmpM n ω / Real.sqrt n)) t =
      (1/2 : ℝ) • (charFun (sourceAmplitudeP.map (sourceAmpT n)) (t * 1) +
        charFun (sourceAmplitudeP.map (sourceAmpT n)) (t * 2)) := by
  have hY : (fun ω => sourceAmpM n ω / Real.sqrt n) = fun ω => sourceAmpW 0 ω * sourceAmpT n ω := by
    funext ω; simp only [sourceAmpM, sourceAmpT, sourceAmpW, div_eq_mul_inv]; ring
  have hjoint := (indepFun_iff_map_prod_eq_prod_map_map (sourceAmpW_measurable 0).aemeasurable
    (sourceAmpT_measurable n).aemeasurable).mp (sourceAmp_indep_A_T n)
  have hpair : Measurable (fun ω => (sourceAmpW 0 ω, sourceAmpT n ω)) :=
    (sourceAmpW_measurable 0).prodMk (sourceAmpT_measurable n)
  have hg : Measurable (fun p : ℝ × ℝ => cexp (t * (p.1 * p.2) * I)) := by fun_prop
  have hint : Integrable (fun p : ℝ × ℝ => cexp (t * (p.1 * p.2) * I))
      ((sourceAmplitudeP.map (sourceAmpW 0)).prod (sourceAmplitudeP.map (sourceAmpT n))) :=
    (integrable_const (1:ℝ)).mono' hg.aestronglyMeasurable (Eventually.of_forall fun p => by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, norm_exp_ofReal_mul_I])
  have hprod : Measurable (fun ω => sourceAmpW 0 ω * sourceAmpT n ω) :=
    (sourceAmpW_measurable 0).mul (sourceAmpT_measurable n)
  have e1 : (∫ p, cexp (t * (p.1 * p.2) * I) ∂(sourceAmplitudeP.map
        (fun ω => (sourceAmpW 0 ω, sourceAmpT n ω)))) =
      ∫ x, cexp (t * x * I) ∂(sourceAmplitudeP.map (fun ω => sourceAmpW 0 ω * sourceAmpT n ω)) := by
    rw [integral_map hpair.aemeasurable hg.aestronglyMeasurable,
      integral_map hprod.aemeasurable (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    beta_reduce; push_cast; ring
  rw [hY, charFun_apply_real, ← e1, hjoint, integral_prod _ hint, sourceAmp_law 0]
  simp only [sourceAmplitudeLaw]
  rw [sourceTwoPoint_integral]
  rw [charFun_apply_real, charFun_apply_real]
  have hc (c : ℝ) : (∫ y, cexp (↑t * (↑c * ↑y) * I) ∂(sourceAmplitudeP.map (sourceAmpT n))) =
      ∫ y, cexp (↑(t * c) * ↑y * I) ∂(sourceAmplitudeP.map (sourceAmpT n)) :=
    integral_congr_ae (ae_of_all _ fun y => by push_cast; ring_nf)
  rw [hc 1, hc 2]

theorem sourceAmp_eps_ident (i : ℕ) :
    IdentDistrib (fun ω : ℕ → ℝ => sourceAmpW (i+1) ω) (fun ω => sourceAmpW (0+1) ω)
      sourceAmplitudeP sourceAmplitudeP :=
  ⟨(sourceAmpW_measurable _).aemeasurable, (sourceAmpW_measurable _).aemeasurable, by
    change sourceAmplitudeP.map (sourceAmpW (i+1)) = sourceAmplitudeP.map (sourceAmpW (0+1))
    rw [sourceAmp_law, sourceAmp_law]; rfl⟩

theorem sourceAmp_charFun_T_tendsto (u : ℝ) :
    Tendsto (fun n => charFun (sourceAmplitudeP.map (sourceAmpT n)) u) atTop
      (𝓝 (cexp (-((u^2/2 : ℝ) : ℂ)))) := by
  have hindep : iIndepFun (fun k => sourceAmpW (k+1)) sourceAmplitudeP :=
    sourceAmp_indep.precomp (add_left_injective 1)
  have h0 : sourceAmplitudeP[sourceAmpW (0+1)] = 0 := by
    have := sourceAmp_integral 1 id stronglyMeasurable_id
    simp only [id] at this
    rw [this]; simp [sourceAmplitudeLaw, sourceTwoPoint_integral]
  have h1 : sourceAmplitudeP[sourceAmpW (0+1) ^ 2] = 1 := by
    have := sourceAmp_integral 1 (fun x => x^2) (continuous_pow 2).stronglyMeasurable
    simp only [Pi.pow_apply]
    rw [this]; norm_num [sourceAmplitudeLaw, sourceTwoPoint_integral]
  have h := tendsto_charFun_inv_sqrt_mul_pow (sourceAmpW_measurable (0+1)).aemeasurable h0 h1 u
  have he (n : ℕ) : charFun (sourceAmplitudeP.map (sourceAmpT n)) u =
      (charFun (sourceAmplitudeP.map (sourceAmpW (0+1))) ((Real.sqrt n)⁻¹ * u)) ^ n :=
    charFun_inv_sqrt_mul_sum hindep sourceAmp_eps_ident
  simp_rw [he]
  convert h using 2
  push_cast; ring

/-- `M_n/√n → ½N(0,1) + ½N(0,4)` in law. -/
theorem sourceAmp_tendsto_mixture :
    TendstoInDistribution (fun n ω => sourceAmpM n ω / Real.sqrt n) atTop id
      (fun _ => sourceAmplitudeP) sourceGaussianMixture := by
  refine ⟨fun n => ((sourceAmpM_measurable n).mono (sourceAmpF.le n) le_rfl).div_const _
    |>.aemeasurable, measurable_id.aemeasurable, ?_⟩
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t => ?_
  show Tendsto (fun n => charFun (sourceAmplitudeP.map (fun ω => sourceAmpM n ω / Real.sqrt n)) t)
    atTop (𝓝 (charFun (sourceGaussianMixture.map id) t))
  rw [Measure.map_id]
  simp_rw [sourceAmp_charFun]
  rw [sourceGaussianMixture_charFun]
  have h1 := sourceAmp_charFun_T_tendsto (t * 1)
  have h2 := sourceAmp_charFun_T_tendsto (t * 2)
  convert (h1.add h2).const_smul (1/2 : ℝ) using 3 <;> push_cast <;> ring_nf

/-- Lines 2789–2802 (refined target `random-amplitude-mixture-CLT`): the explicit
counterexample. `M` is a square-integrable martingale, `⟨M⟩_n = nA²`, so
`P(⟨M⟩_n > 0) = 1` for `n ≥ 1`, the Lindeberg condition holds with `σ_n = √n`,
condition (i) fails, and `M_n/√n` converges in law to `½N(0,1)+½N(0,4)`, hence not
to `N(0,1)`. -/
theorem source_random_amplitude_counterexample :
    Martingale sourceAmpM sourceAmpF sourceAmplitudeP ∧
    (∀ n, MemLp (sourceAmpM n) 2 sourceAmplitudeP) ∧
    sourceAmplitudeP.map (sourceAmpW 0) = sourceTwoPoint 1 2 ∧
    (∀ k, sourceAmplitudeP.map (sourceAmpW (k+1)) = sourceTwoPoint (-1) 1) ∧
    iIndepFun sourceAmpW sourceAmplitudeP ∧
    (∀ n, obliqueBracket sourceAmpF sourceAmplitudeP sourceAmpM n =ᵐ[sourceAmplitudeP]
      fun ω => n * (ω 0)^2) ∧
    (∀ n, 1 ≤ n → ∀ᵐ ω ∂sourceAmplitudeP,
      0 < obliqueBracket sourceAmpF sourceAmplitudeP sourceAmpM n ω) ∧
    (∀ k, ∀ᵐ ω ∂sourceAmplitudeP, |sourceAmpM (k+1) ω - sourceAmpM k ω| ≤ 2) ∧
    (∀ δ : ℝ, 0 < δ → TendstoInMeasure sourceAmplitudeP
      (martingaleCltOriginalLindeberg sourceAmplitudeP sourceAmpF sourceAmpM
        (fun n => Real.sqrt n) δ) atTop (0 : (ℕ → ℝ) → ℝ)) ∧
    ¬ TendstoInMeasure sourceAmplitudeP (fun n ω => obliqueBracket sourceAmpF sourceAmplitudeP
        sourceAmpM n ω / (Real.sqrt n)^2) atTop (fun _ => 1) ∧
    TendstoInDistribution (fun n ω => sourceAmpM n ω / Real.sqrt n) atTop id
      (fun _ => sourceAmplitudeP) sourceGaussianMixture ∧
    ¬ TendstoInDistribution (fun n ω => sourceAmpM n ω / Real.sqrt n) atTop id
      (fun _ => sourceAmplitudeP) (gaussianReal 0 1) := by
  have hbd : ∀ k, ∀ᵐ ω ∂sourceAmplitudeP, |sourceAmpM (k+1) ω - sourceAmpM k ω| ≤ 2 := by
    intro k
    filter_upwards [sourceAmp_A_ae, sourceAmp_eps_ae] with ω hA hε
    have he : sourceAmpM (k+1) ω - sourceAmpM k ω = ω 0 * ω (k+1) := by
      simp [sourceAmpM, Finset.sum_range_succ]; ring
    rw [he]
    rcases hA with h | h <;> rcases hε k with h' | h' <;> rw [h, h'] <;> norm_num
  refine ⟨sourceAmp_martingale, sourceAmpM_memLp, sourceAmp_law 0, fun k => sourceAmp_law (k+1),
    sourceAmp_indep, sourceAmp_bracket, ?_, hbd, sourceAmp_lindeberg, ?_,
    sourceAmp_tendsto_mixture, ?_⟩
  · intro n hn
    filter_upwards [sourceAmp_bracket n, sourceAmp_A_ae] with ω h hA
    rw [h]
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    rcases hA with hA | hA <;> rw [hA] <;> nlinarith
  · intro hV
    rw [tendstoInMeasure_iff_dist] at hV
    have h := (hV 1 one_pos).eventually (gt_mem_nhds (show (0:ℝ≥0∞) < 1/2 by norm_num))
    obtain ⟨n, hn⟩ := (h.and (eventually_ge_atTop 1)).exists
    apply absurd hn.1
    rw [not_lt, ← sourceAmp_prob_A_two]
    apply measure_mono_ae
    filter_upwards [sourceAmp_bracket n] with ω hω hA
    change ω 0 = 2 at hA; change 1 ≤ dist _ _
    have hn1 : (0:ℝ) < n := by exact_mod_cast hn.2
    rw [hω, hA, Real.sq_sqrt hn1.le, Real.dist_eq]
    have : (n:ℝ) * 2^2 / n = 4 := by field_simp; norm_num
    rw [this]; norm_num
  · intro hN
    have hu := tendsto_nhds_unique sourceAmp_tendsto_mixture.tendsto hN.tendsto
    have hm : sourceGaussianMixture = gaussianReal 0 1 := by
      have := congrArg Subtype.val hu
      simpa [Measure.map_id] using this
    have hc := congrArg (fun μ => charFun μ 1) hm
    simp only [sourceGaussianMixture_charFun, charFun_gaussianReal] at hc
    have hre := congrArg Complex.re hc
    simp only [Complex.smul_re, Complex.add_re, ← Complex.ofReal_neg, Complex.exp_ofReal_re,
      smul_eq_mul, Complex.exp_re] at hre
    norm_num at hre
    have h1 := Real.exp_lt_exp.mpr (show (-2:ℝ) < -(1/2) by norm_num)
    nlinarith [Real.exp_pos (-2), Real.exp_pos (-(1/2))]

end ProSto.Martingales
