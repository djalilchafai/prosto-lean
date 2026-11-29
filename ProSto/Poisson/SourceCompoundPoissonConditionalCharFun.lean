import ProSto.Poisson.SourceCompoundPoissonWald
import ProSto.Poisson.SourceNegativeBinomialGammaMixture

/-! Repair for `ch-poisson.tex` lines 1255–1256 («La même méthode permet
d'exprimer la fonction caractéristique de `Z_{N_t}` en fonction de celle de
`η`»), under the hypotheses of example `ppc` with `E = ℝ`: `(Z_n)` a real random
walk whose increments `ε_{n+1} = Z_{n+1} - Z_n` are i.i.d. of law `η` and
independent of `Z_0`, and `N` a `PPS(0,λ)` independent of `Z`.

* conditional form: for `B = {Z_{N_0} = x}` with `P(B) ≠ 0`,
  `P(B)^{-1} ∫_B e^{iξ Z_{N_t}} dP = e^{iξx} exp(λt(φ_η(ξ) - 1))`;
* unconditional form: `φ_{Z_{N_t}}(ξ) = φ_{Z_0}(ξ) exp(λt(φ_η(ξ) - 1))`. -/
open MeasureTheory ProbabilityTheory Complex
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace ProSto.Poisson

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Core factorization: for `g` bounded by `1`,
`E[g(Z_0) e^{iξ(ε_1+⋯+ε_M)}] = E[g(Z_0)] · E[e^{iξ(ε_1+⋯+ε_M)}]`, where `M` is an
integer variable independent of the whole walk and `Z_0` is independent of the
increments. -/
theorem compound_walk_factorization (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → ℝ) (hZ : ∀ n, Measurable (Z n))
    (hZ0 : IndepFun (Z 0) (fun ω k => Z (k + 1) ω - Z k ω) P)
    (M : Ω → ℕ) (hMm : Measurable M) (hMind : IndepFun (fun ω n => Z n ω) M P)
    (g : ℝ → ℂ) (hg : Measurable g) (hgb : ∀ y, ‖g y‖ ≤ 1) (ξ : ℝ) :
    (∫ ω, g (Z 0 ω) * cexp (ξ * (∑ k ∈ Finset.range (M ω), (Z (k + 1) ω - Z k ω) : ℝ) * I) ∂P) =
      (∫ ω, g (Z 0 ω) ∂P) *
        ∫ ω, cexp (ξ * (∑ k ∈ Finset.range (M ω), (Z (k + 1) ω - Z k ω) : ℝ) * I) ∂P := by
  have hS : ∀ n, Measurable (fun z : ℕ → ℝ => ∑ k ∈ Finset.range n, (z (k + 1) - z k)) :=
    fun n => Finset.measurable_sum _ (fun k _ =>
      (measurable_pi_apply (k + 1)).sub (measurable_pi_apply k))
  have hE : ∀ n, Measurable (fun z : ℕ → ℝ =>
      cexp (ξ * (∑ k ∈ Finset.range n, (z (k + 1) - z k) : ℝ) * I)) := fun n => by
    have := hS n; fun_prop
  have hnormE : ∀ (n : ℕ) (z : ℕ → ℝ),
      ‖cexp (ξ * (∑ k ∈ Finset.range n, (z (k + 1) - z k) : ℝ) * I)‖ ≤ 1 := by
    intro n z; rw [Complex.norm_exp]; simp
  -- mixing over M for both integrals
  have h1 := integral_indep_count_mixture_complex P Z hZ M hMm hMind.symm
    (fun n z => g (z 0) * cexp (ξ * (∑ k ∈ Finset.range n, (z (k + 1) - z k) : ℝ) * I))
    (fun n => (hg.comp (measurable_pi_apply 0)).mul (hE n)) 1
    (fun n z => by
      rw [norm_mul]
      calc ‖g (z 0)‖ * _ ≤ 1 * 1 := mul_le_mul (hgb _) (hnormE n z) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1)
  have h2 := integral_indep_count_mixture_complex P Z hZ M hMm hMind.symm
    (fun n z => cexp (ξ * (∑ k ∈ Finset.range n, (z (k + 1) - z k) : ℝ) * I)) hE 1 hnormE
  simp only at h1 h2
  rw [h1, h2, ← tsum_mul_left]
  apply tsum_congr
  intro n
  have hi : IndepFun (fun ω => g (Z 0 ω))
      (fun ω => cexp (ξ * (∑ k ∈ Finset.range n, (Z (k + 1) ω - Z k ω) : ℝ) * I)) P :=
    hZ0.comp (φ := g)
      (ψ := fun e : ℕ → ℝ => cexp (ξ * (∑ k ∈ Finset.range n, e k : ℝ) * I)) hg
      (by
        have : Measurable (fun e : ℕ → ℝ => ∑ k ∈ Finset.range n, e k) :=
          Finset.measurable_sum _ (fun k _ => measurable_pi_apply k)
        fun_prop)
  rw [hi.integral_fun_mul_eq_mul_integral (hg.comp (hZ 0)).aestronglyMeasurable
    ((hE n).comp (measurable_pi_iff.mpr hZ)).aestronglyMeasurable]
  ring

/-- Lines 1255–1256 (repaired): conditional and unconditional characteristic
function of `Z_{N_t}` in terms of `φ_η`. -/
theorem source_compound_poisson_charFun_of_position (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → ℝ) (hZ : ∀ n, Measurable (Z n))
    (hiε : iIndepFun (fun k ω => Z (k + 1) ω - Z k ω) P)
    (hid : ∀ k, IdentDistrib (fun ω => Z (k + 1) ω - Z k ω) (fun ω => Z 1 ω - Z 0 ω) P P)
    (hZ0 : IndepFun (Z 0) (fun ω k => Z (k + 1) ω - Z k ω) P)
    (N : Ω → ℝ → ℕ) (rate : ℝ) (hr : 0 < rate) (hN : PpsSourceCounting P N rate)
    (hind : IndepFun (fun ω n => Z n ω) N P) (t : ℝ) (ht : 0 ≤ t) (ξ x : ℝ)
    (hx : P {ω | Z (N ω 0) ω = x} ≠ 0) :
    ((P.real {ω | Z (N ω 0) ω = x})⁻¹ : ℂ) *
        (∫ ω in {ω | Z (N ω 0) ω = x}, cexp (ξ * Z (N ω t) ω * I) ∂P) =
      cexp (ξ * x * I) *
        cexp (((rate * t : ℝ) : ℂ) * (charFun (P.map (fun ω => Z 1 ω - Z 0 ω)) ξ - 1)) ∧
    charFun (P.map (fun ω => Z (N ω t) ω)) ξ =
      charFun (P.map (Z 0)) ξ *
        cexp (((rate * t : ℝ) : ℂ) * (charFun (P.map (fun ω => Z 1 ω - Z 0 ω)) ξ - 1)) := by
  set ε : ℕ → Ω → ℝ := fun k ω => Z (k + 1) ω - Z k ω with hεdef
  have hε : ∀ k, Measurable (ε k) := fun k => (hZ (k + 1)).sub (hZ k)
  have hεfun : Measurable (fun (z : ℕ → ℝ) (k : ℕ) => z (k + 1) - z k) :=
    measurable_pi_iff.mpr (fun k => (measurable_pi_apply (k + 1)).sub (measurable_pi_apply k))
  obtain ⟨-, hN0⟩ := source_pps_count_poisson_law P N rate hr hN t ht
  obtain ⟨M, hMm, hNM, hMlaw, hMind⟩ :=
    sourcePps_measurable_version P (fun ω n => Z n ω) N rate hr hN hind t ht
  have hMε : IndepFun M (fun ω k => ε k ω) P :=
    (hMind.comp (φ := fun z : ℕ → ℝ => fun k => z (k + 1) - z k) (ψ := id) hεfun measurable_id).symm
  set S : Ω → ℝ := fun ω => ∑ k ∈ Finset.range (M ω), ε k ω with hSdef
  have hSm : Measurable S := by
    have hF : Measurable (fun q : ℕ × Ω => ∑ k ∈ Finset.range q.1, ε k q.2) :=
      measurable_from_prod_countable_right
        (f := fun q : ℕ × Ω => ∑ k ∈ Finset.range q.1, ε k q.2)
        (fun n => by dsimp only; exact Finset.measurable_sum _ (fun k _ => hε k))
    exact hF.comp (hMm.prodMk measurable_id)
  -- E e^{iξ S} = exp(λt(φ_η - 1))
  have hES : (∫ ω, cexp (ξ * S ω * I) ∂P) =
      cexp (((rate * t : ℝ) : ℂ) * (charFun (P.map (fun ω => Z 1 ω - Z 0 ω)) ξ - 1)) := by
    have h := insuranceCompoundPoisson_charFun P M hMm ⟨rate * t, mul_nonneg hr.le ht⟩ hMlaw
      ε hε hiε hid hMε ξ
    rw [charFun_apply_real, integral_map hSm.aemeasurable
      (by fun_prop : Continuous (fun y : ℝ => cexp (ξ * y * I))).aestronglyMeasurable] at h
    exact h
  have htel : ∀ ω n, Z n ω = Z 0 ω + ∑ k ∈ Finset.range n, ε k ω := by
    intro ω n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ← add_assoc, ← ih]; simp [hεdef]
  have hpath : (fun ω => Z (N ω t) ω) =ᵐ[P] fun ω => Z 0 ω + S ω := by
    filter_upwards [hNM] with ω hM
    rw [hM, htel]
  have hfac := compound_walk_factorization P Z hZ hZ0 M hMm hMind
  refine ⟨?_, ?_⟩
  · set B : Set Ω := {ω | Z (N ω 0) ω = x}
    set B' : Set Ω := Z 0 ⁻¹' {x}
    have hB'm : MeasurableSet B' := hZ 0 (measurableSet_singleton x)
    have hBB' : B =ᵐ[P] B' := by
      filter_upwards [hN0] with ω hω
      simp [B, B', hω]
    have hPB : P.real B = P.real B' := by
      simp only [measureReal_def]; rw [measure_congr hBB']
    have hB'ne : P.real B' ≠ 0 := by
      rw [← hPB, measureReal_def]
      exact ENNReal.toReal_ne_zero.mpr ⟨hx, measure_ne_top _ _⟩
    rw [Measure.restrict_congr_set hBB', hPB]
    have hon : (fun ω => cexp (ξ * Z (N ω t) ω * I)) =ᵐ[P.restrict B']
        fun ω => cexp (ξ * x * I) * cexp (ξ * S ω * I) := by
      refine (ae_restrict_iff' hB'm).mpr ?_
      filter_upwards [hpath] with ω hω hB
      simp only [B', Set.mem_preimage, Set.mem_singleton_iff] at hB
      rw [hω, hB, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [integral_congr_ae hon, integral_const_mul, ← integral_indicator hB'm]
    have hind_eq : B'.indicator (fun ω => cexp (ξ * S ω * I)) =
        fun ω => ({x} : Set ℝ).indicator (fun _ => (1 : ℂ)) (Z 0 ω) *
          cexp (ξ * (∑ k ∈ Finset.range (M ω), (Z (k + 1) ω - Z k ω) : ℝ) * I) := by
      funext ω; by_cases h : Z 0 ω = x <;> simp [B', Set.indicator, h, hSdef, hεdef]
    have hfx := hfac (fun y => ({x} : Set ℝ).indicator (fun _ => (1 : ℂ)) y)
      (measurable_const.indicator (measurableSet_singleton x))
      (fun y => by by_cases h : y = x <;> simp [Set.indicator, h]) ξ
    have hPint : (∫ ω, ({x} : Set ℝ).indicator (fun _ => (1 : ℂ)) (Z 0 ω) ∂P) = (P.real B' : ℂ) := by
      rw [show (fun ω => ({x} : Set ℝ).indicator (fun _ => (1 : ℂ)) (Z 0 ω)) =
        B'.indicator (fun _ => (1 : ℂ)) from by
          funext ω; by_cases h : Z 0 ω = x <;> simp [B', Set.indicator, h]]
      rw [integral_indicator hB'm]; simp
    rw [hind_eq, hfx, hPint]
    change _ * (_ * (_ * ∫ ω, cexp (ξ * S ω * I) ∂P)) = _
    rw [hES]
    have hc : (P.real B' : ℂ) ≠ 0 := by exact_mod_cast hB'ne
    field_simp
  · rw [Measure.map_congr hpath, charFun_apply_real, charFun_apply_real,
      integral_map (φ := fun ω => Z 0 ω + S ω) ((hZ 0).add hSm).aemeasurable
        (by fun_prop : Continuous (fun y : ℝ => cexp (ξ * y * I))).aestronglyMeasurable,
      integral_map (hZ 0).aemeasurable
        (by fun_prop : Continuous (fun y : ℝ => cexp (ξ * y * I))).aestronglyMeasurable]
    have hfx := hfac (fun y => cexp (ξ * y * I)) (by fun_prop)
      (fun y => by rw [Complex.norm_exp]; simp) ξ
    have heq : (fun ω => cexp (ξ * ((Z 0 ω + S ω : ℝ) : ℂ) * I)) =
        fun ω => cexp (ξ * Z 0 ω * I) *
          cexp (ξ * (∑ k ∈ Finset.range (M ω), (Z (k + 1) ω - Z k ω) : ℝ) * I) := by
      funext ω; rw [← Complex.exp_add]; congr 1; simp only [hSdef, hεdef]; push_cast; ring
    rw [heq, hfx]
    change _ * ∫ ω, cexp (ξ * S ω * I) ∂P = _
    rw [hES]

end ProSto.Poisson
end
