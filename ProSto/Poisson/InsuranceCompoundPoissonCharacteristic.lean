import Mathlib

/-! Derive the exact characteristic function of an actual Poisson-indexed
iid claim sum from count/claim-array independence. No random-sum law or
characteristic-function contract is assumed. -/
open MeasureTheory ProbabilityTheory Filter Complex
open scoped Topology BigOperators NNReal
noncomputable section
namespace ProSto.Poisson

def insuranceCompoundRandomSum (p : ℕ × (ℕ → ℝ)) : ℝ :=
  ∑ i ∈ Finset.range p.1, p.2 i

@[fun_prop] theorem insuranceCompoundRandomSum_measurable : Measurable insuranceCompoundRandomSum := by
  apply measurable_from_prod_countable_right
  intro n
  exact Finset.measurable_sum (Finset.range n) (fun i _ => measurable_pi_apply i)

theorem insuranceCompound_exp_integrable
    {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsFiniteMeasure μ]
    (f : A → ℝ) (hf : Measurable f) (ξ : ℝ) :
    Integrable (fun a => Complex.exp ((f a : ℂ) * ξ * I)) μ := by
  apply (integrable_const (1 : ℝ)).mono' (by fun_prop)
  filter_upwards with a
  simp [Complex.norm_exp]

theorem insuranceCompoundPoisson_charFun
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → ℕ) (hN : Measurable N) (r : ℝ≥0) (hNlaw : HasLaw N (poissonMeasure r) P)
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hiX : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hNX : IndepFun N (fun ω i => X i ω) P) (ξ : ℝ) :
    charFun (P.map (fun ω => ∑ i ∈ Finset.range (N ω), X i ω)) ξ =
      Complex.exp ((r : ℂ) * (charFun (P.map (X 0)) ξ - 1)) := by
  let A : Ω → (ℕ → ℝ) := fun ω i => X i ω
  have hA : Measurable A := measurable_pi_iff.mpr hX
  let H : ℕ × (ℕ → ℝ) → ℂ := fun p =>
    Complex.exp ((insuranceCompoundRandomSum p : ℂ) * ξ * I)
  have hH : Measurable H := by dsimp [H]; fun_prop (disch := exact insuranceCompoundRandomSum_measurable)
  have hjoint : P.map (fun ω => (N ω,A ω)) = (P.map N).prod (P.map A) :=
    hNX.map_prod_eq_prod_map_map hN.aemeasurable hA.aemeasurable
  have hfixed (n : ℕ) : (∫ ω, Complex.exp (((∑ i ∈ Finset.range n, X i ω) : ℝ) * ξ * I) ∂P) =
      charFun (P.map (X 0)) ξ ^ n := by
    have hs := congrFun ((hiX.restrict (Finset.range n)).charFun_map_fun_finsetSum_eq_prod
      (fun i _ => (hX i).aemeasurable)) ξ
    have hm : Measurable (fun ω => ∑ i ∈ Finset.range n, X i ω) :=
      Finset.measurable_sum _ (fun i _ => hX i)
    rw [charFun_apply, integral_map hm.aemeasurable (by fun_prop)] at hs
    simp only [Real.inner_apply, ofReal_mul] at hs
    rw [hs]
    simp only [Finset.prod_apply]
    have heq : ∀ i, charFun (P.map (X i)) ξ = charFun (P.map (X 0)) ξ :=
      fun i => congrArg (fun μ => charFun μ ξ) (hident i).map_eq
    simp [heq]
  have hfirst : charFun (P.map (fun ω => ∑ i ∈ Finset.range (N ω), X i ω)) ξ =
      ∫ p, H p ∂(P.map (fun ω => (N ω,A ω))) := by
    have hsum : Measurable (fun ω => ∑ i ∈ Finset.range (N ω), X i ω) :=
      insuranceCompoundRandomSum_measurable.comp (hN.prodMk hA)
    rw [charFun_apply,
      integral_map hsum.aemeasurable
        (by fun_prop), integral_map (hN.prodMk hA).aemeasurable hH.aestronglyMeasurable]
    simp only [Real.inner_apply, ofReal_mul, H, insuranceCompoundRandomSum, A]
  rw [hfirst, hjoint, hNlaw.map_eq,
    integral_prod H (insuranceCompound_exp_integrable _ insuranceCompoundRandomSum
      insuranceCompoundRandomSum_measurable ξ)]
  have hinner (n : ℕ) : (∫ a, H (n,a) ∂P.map A) = charFun (P.map (X 0)) ξ ^ n := by
    rw [integral_map hA.aemeasurable (show AEStronglyMeasurable (fun a => H (n,a))
      (P.map A) from (hH.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)]
    exact hfixed n
  simp_rw [hinner]
  rw [integral_poissonMeasure]
  let c : ℂ := charFun (P.map (X 0)) ξ
  calc
    _ = (Real.exp (-(r : ℝ)) : ℂ) * ∑' n : ℕ, ((r : ℂ) * c)^n / (n.factorial : ℂ) := by
      rw [← tsum_mul_left]
      congr 1
      funext n
      simp only [RCLike.real_smul_eq_coe_mul, ofReal_div, ofReal_mul, ofReal_pow, ofReal_natCast, mul_pow]
      dsimp [c]
      push_cast
      ring
    _ = _ := by
      rw [(NormedSpace.expSeries_div_hasSum_exp ((r : ℂ)*c)).tsum_eq, ← exp_eq_exp_ℂ,
        ofReal_exp, ← Complex.exp_add]
      congr 1
      push_cast
      ring

end ProSto.Poisson
