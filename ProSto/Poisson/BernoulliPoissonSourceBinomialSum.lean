import Mathlib.Probability.Distributions.Binomial
import Mathlib.Probability.Independence.CharacteristicFunction

/-! The elementary binomial laws of the original iid Bernoulli sums,
used for each disjoint interval in `th:ber-poi`. -/
open MeasureTheory ProbabilityTheory Complex
open scoped ProbabilityTheory
set_option linter.style.haveILetI false
noncomputable section
namespace ProSto.Poisson

theorem sourceBinomial_charFun (n : ℕ) (p : unitInterval) (ξ : ℝ) :
    charFun (Bin(ℝ, n, p)) ξ =
      ((p : ℂ)*Complex.exp ((ξ : ℂ)*I)+(1-(p : ℂ)))^n := by
  rw [charFun_apply_real, integral_map_cast_binomial]
  rw [add_pow]
  rw [← Nat.range_succ_eq_Iic]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [Complex.real_smul, mul_pow]
  push_cast
  have he : Complex.exp ((ξ : ℂ)*(k : ℂ)*I) = (Complex.exp ((ξ : ℂ)*I))^k := by
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  rw [he]
  ring

theorem sourceBernoulli_charFun (p : unitInterval) (ξ : ℝ) :
    charFun (Ber((1 : ℝ), 0, p)) ξ = (p : ℂ)*Complex.exp ((ξ : ℂ)*I)+(1-(p : ℂ)) := by
  rw [charFun_apply_real, integral_bernoulliMeasure]
  simp [Complex.real_smul]

theorem sourceIidBernoulli_sum_hasLaw
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : I → Ω → ℕ)
    (hX : ∀ i, Measurable (X i)) (p : unitInterval)
    (hlaw : ∀ i, HasLaw (X i) (Ber(1, 0, p)) P) (hind : iIndepFun X P) :
    HasLaw (fun ω => ∑ i, X i ω) (Bin(Fintype.card I, p)) P := by
  have hreal (i : I) : Measurable (fun ω => (X i ω : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (hX i)
  have hmap (i : I) : P.map (fun ω => (X i ω : ℝ)) = Ber((1 : ℝ), 0, p) := by
    rw [show (fun ω => (X i ω : ℝ)) = (fun n : ℕ => (n : ℝ)) ∘ X i from rfl,
      ← Measure.map_map (μ := P) (g := fun n : ℕ => (n : ℝ)) (by fun_prop) (hX i),
      (hlaw i).map_eq, map_bernoulliMeasure]
    simp
  have hindR : iIndepFun (fun i ω => (X i ω : ℝ)) P :=
    hind.comp (fun _ n => (n : ℝ)) (fun _ => measurable_of_countable _)
  refine ⟨(by fun_prop), ?_⟩
  apply (MeasurableEmbedding.natCast (α := ℝ)).map_injective
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  change P.map (fun ω => ((∑ i, X i ω : ℕ) : ℝ)) = Bin(ℝ, Fintype.card I, p)
  have hsum : (fun ω => ((∑ i, X i ω : ℕ) : ℝ)) = fun ω => ∑ i, (X i ω : ℝ) := by
    funext ω
    simp
  rw [hsum]
  apply Measure.ext_of_charFun
  rw [hindR.charFun_map_fun_sum_eq_prod (fun i => (hreal i).aemeasurable)]
  funext ξ
  simp only [Finset.prod_apply, hmap, sourceBernoulli_charFun, sourceBinomial_charFun,
    Finset.prod_const, Finset.card_univ]

end ProSto.Poisson
