import ProSto.Markov.SourceIntegerWalkReturnFormula
import ProSto.Markov.SourceKernelAndChainClassification
import ProSto.Markov.IntegerNearestNeighborIrreducibility
import ProSto.Markov.PositiveEdgeEmpiricalFrequencies
import ProSto.Poisson.BernoulliPoissonSourceBinomialSum
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.PSeries

/-! The binomial law and recurrence of the symmetric integer walk,
`ch-markov.tex` lines 981–985. -/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal ProbabilityTheory Topology
namespace ProSto.Markov

theorem symmetric_integer_walk_row_sum (x : ℤ) : ∑' y, symmetricIntegerWalkKernel x y = 1 :=
  probabilityMeasure_atom_sum _ ((integerWalkStepKernel_isMarkov _ (by norm_num)).isProbabilityMeasure x)

/-- The one-dimensional walk has a single communication class, with
positive-length paths also when the endpoints coincide. -/
theorem symmetric_integer_walk_irreducible : SourceCycleIrreducible symmetricIntegerWalkKernel := by
  refine ⟨inferInstance, integerNearestNeighbor_irreducible _ (fun x => ?_) (fun x => ?_)⟩ <;>
    simp [symmetricIntegerWalkKernel, integerWalkStepKernel_diagonals, ENNReal.one_sub_inv_two]

/-- Every state has the same recurrence/transience classification. -/
theorem symmetric_integer_walk_common_classification :
    (CanonicalKernelRecurrent symmetricIntegerWalkKernel symmetric_integer_walk_row_sum ∨
      CanonicalKernelTransient symmetricIntegerWalkKernel symmetric_integer_walk_row_sum) ∧
    ¬ (CanonicalKernelRecurrent symmetricIntegerWalkKernel symmetric_integer_walk_row_sum ∧
      CanonicalKernelTransient symmetricIntegerWalkKernel symmetric_integer_walk_row_sum) :=
  irreducible_recurrent_or_transient _ _ symmetric_integer_walk_irreducible.2 0

/-- Every positive right step contributes one to the transformed integer sum,
while every negative left step contributes zero. -/
theorem signed_walk_binomial_law {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : ℕ → Ω → ℤ) (hm : ∀ i, Measurable (Z i))
    (hi : iIndepFun Z P) (p : unitInterval) (hl : ∀ i, HasLaw (Z i) (Ber((1:ℤ), -1, p)) P)
    (n : ℕ) : HasLaw (fun ω => ((∑ i : Fin n, Z i.val ω) + (n : ℤ)) / 2) (Bin(ℤ, n, p)) P := by
  let bit (z : ℤ) : ℕ := if z = 1 then 1 else 0
  have mb : Measurable bit := measurable_of_countable _
  have hb : HasLaw bit (Ber((1:ℕ), 0, p)) (Ber((1:ℤ), -1, p)) :=
    ⟨mb.aemeasurable, by simp [bit]⟩
  have bits := ProSto.Poisson.sourceIidBernoulli_sum_hasLaw P
    (fun i : Fin n => bit ∘ Z i.val) (fun i => mb.comp (hm _)) p
    (fun i => hb.comp (hl i.val)) ((hi.precomp Fin.val_injective).comp (fun _ => bit) (fun _ => mb))
  rw [Fintype.card_fin] at bits
  have castLaw : HasLaw (Nat.cast : ℕ → ℤ) (Bin(ℤ, n, p)) (Bin(n, p)) :=
    ⟨(measurable_of_countable _).aemeasurable, rfl⟩
  apply (castLaw.fun_comp bits).congr
  have support (i : Fin n) : ∀ᵐ ω ∂P, Z i.val ω = 1 ∨ Z i.val ω = -1 := by
    apply ((hl i.val).ae_iff (p := fun z => z = 1 ∨ z = -1) (measurable_of_countable _)).mpr
    simp only [bernoulliMeasure_def, ae_add_measure_iff]
    exact ⟨Measure.ae_smul_measure (by simp) _, Measure.ae_smul_measure (by simp) _⟩
  filter_upwards [ae_all_iff.mpr support] with ω hω
  have step (i : Fin n) : Z i.val ω + 1 = 2 * (bit (Z i.val ω) : ℤ) := by
    rcases hω i with he | he <;> norm_num [he, bit]
  have sum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => step i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum] at sum
  change ((∑ i : Fin n, Z i.val ω) + (n : ℤ)) / 2 = ((∑ i : Fin n, bit (Z i.val ω) : ℕ) : ℤ)
  push_cast
  omega

/-- Stirling's limit and the factorial identity for the Wallis product
give a divergent lower bound on the even return subseries. -/
theorem symmetric_integer_walk_green_infinite : kernelGreenPotential symmetricIntegerWalkKernel 0 0 = ⊤ := by
  let r (k : ℕ) := (countableKernelPower symmetricIntegerWalkKernel (2*k) 0 0).toReal
  have wallis (k : ℕ) : Real.Wallis.W k * (r k ^ 2 * (2*k+1)) = 1 := by
    simp only [r, (symmetric_integer_walk_return_formula k).2, ENNReal.toReal_mul,
      ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_ofNat, Real.Wallis.W_eq_factorial_ratio]
    rw [show 4*k = (2*k)*2 by omega, pow_mul]
    simp only [inv_pow]
    field_simp
  have Wbound : ∀ᶠ k : ℕ in atTop, Real.Wallis.W k ≤ 2 := by
    have lim := Stirling.second_wallis_limit (Real.sqrt Real.pi) (by positivity)
      Stirling.tendsto_stirlingSeq_sqrt_pi
    apply (lim.eventually_lt_const ?_).mono (fun _ hk => hk.le)
    rw [Real.sq_sqrt Real.pi_pos.le]
    linarith [Real.pi_lt_four]
  by_contra finite
  have sums := ENNReal.summable_toReal (f := fun n => countableKernelPower symmetricIntegerWalkKernel n 0 0) finite
  have even : Summable r := sums.comp_injective (i := fun k : ℕ => 2*k) (fun a b h => by dsimp at h; omega)
  apply Real.not_summable_one_div_natCast
  apply (even.mul_left 6).of_norm_bounded_eventually_nat
  filter_upwards [Wbound, eventually_ge_atTop 1] with k hw hk
  have kr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have rp : 0 ≤ r k := ENNReal.toReal_nonneg
  have ru : r k ≤ 1 := by
    have h : (canonicalSourceLawFrom symmetricIntegerWalkKernel symmetric_integer_walk_row_sum 0).measure
        {ω | ω (2*k) = 0} ≤ 1 :=
      (measure_mono (Set.subset_univ _)).trans
        (canonicalSourceLawFrom symmetricIntegerWalkKernel symmetric_integer_walk_row_sum 0).probability.measure_univ.le
    rw [canonicalSourceLawFrom_marginal] at h
    exact (ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using h))
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity : (0 : ℝ) < k)]
  calc
    1 = Real.Wallis.W k * (r k ^ 2 * (2*k+1)) := (wallis k).symm
    _ ≤ 2 * (r k * (3*k)) := by
      gcongr
      · nlinarith [mul_nonneg rp (sub_nonneg.mpr ru)]
      · linarith
    _ = 6 * r k * k := by ring

/-- Apply the Green criterion at zero and transfer recurrence through the
irreducible communication relation. -/
theorem symmetric_integer_walk_all_recurrent (x : ℤ) :
    sourceStateRecurrent symmetricIntegerWalkKernel symmetric_integer_walk_row_sum x := by
  have h0 := (sourceStateRecurrent_iff_green _ symmetric_integer_walk_row_sum 0).mpr
    symmetric_integer_walk_green_infinite
  exact sourceStateRecurrent_of_leads _ _ h0 (symmetric_integer_walk_irreducible.2 0 x)

/-- The fair-sign increment law is the step law at zero of the same
transition kernel used for the powers and Green function. -/
theorem symmetric_integer_walk_increment_law :
    let p : unitInterval := ⟨1/2, by constructor <;> norm_num⟩
    integerWalkStepKernel (2 : ℝ≥0∞)⁻¹ 0 = Ber((1:ℤ), -1, p) := by
  intro p
  have right : unitInterval.toNNReal p = (2 : NNReal)⁻¹ := by
    apply NNReal.eq
    norm_num [p]
  have left : unitInterval.toNNReal (unitInterval.symm p) = (2 : NNReal)⁻¹ := by
    apply NNReal.eq
    norm_num [p]
  rw [bernoulliMeasure_def, right, left]
  change (2 : ℝ≥0∞)⁻¹ • Measure.dirac (0+1 : ℤ) + (1-2⁻¹ : ℝ≥0∞) • Measure.dirac (0-1 : ℤ) =
    (((2 : NNReal)⁻¹ : NNReal) : ℝ≥0∞) • Measure.dirac 1 + (((2 : NNReal)⁻¹ : NNReal) : ℝ≥0∞) • Measure.dirac (-1)
  simp [ENNReal.one_sub_inv_two, ENNReal.coe_inv]

/-- The complete one-dimensional sentence, with the standard fair-sign increment
law on the given probability space. -/
theorem symmetric_integer_walk_binomial_returns_recurrence {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℕ → Ω → ℤ) (hm : ∀ i, Measurable (Z i))
    (hi : iIndepFun Z P) :
    let p : unitInterval := ⟨1/2, by constructor <;> norm_num⟩
    (∀ i, HasLaw (Z i) (integerWalkStepKernel (2 : ℝ≥0∞)⁻¹ 0) P) →
    (∀ n : ℕ, HasLaw (fun ω => ((∑ i : Fin n, Z i.val ω) + (n : ℤ)) / 2) (Bin(ℤ, n, p)) P) ∧
    (∀ k, countableKernelPower symmetricIntegerWalkKernel (2*k+1) 0 0 = 0 ∧
      countableKernelPower symmetricIntegerWalkKernel (2*k) 0 0 =
      (2 : ℝ≥0∞)⁻¹ ^ (2*k) * (((2*k).factorial : ℝ≥0∞) / (k.factorial : ℝ≥0∞)^2)) ∧
    kernelGreenPotential symmetricIntegerWalkKernel 0 0 = ⊤ ∧
    ∀ x, sourceStateRecurrent symmetricIntegerWalkKernel symmetric_integer_walk_row_sum x := by
  intro p hl
  have fair (i : ℕ) : HasLaw (Z i) (Ber((1:ℤ), -1, p)) P :=
    symmetric_integer_walk_increment_law ▸ hl i
  exact ⟨signed_walk_binomial_law P Z hm hi p fair, symmetric_integer_walk_return_formula,
    symmetric_integer_walk_green_infinite, symmetric_integer_walk_all_recurrent⟩

end ProSto.Markov
