import ProSto.Markov.SourceLatticeWalkMarkovChain
import ProSto.Markov.CanonicalInitialRestrictionAndPowers
import ProSto.Markov.SourceLatticeWalkDimensionClasses
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Simple random walk on `ℤ^d`, `ch-markov.tex` lines 3998–4010 and 4036–4040: the law
`Loi(Xₙ-X₀) = Loi(Xₙ | X₀=0) = Pⁿ(0,·)` is the image of the symmetric multinomial law on
`ℕ^{2d}` (face counts of `n` fair `2d`-faced dice, i.e. `((δ_{e₁}+⋯+δ_{e_{2d}})/(2d))^{*n}`)
by `(k₁,…,k_{2d}) ↦ (k₁-k₂,…,k_{2d-1}-k_{2d})`, hence the return formula
`Pⁿ(0,0) = (2d)^{-n} ∑_{2r₁+⋯+2r_d=n} n!/(r₁!²⋯r_d!²)`.  Convolution of finitely
supported measures is computed in the monoid algebra `ℝ≥0∞[G]` (multinomial theorem) and
transported to Mathlib's measure convolution. -/

open MeasureTheory ProbabilityTheory Finset AddMonoidAlgebra
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

/-- Multinomial theorem in a monoid algebra: the `n`-th convolution power of the uniform
combination of the images of the basis vectors. -/
theorem addMonoidAlgebra_basis_sum_pow {R G ι : Type*} [CommSemiring R] [AddCommMonoid G]
    [Fintype ι] [DecidableEq ι] (φ : (ι → ℕ) →+ G) (c : R) (n : ℕ) :
    (∑ i, single (φ (Pi.single i 1)) c : R[G]) ^ n =
      ∑ k ∈ univ.piAntidiag n, single (φ k) ((Nat.multinomial univ k : R) * c ^ n) := by
  rw [Finset.sum_pow_eq_sum_piAntidiag]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_piAntidiag] at hk
  simp only [single_pow, prod_single, natCast_def, single_mul_single, zero_add]
  congr 1
  · conv_rhs => rw [show k = ∑ i, k i • (Pi.single i 1 : ι → ℕ) by
      ext j; simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum]; simp only [map_nsmul]
  · rw [Finset.prod_pow_eq_pow_sum, hk.1]

/-- The source map `(k₁,…,k_{2d}) ↦ (k₁-k₂,…,k_{2d-1}-k_{2d})` from `ℕ^{2d}` to `ℤ^d`;
coordinate `j = 2i + b` of `Fin (d*2)` (`b ∈ {0,1}`) is `k_{2i+1+b}` in the source's
1-based numbering. -/
def sourcePairDifference (d : ℕ) : (Fin (d*2) → ℕ) →+ (Fin d → ℤ) where
  toFun k i := (k (finProdFinEquiv (i, 0)) : ℤ) - k (finProdFinEquiv (i, 1))
  map_zero' := by ext; simp
  map_add' k l := by ext i; simp; ring

theorem finProdFinEquiv_val (d : ℕ) (i : Fin d) (b : Fin 2) :
    (finProdFinEquiv (i, b) : ℕ) = 2 * i + b := by
  simp [finProdFinEquiv]; ring

private theorem signedCoordinateStep_inj (d : ℕ) :
    Function.Injective (@signedCoordinateStep d) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  have hi := congrFun h i
  by_cases he : i = j
  · subst j
    cases a <;> cases b <;> simp_all [signedCoordinateStep]
  · cases a <;> simp [signedCoordinateStep, he] at hi

theorem sourcePairDifference_basis (d : ℕ) (i : Fin d) (b : Fin 2) :
    sourcePairDifference d (Pi.single (finProdFinEquiv (i, b)) 1) =
      signedCoordinateStep (i, decide (b = 0)) := by
  ext i'
  simp only [sourcePairDifference, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.single_apply,
    finProdFinEquiv.injective.eq_iff, Prod.mk.injEq, signedCoordinateStep]
  fin_cases b <;> by_cases h : i' = i <;> simp [h]

theorem sum_sourcePairDifference_basis {M : Type*} [AddCommMonoid M] (d : ℕ)
    (f : (Fin d → ℤ) → M) :
    ∑ j : Fin (d*2), f (sourcePairDifference d (Pi.single j 1)) =
      ∑ v ∈ latticeStepDirections d, f v := by
  rw [← finProdFinEquiv.sum_comp, latticeStepDirections,
    Finset.sum_image fun a _ b _ h => signedCoordinateStep_inj d h,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_two, Fintype.sum_bool, sourcePairDifference_basis, sourcePairDifference_basis]
  simp [add_comm]


section ToMeasure
set_option linter.unusedSectionVars false
variable {G : Type*} [AddCommMonoid G] [MeasurableSpace G] [MeasurableAdd₂ G] [Countable G]
  [MeasurableSingletonClass G]

noncomputable def algToMeasure (A : ℝ≥0∞[G]) : Measure G := A.coeff.sum fun g r => r • Measure.dirac g

theorem algToMeasure_add (A B : ℝ≥0∞[G]) : algToMeasure (A + B) = algToMeasure A + algToMeasure B := by
  unfold algToMeasure
  rw [coeff_add, Finsupp.sum_add_index' (by simp) (fun _ _ _ => add_smul _ _ _)]

theorem algToMeasure_smul (r : ℝ≥0∞) (A : ℝ≥0∞[G]) : algToMeasure (r • A) = r • algToMeasure A := by
  unfold algToMeasure
  rw [coeff_smul, Finsupp.sum_smul_index' (by simp), Finsupp.smul_sum]
  simp [smul_smul]

theorem algToMeasure_single (g : G) (r : ℝ≥0∞) : algToMeasure (single g r) = r • Measure.dirac g := by
  unfold algToMeasure
  rw [coeff_single, Finsupp.sum_single_index (by simp)]

theorem algToMeasure_mul (A B : ℝ≥0∞[G]) :
    algToMeasure (A * B) = algToMeasure A ∗ algToMeasure B := by
  induction A using AddMonoidAlgebra.induction_on with
  | of m =>
    induction B using AddMonoidAlgebra.induction_on with
    | of m' =>
      simp only [of_apply, single_mul_single, algToMeasure_single, one_mul, one_smul,
        Measure.dirac_conv_dirac]
    | add x y hx hy => rw [mul_add, algToMeasure_add, algToMeasure_add, hx, hy, Measure.conv_add]
    | smul r x hx => rw [mul_smul_comm, algToMeasure_smul, algToMeasure_smul, hx, Measure.conv_smul_right]
  | add x y hx hy => rw [add_mul, algToMeasure_add, algToMeasure_add, hx, hy, Measure.add_conv]
  | smul r x hx => rw [smul_mul_assoc, algToMeasure_smul, algToMeasure_smul, hx, Measure.conv_smul_left]

noncomputable def algToMeasureHom : ℝ≥0∞[G] →+ Measure G where
  toFun := algToMeasure
  map_zero' := by simp [algToMeasure]
  map_add' := algToMeasure_add

/-- `n`-fold convolution power `μ^{*n}` of a measure (with `μ^{*0} = δ₀`). -/
noncomputable def measureConvPow (μ : Measure G) : ℕ → Measure G
  | 0 => Measure.dirac 0
  | n + 1 => measureConvPow μ n ∗ μ

theorem measureConvPow_algToMeasure (A : ℝ≥0∞[G]) (n : ℕ) :
    measureConvPow (algToMeasure A) n = algToMeasure (A ^ n) := by
  induction n with
  | zero => simp [measureConvPow, one_def, algToMeasure_single]
  | succ n ih => rw [measureConvPow, ih, pow_succ, algToMeasure_mul]

end ToMeasure

/-- The one-step law of the walk as a finitely supported weight in the monoid algebra. -/
def latticeStepAlg (R : Type*) [Semiring R] (d : ℕ) (c : R) : R[Fin d → ℤ] :=
  ∑ v ∈ latticeStepDirections d, single v c

theorem coeff_mul_latticeStepAlg {R : Type*} [Semiring R] (d : ℕ) (c : R)
    (A : R[Fin d → ℤ]) (y : Fin d → ℤ) :
    (A * latticeStepAlg R d c).coeff y = ∑ v ∈ latticeStepDirections d, A.coeff (y - v) * c := by
  simp only [latticeStepAlg, Finset.mul_sum, coeff_sum, Finset.sum_apply']
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [coeff_mul_single_apply, sub_eq_add_neg]

theorem latticeStepAlg_eq_map (R : Type*) [CommSemiring R] (d : ℕ) (c : R) :
    latticeStepAlg R d c =
      mapDomainRingHom R (sourcePairDifference d) (∑ j : Fin (d*2), single (Pi.single j 1) c) := by
  rw [map_sum]
  simp only [mapDomainRingHom_apply, mapDomain_single]
  rw [sum_sourcePairDifference_basis d (fun v => single v c)]
  rfl

theorem latticeWalk_power_recursion (d : ℕ) (hd : 0 < d) (n : ℕ) (x y : Fin d → ℤ) :
    countableKernelPower (fun a b : Fin d → ℤ => latticeWalkStepKernel d hd a {b}) (n+1) x y =
      ∑ v ∈ latticeStepDirections d,
        countableKernelPower (fun a b : Fin d → ℤ => latticeWalkStepKernel d hd a {b}) n x (y - v) *
          (2 * (d : ℝ≥0∞))⁻¹ := by
  change ∑' w, _ * _ = _
  have hK (w : Fin d → ℤ) : latticeWalkStepKernel d hd w {y} =
      ∑ v ∈ latticeStepDirections d, if w = y - v then (2 * (d : ℝ≥0∞))⁻¹ else 0 := by
    rw [latticeWalkStepKernel_displacement, latticeStepUniformLaw_atom]
    have : ∀ v, (w = y - v ↔ y - w = v) := fun v => by
      constructor <;> intro h <;> subst h <;> abel
    simp only [this, Finset.sum_ite_eq]
  simp only [hK, Finset.mul_sum]
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [mul_ite]

theorem latticeWalk_power_eq_coeff (d : ℕ) (hd : 0 < d) (n : ℕ) (z : Fin d → ℤ) :
    countableKernelPower (fun a b : Fin d → ℤ => latticeWalkStepKernel d hd a {b}) n 0 z =
      ((latticeStepAlg ℝ≥0∞ d (2 * (d : ℝ≥0∞))⁻¹) ^ n).coeff z := by
  induction n generalizing z with
  | zero => simp [countableKernelPower, one_def, Finsupp.single_apply]
  | succ n ih =>
    rw [latticeWalk_power_recursion, pow_succ, coeff_mul_latticeStepAlg]
    simp only [ih]

theorem latticeWalk_power_multinomial (d : ℕ) (hd : 0 < d) (n : ℕ) (z : Fin d → ℤ) :
    countableKernelPower (fun a b : Fin d → ℤ => latticeWalkStepKernel d hd a {b}) n 0 z =
      ∑ k ∈ univ.piAntidiag n, if sourcePairDifference d k = z then
        (Nat.multinomial univ k : ℝ≥0∞) / (2 * d) ^ n else 0 := by
  have h := addMonoidAlgebra_basis_sum_pow (R := ℝ≥0∞) (AddMonoidHom.id (Fin (d*2) → ℕ))
    (2 * (d : ℝ≥0∞))⁻¹ n
  simp only [AddMonoidHom.id_apply] at h
  rw [latticeWalk_power_eq_coeff, latticeStepAlg_eq_map, ← map_pow, h, map_sum]
  simp only [mapDomainRingHom_apply, mapDomain_single, coeff_sum, coeff_single]
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply, ENNReal.inv_pow, div_eq_mul_inv]

theorem latticeWalk_power_multinomial_real (d : ℕ) (hd : 0 < d) (n : ℕ) (z : Fin d → ℤ) :
    (countableKernelPower (fun a b : Fin d → ℤ => latticeWalkStepKernel d hd a {b}) n 0 z).toReal =
      ∑ k ∈ univ.piAntidiag n, if sourcePairDifference d k = z then
        (Nat.multinomial univ k : ℝ) / (2 * d) ^ n else 0 := by
  rw [latticeWalk_power_multinomial, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp [ENNReal.toReal_div]
  · intro k _
    split_ifs
    · exact ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by positivity)
    · exact ENNReal.zero_ne_top

/-- The index set `{(r₁,…,r_d) ∈ ℕ^d : 2r₁+⋯+2r_d = n}`. -/
def latticeReturnIndex (d n : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ => range (n+1)).filter fun r => ∑ i, 2 * r i = n

theorem mem_latticeReturnIndex (d n : ℕ) (r : Fin d → ℕ) :
    r ∈ latticeReturnIndex d n ↔ ∑ i, 2 * r i = n := by
  simp only [latticeReturnIndex, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h i
  have := Finset.single_le_sum (f := fun i => 2 * r i) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)
  rw [h] at this; omega

private def dup (d : ℕ) (r : Fin d → ℕ) : Fin (d*2) → ℕ := fun j => r (finProdFinEquiv.symm j).1

private theorem dup_sum (d : ℕ) (r : Fin d → ℕ) : ∑ j, dup d r j = ∑ i, 2 * r i := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp [dup, two_mul]

private theorem dup_prod (d : ℕ) (r : Fin d → ℕ) :
    ∏ j, ((dup d r j).factorial : ℝ) = ∏ i, ((r i).factorial : ℝ) ^ 2 := by
  rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  simp [dup, sq]

theorem latticeWalk_return_formula (d : ℕ) (hd : 0 < d) (n : ℕ) :
    (countableKernelPower (fun a b : Fin d → ℤ => latticeWalkStepKernel d hd a {b}) n 0 0).toReal =
      1 / (2 * d : ℝ) ^ n * ∑ r ∈ latticeReturnIndex d n,
        (n.factorial : ℝ) / ∏ i, ((r i).factorial : ℝ) ^ 2 := by
  rw [latticeWalk_power_multinomial_real, ← Finset.sum_filter, Finset.mul_sum]
  symm
  refine Finset.sum_nbij' (dup d) (fun k i => k (finProdFinEquiv (i, 0))) ?_ ?_ ?_ ?_ ?_
  · intro r hr
    simp only [latticeReturnIndex, Finset.mem_filter] at hr
    simp only [Finset.mem_filter, Finset.mem_piAntidiag, dup_sum, hr.2, true_and]
    refine ⟨fun _ _ => Finset.mem_univ _, ?_⟩
    ext i; simp [sourcePairDifference, dup]
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_piAntidiag] at hk
    have hpair (i : Fin d) : k (finProdFinEquiv (i, 1)) = k (finProdFinEquiv (i, 0)) := by
      have := congrFun hk.2 i
      simp [sourcePairDifference, sub_eq_zero] at this
      omega
    have hsum : ∑ i, 2 * k (finProdFinEquiv (i, 0)) = n := by
      rw [← hk.1.1, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      simp [Fin.sum_univ_two, hpair, two_mul]
    simp only [latticeReturnIndex, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    refine ⟨fun i => ?_, hsum⟩
    have := Finset.single_le_sum (f := fun i => 2 * k (finProdFinEquiv (i, 0)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [hsum] at this; omega
  · intro r _; funext i; simp [dup]
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_piAntidiag] at hk
    funext j
    obtain ⟨⟨i, b⟩, rfl⟩ := finProdFinEquiv.surjective j
    simp only [dup, Equiv.symm_apply_apply]
    fin_cases b
    · rfl
    · have := congrFun hk.2 i
      simp [sourcePairDifference, sub_eq_zero] at this
      exact_mod_cast this
  · intro r hr
    simp only [latticeReturnIndex, Finset.mem_filter] at hr
    have hspec := Nat.multinomial_spec univ (dup d r)
    rw [dup_sum, hr.2] at hspec
    have hcast : (∏ j, ((dup d r j).factorial : ℝ)) * (Nat.multinomial univ (dup d r) : ℝ) =
        (n.factorial : ℝ) := by exact_mod_cast hspec
    rw [dup_prod] at hcast
    have hne : (∏ i, ((r i).factorial : ℝ) ^ 2) ≠ 0 := by positivity
    rw [← hcast]
    field_simp

theorem latticeWalk_power_translate (d : ℕ) (hd : 0 < d) (n : ℕ) (x z : Fin d → ℤ) :
    countableKernelPower (fun a b : Fin d → ℤ => latticeWalkStepKernel d hd a {b}) n x (x + z) =
      countableKernelPower (fun a b : Fin d → ℤ => latticeWalkStepKernel d hd a {b}) n 0 z := by
  induction n generalizing z with
  | zero => simp [countableKernelPower, eq_comm (a := (0 : Fin d → ℤ))]
  | succ n ih =>
    rw [latticeWalk_power_recursion, latticeWalk_power_recursion]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [show x + z - v = x + (z - v) by abel, ih]

/-- The symmetric multinomial law on `ℕ^{2d}` (`n` independent throws of a fair die with
`2d` faces), as a finite combination of Dirac masses. -/
def symmetricMultinomialMeasure (d n : ℕ) : Measure (Fin (d*2) → ℕ) :=
  ∑ k ∈ univ.piAntidiag n, ((Nat.multinomial univ k : ℝ≥0∞) / (2 * d) ^ n) • Measure.dirac k

theorem latticeWalk_power_eq_multinomial_image (d : ℕ) (hd : 0 < d) (n : ℕ) (z : Fin d → ℤ) :
    countableKernelPower (fun a b : Fin d → ℤ => latticeWalkStepKernel d hd a {b}) n 0 z =
      (symmetricMultinomialMeasure d n).map (sourcePairDifference d) {z} := by
  rw [latticeWalk_power_multinomial, Measure.map_apply (measurable_of_countable _)
    (measurableSet_singleton z), symmetricMultinomialMeasure]
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Measure.dirac_apply' _ ((measurableSet_singleton z).preimage (measurable_of_countable _))]
  by_cases h : sourcePairDifference d k = z <;> simp [h, Set.indicator]

/-- On the original probability space of example `xp:mas`: `Loi(Xₙ-X₀) = Pⁿ(0,·)`. -/
theorem latticeWalk_displacement_law {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} (hd : 0 < d)
    (X D : ℕ → Ω → (Fin d → ℤ)) (hX : ∀ n, Measurable (X n)) (hm : ∀ n, Measurable (D n))
    (h0 : IndepFun (X 0) (fun ω k => D k ω) P) (hi : iIndepFun D P)
    (hU : ∀ n, HasLaw (D n) (latticeStepUniformLaw d hd).toMeasure P)
    (step : ∀ n, ∀ᵐ ω ∂P, X (n+1) ω = X n ω + D n ω) (n : ℕ) (z : Fin d → ℤ) :
    P {ω | X n ω - X 0 ω = z} =
      countableKernelPower (fun a b : Fin d → ℤ => latticeWalkStepKernel d hd a {b}) n 0 z := by
  obtain ⟨S, hSm, hSt, hSi, hSk⟩ := latticeWalk_is_source_chain P hd X D hX hm h0 hi hU step
  let E : (Fin d → ℤ) → Set Ω := fun x => {ω | X 0 ω = x ∧ X n ω = x + z}
  have hset : {ω | X n ω - X 0 ω = z} = ⋃ x, E x := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, E]
    constructor
    · intro h; exact ⟨X 0 ω, rfl, by rw [← h]; abel⟩
    · rintro ⟨x, hx, hy⟩; rw [hy, hx]; abel
  have hdisj : Pairwise (Function.onFun Disjoint E) := by
    intro x y hxy
    rw [Function.onFun, Set.disjoint_left]
    exact fun ω hx hy => hxy (hx.1.symm.trans hy.1)
  have hmeas (x : Fin d → ℤ) : MeasurableSet (E x) :=
    ((measurableSet_singleton x).preimage (hX 0)).inter
      ((measurableSet_singleton _).preimage (hX n))
  have hE (x : Fin d → ℤ) : P (E x) = S.initialLaw x *
      countableKernelPower (fun a b : Fin d → ℤ => latticeWalkStepKernel d hd a {b}) n 0 z := by
    have h := sourceMarkovProcess_initial_final_joint S n x (x + z)
    rw [hSm, hSt, hSk, latticeWalk_power_translate] at h
    exact h
  rw [hset, measure_iUnion hdisj hmeas]
  simp only [hE]
  rw [ENNReal.tsum_mul_right, S.initialLaw_sum, one_mul]

/-- `Loi(Xₙ | X₀ = 0) = Pⁿ(0,·)`, with the chapter's positive conditioning-mass convention. -/
theorem latticeWalk_conditional_law_from_origin {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} (hd : 0 < d)
    (X D : ℕ → Ω → (Fin d → ℤ)) (hX : ∀ n, Measurable (X n)) (hm : ∀ n, Measurable (D n))
    (h0 : IndepFun (X 0) (fun ω k => D k ω) P) (hi : iIndepFun D P)
    (hU : ∀ n, HasLaw (D n) (latticeStepUniformLaw d hd).toMeasure P)
    (step : ∀ n, ∀ᵐ ω ∂P, X (n+1) ω = X n ω + D n ω) (hpos : P {ω | X 0 ω = 0} ≠ 0)
    (n : ℕ) (z : Fin d → ℤ) :
    P {ω | X 0 ω = 0 ∧ X n ω = z} / P {ω | X 0 ω = 0} =
      countableKernelPower (fun a b : Fin d → ℤ => latticeWalkStepKernel d hd a {b}) n 0 z := by
  obtain ⟨S, hSm, hSt, hSi, hSk⟩ := latticeWalk_is_source_chain P hd X D hX hm h0 hi hU step
  have hpos' : S.initialLaw 0 ≠ 0 := by
    rw [hSi]; dsimp only; rw [Measure.map_apply (hX 0) (measurableSet_singleton 0)]; exact hpos
  have h := sourceMarkovProcess_conditional_transition_power S n 0 z hpos'
  rw [hSm, hSt, hSk] at h
  exact h

/-- The uniform law `(δ_{e₁}+⋯+δ_{e_{2d}})/(2d)` on the basis vectors of `ℕ^{2d}`. -/
def uniformBasisMeasure (d : ℕ) : Measure (Fin (d*2) → ℕ) :=
  (2 * (d : ℝ≥0∞))⁻¹ • ∑ j : Fin (d*2), Measure.dirac (Pi.single j 1)

/-- Display of lines 4006–4010: `((δ_{e₁}+⋯+δ_{e_{2d}})/(2d))^{*n}
= (2d)^{-n} ∑_{k₁+⋯+k_{2d}=n} n!/(k₁!⋯k_{2d}!) δ_{(k₁,…,k_{2d})}`. -/
theorem uniformBasisMeasure_convPow (d n : ℕ) :
    measureConvPow (uniformBasisMeasure d) n = symmetricMultinomialMeasure d n := by
  have hu : uniformBasisMeasure d =
      algToMeasure (∑ j : Fin (d*2), single (Pi.single j 1) (2 * (d : ℝ≥0∞))⁻¹) := by
    rw [show algToMeasure (∑ j : Fin (d*2), single (Pi.single j 1) (2 * (d : ℝ≥0∞))⁻¹) =
      algToMeasureHom (∑ j : Fin (d*2), single (Pi.single j 1) (2 * (d : ℝ≥0∞))⁻¹) from rfl,
      map_sum]
    simp only [uniformBasisMeasure, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => (algToMeasure_single _ _).symm
  have h := addMonoidAlgebra_basis_sum_pow (R := ℝ≥0∞) (AddMonoidHom.id (Fin (d*2) → ℕ))
    (2 * (d : ℝ≥0∞))⁻¹ n
  simp only [AddMonoidHom.id_apply] at h
  rw [hu, measureConvPow_algToMeasure, h,
    show algToMeasure (∑ k ∈ univ.piAntidiag n, single k ((Nat.multinomial univ k : ℝ≥0∞) *
      (2 * (d : ℝ≥0∞))⁻¹ ^ n)) = algToMeasureHom (∑ k ∈ univ.piAntidiag n,
      single k ((Nat.multinomial univ k : ℝ≥0∞) * (2 * (d : ℝ≥0∞))⁻¹ ^ n)) from rfl, map_sum]
  simp only [symmetricMultinomialMeasure, ENNReal.inv_pow, div_eq_mul_inv]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact algToMeasure_single _ _

/-- Lines 4004–4005: the symmetric multinomial law is the law of the vector of face counts
of `n` independent throws of a fair die with `2d` faces. -/
theorem symmetricMultinomial_law_of_dice {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (d : ℕ) (Y : ℕ → Ω → Fin (d*2)) (hY : ∀ m, Measurable (Y m))
    (hind : iIndepFun Y P) (hunif : ∀ m j, P {ω | Y m ω = j} = (2 * (d : ℝ≥0∞))⁻¹) (n : ℕ) :
    P.map (fun ω => ∑ m ∈ range n, (Pi.single (Y m ω) 1 : Fin (d*2) → ℕ)) =
      symmetricMultinomialMeasure d n := by
  rw [← uniformBasisMeasure_convPow]
  let F : ℕ → Ω → (Fin (d*2) → ℕ) := fun m ω => Pi.single (Y m ω) 1
  have hF (m : ℕ) : Measurable (F m) :=
    (measurable_of_countable (fun j : Fin (d*2) => (Pi.single j 1 : Fin (d*2) → ℕ))).comp (hY m)
  have hFi : iIndepFun F P := hind.comp (fun _ j => (Pi.single j 1 : Fin (d*2) → ℕ))
    (fun _ => measurable_of_countable _)
  have hlaw (m : ℕ) : P.map (F m) = uniformBasisMeasure d := by
    refine Measure.ext_of_singleton fun u => ?_
    rw [Measure.map_apply (hF m) (measurableSet_singleton u), uniformBasisMeasure]
    simp only [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton u)]
    have hpre : F m ⁻¹' {u} = ⋃ j ∈ univ.filter (fun j : Fin (d*2) => Pi.single j 1 = u),
        {ω | Y m ω = j} := by
      ext ω; simp [F]
    rw [hpre, measure_biUnion_finset]
    · simp only [hunif, Finset.sum_const, nsmul_eq_mul, Set.indicator, Set.mem_singleton_iff,
        Pi.one_apply, Finset.sum_boole]
      ring
    · intro i _ j _ hij
      exact Set.disjoint_left.mpr fun ω hi hj => hij (hi.symm.trans hj)
    · exact fun j _ => (measurableSet_singleton j).preimage (hY m)
  induction n with
  | zero =>
    simp [measureConvPow, Measure.map_const]
  | succ n ih =>
    have hsum : (fun ω => ∑ m ∈ range (n+1), F m ω) = (∑ m ∈ range n, F m) + F n := by
      funext ω; simp [Finset.sum_range_succ]
    change P.map (fun ω => ∑ m ∈ range (n+1), F m ω) = _
    have hmeas : Measurable (∑ m ∈ range n, F m) := by
      rw [show (∑ m ∈ range n, F m) = fun ω => ∑ m ∈ range n, F m ω by funext ω; simp]
      exact Finset.measurable_sum _ fun m _ => hF m
    rw [hsum, (hFi.indepFun_finsetSum_of_notMem hF (Finset.notMem_range_self)).map_add_eq_map_conv_map
      hmeas (hF n), hlaw, measureConvPow]
    congr 1
    rw [← ih]
    congr 1
    funext ω; simp [F]

/-! ## Source endpoints (ch-markov.tex lines 3998–4010 and 4036–4040) -/

/-- Lines 4001–4003: in 0-based indices, coordinate `i` of the image of
`(k₀,…,k_{2d-1}) ∈ ℕ^{2d}` is `k_{2i} - k_{2i+1}`. -/
theorem source_lattice_pair_difference_map (d : ℕ) (k : Fin (d*2) → ℕ) (i : Fin d) :
    sourcePairDifference d k i =
      (k ⟨2 * i, by omega⟩ : ℤ) - k ⟨2 * i + 1, by omega⟩ := by
  have h0 : finProdFinEquiv (i, (0 : Fin 2)) = ⟨2 * i, by omega⟩ :=
    Fin.ext (by rw [finProdFinEquiv_val]; simp)
  have h1 : finProdFinEquiv (i, (1 : Fin 2)) = ⟨2 * i + 1, by omega⟩ :=
    Fin.ext (by rw [finProdFinEquiv_val]; simp)
  simp only [sourcePairDifference, AddMonoidHom.coe_mk, ZeroHom.coe_mk, h0, h1]

/-- Lines 3998–4003: for every `d ≥ 1` and `n`, on the original probability space of
example `xp:mas`, `Loi(Xₙ-X₀) = Loi(Xₙ | X₀=0) = Pⁿ(0,·)` (the conditional law whenever
`P(X₀=0) > 0`), and this law is the image of the symmetric multinomial law on `ℕ^{2d}` by
`(k₁,…,k_{2d}) ↦ (k₁-k₂,…,k_{2d-1}-k_{2d})`. -/
theorem source_lattice_walk_law_multinomial_image {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ} (hd : 0 < d)
    (X D : ℕ → Ω → (Fin d → ℤ)) (hX : ∀ n, Measurable (X n)) (hm : ∀ n, Measurable (D n))
    (h0 : IndepFun (X 0) (fun ω k => D k ω) P) (hi : iIndepFun D P)
    (hU : ∀ n, HasLaw (D n) (latticeStepUniformLaw d hd).toMeasure P)
    (step : ∀ n, ∀ᵐ ω ∂P, X (n+1) ω = X n ω + D n ω) (n : ℕ) (z : Fin d → ℤ) :
    P {ω | X n ω - X 0 ω = z} =
        countableKernelPower (fun a b : Fin d → ℤ => latticeWalkStepKernel d hd a {b}) n 0 z ∧
    (P {ω | X 0 ω = 0} ≠ 0 → P {ω | X 0 ω = 0 ∧ X n ω = z} / P {ω | X 0 ω = 0} =
        countableKernelPower (fun a b : Fin d → ℤ => latticeWalkStepKernel d hd a {b}) n 0 z) ∧
    countableKernelPower (fun a b : Fin d → ℤ => latticeWalkStepKernel d hd a {b}) n 0 z =
        (symmetricMultinomialMeasure d n).map (sourcePairDifference d) {z} :=
  ⟨latticeWalk_displacement_law P hd X D hX hm h0 hi hU step n z,
    fun hpos => latticeWalk_conditional_law_from_origin P hd X D hX hm h0 hi hU step hpos n z,
    latticeWalk_power_eq_multinomial_image d hd n z⟩

/-- Lines 4004–4005: the symmetric multinomial law on `ℕ^{2d}` is the law of the face counts
of `n` independent throws of a fair `2d`-faced die (heads/tails when `d = 1`). -/
theorem source_symmetric_multinomial_dice {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (d : ℕ) (Y : ℕ → Ω → Fin (d*2)) (hY : ∀ m, Measurable (Y m))
    (hind : iIndepFun Y P) (hunif : ∀ m j, P {ω | Y m ω = j} = (2 * (d : ℝ≥0∞))⁻¹) (n : ℕ) :
    P.map (fun ω => ∑ m ∈ range n, (Pi.single (Y m ω) 1 : Fin (d*2) → ℕ)) =
      symmetricMultinomialMeasure d n :=
  symmetricMultinomial_law_of_dice P d Y hY hind hunif n

/-- Lines 4006–4010: `((δ_{e₁}+⋯+δ_{e_{2d}})/(2d))^{*n}
= (2d)^{-n} ∑_{k₁+⋯+k_{2d}=n} n!/(k₁!⋯k_{2d}!) δ_{(k₁,…,k_{2d})}`, with the measure
convolution of Mathlib and `n!/(k₁!⋯k_{2d}!) = Nat.multinomial`. -/
theorem source_uniform_basis_convolution_power (d n : ℕ) :
    measureConvPow ((2 * (d : ℝ≥0∞))⁻¹ • ∑ j : Fin (d*2), Measure.dirac (Pi.single j 1)) n =
      ∑ k ∈ univ.piAntidiag n,
        ((Nat.multinomial univ k : ℝ≥0∞) / (2 * d) ^ n) • Measure.dirac k :=
  uniformBasisMeasure_convPow d n

/-- The multinomial coefficient is `n!/(k₁!⋯k_{2d}!)` on `{k₁+⋯+k_{2d}=n}`. -/
theorem source_multinomial_coefficient (d n : ℕ) (k : Fin (d*2) → ℕ)
    (hk : k ∈ univ.piAntidiag n) :
    (Nat.multinomial univ k : ℝ) = n.factorial / ∏ j, ((k j).factorial : ℝ) := by
  rw [Finset.mem_piAntidiag] at hk
  have h := Nat.multinomial_spec univ k
  rw [hk.1] at h
  have hne : (∏ j, ((k j).factorial : ℝ)) ≠ 0 := by positivity
  rw [eq_div_iff hne, ← h]; push_cast; ring

/-- Lines 4036–4040: for all `d ≥ 1` and `n ≥ 1`,
`Pⁿ(0,0) = (2d)^{-n} ∑_{2r₁+⋯+2r_d=n} n!/(r₁!²⋯r_d!²)` (in fact for every `n`). -/
theorem source_lattice_walk_return_multinomial_formula (d : ℕ) (hd : 0 < d) (n : ℕ) :
    (countableKernelPower (fun a b : Fin d → ℤ => latticeWalkStepKernel d hd a {b}) n 0 0).toReal =
      1 / (2 * d : ℝ) ^ n * ∑ r ∈ latticeReturnIndex d n,
        (n.factorial : ℝ) / ∏ i, ((r i).factorial : ℝ) ^ 2 :=
  latticeWalk_return_formula d hd n

end ProSto.Markov
