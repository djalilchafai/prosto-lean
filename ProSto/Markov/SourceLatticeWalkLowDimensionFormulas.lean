import ProSto.Markov.LatticePlanarReturnGreen
import ProSto.Markov.BernoulliIidGainsSource
import Mathlib.Data.Nat.Choose.Vandermonde

/-! Low-dimensional formulas for the simple random walk on `ℤᵈ`,
`ch-markov.tex` lines 3995–3997 (`d = 1`: Bernoulli process) and 4045–4053
(`d = 2`: Vandermonde identity and the diagonal return probabilities). -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal ProbabilityTheory
noncomputable section
namespace ProSto.Markov

/-- The fair coin parameter. -/
def halfUnit : unitInterval := ⟨1/2, by norm_num, by norm_num⟩

private theorem map_bernoulli {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (g : X → Y) (hg : Measurable g) (x y : X) (p : unitInterval) :
    (Ber(x, y, p)).map g = Ber(g x, g y, p) := by
  rw [bernoulliMeasure_def, bernoulliMeasure_def, Measure.map_add _ _ hg, Measure.map_smul,
    Measure.map_smul, Measure.map_dirac' hg, Measure.map_dirac' hg]
  all_goals exact hg.aemeasurable

private def eOne : Fin 1 → ℤ := fun _ => 1

private theorem mem_dirs_one (v : Fin 1 → ℤ) :
    v ∈ latticeStepDirections 1 ↔ v = eOne ∨ v = -eOne := by
  rw [mem_latticeStepDirections_iff]
  simp only [Fin.sum_univ_one]
  constructor
  · intro h
    rcases Int.natAbs_eq_iff.mp h with h | h
    · left; funext i; rw [Subsingleton.elim i 0]; simpa [eOne] using h
    · right; funext i; rw [Subsingleton.elim i 0]; simpa [eOne] using h
  · rintro (rfl | rfl) <;> simp [eOne]

private theorem uniform_one_eq_bernoulli :
    (latticeStepUniformLaw 1 one_pos).toMeasure = Ber(eOne, -eOne, halfUnit) := by
  have hne : eOne ≠ -eOne := by
    intro h; have := congrFun h 0; simp [eOne] at this
  apply Measure.ext_of_singleton
  intro v
  rw [latticeStepUniformLaw_atom, bernoulliMeasure_def]
  simp only [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
    Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply, mem_dirs_one]
  have h2 : (2 * ((1:ℕ) : ℝ≥0∞))⁻¹ = (unitInterval.toNNReal halfUnit : ℝ≥0∞) := by
    simp only [Nat.cast_one, mul_one]
    rw [show (unitInterval.toNNReal halfUnit : ℝ≥0∞) = ENNReal.ofReal (1/2) from
      (ENNReal.ofReal_coe_nnreal).symm, one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
    simp
  have h3 : unitInterval.toNNReal (unitInterval.symm halfUnit) =
      unitInterval.toNNReal halfUnit := by
    congr 1; ext; simp [halfUnit, unitInterval.coe_symm_eq]; norm_num
  rw [h3]
  have hh : (unitInterval.toNNReal halfUnit : ℝ≥0∞) = 2⁻¹ := by rw [← h2]; simp
  by_cases h1 : v = eOne
  · subst h1; simp [hne, Ne.symm hne, hh, ENNReal.smul_def]
  · by_cases h2' : v = -eOne
    · subst h2'; simp [hne, Ne.symm hne, hh, ENNReal.smul_def]
    · have a1 : ¬ eOne = v := fun h => h1 h.symm
      have a2 : ¬ -eOne = v := fun h => h2' h.symm
      simp [h1, h2', a1, a2]

/-- Lines 3995–3997. For the simple walk on `ℤ` (`d = 1`) built as in example `xp:mas`
from iid uniform steps `D n ∈ {±e₁}` (`X_{n+1} = X_n + D_n` almost surely): almost surely
`X_n - X_0` and `n` have the same parity for all `n`, and `(X_n - X_0 + n)/2` is the
number of `+1` steps among the first `n`; these indicators are iid `Ber(1/2)` on the
original space, so `(½(X_n - X_0 + n))ₙ` is a Bernoulli process of parameter `1/2`
(the chain of example `xp:bernoulli` started at `0`). -/
theorem source_lattice_walk_one_dim_bernoulli_process {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X D : ℕ → Ω → (Fin 1 → ℤ))
    (hm : ∀ n, Measurable (D n)) (hi : iIndepFun D P)
    (hU : ∀ n, HasLaw (D n) (latticeStepUniformLaw 1 one_pos).toMeasure P)
    (step : ∀ n, ∀ᵐ ω ∂P, X (n+1) ω = X n ω + D n ω) :
    let β : ℕ → Ω → ℕ := fun j ω => if D j ω 0 = 1 then 1 else 0
    (iIndepFun β P ∧ ∀ j, HasLaw (β j) (Ber((1:ℕ), 0, halfUnit)) P) ∧
    (∀ᵐ ω ∂P, ∀ n : ℕ, Even (X n ω 0 - X 0 ω 0 + n) ∧
      (X n ω 0 - X 0 ω 0 + n) / 2 = ((∑ j ∈ range n, β j ω : ℕ) : ℤ)) ∧
    ∃ S : SourceMarkovProcess Ω ℕ, S.measure = P ∧
      (∀ ω n, S.trajectory ω n = ∑ j ∈ range n, β j ω) ∧
      (∀ᵐ ω ∂P, ∀ n, (S.trajectory ω n : ℤ) = (X n ω 0 - X 0 ω 0 + n) / 2) ∧
      S.initialLaw = (fun z => if z = 0 then 1 else 0) ∧
      (∀ x y, S.transition x y = if y = x+1 then ENNReal.ofReal (1/2)
        else if y = x then ENNReal.ofReal (1 - 1/2) else 0) := by
  intro β
  let g : (Fin 1 → ℤ) → ℕ := fun v => if v 0 = 1 then 1 else 0
  have mg : Measurable g := measurable_of_countable g
  have hβm (j : ℕ) : Measurable (β j) := mg.comp (hm j)
  have indep : iIndepFun β P := hi.comp (fun _ => g) (fun _ => mg)
  have law (j : ℕ) : HasLaw (β j) (Ber((1:ℕ), 0, halfUnit)) P := by
    have h := (⟨mg.aemeasurable, rfl⟩ : HasLaw g ((latticeStepUniformLaw 1 one_pos).toMeasure.map g)
      (latticeStepUniformLaw 1 one_pos).toMeasure).comp (hU j)
    rw [uniform_one_eq_bernoulli, map_bernoulli g mg] at h
    have e1 : g eOne = 1 := by simp [g, eOne]
    have e0 : g (-eOne) = 0 := by simp [g, eOne]
    rw [e1, e0] at h
    exact h
  -- the steps are a.s. signed basis vectors
  have supp (j : ℕ) : ∀ᵐ ω ∂P, D j ω 0 = 2 * (β j ω : ℤ) - 1 := by
    have hD : HasLaw (D j) (Ber(eOne, -eOne, halfUnit)) P := by
      rw [← uniform_one_eq_bernoulli]; exact hU j
    have hs : ∀ᵐ ω ∂P, D j ω = eOne ∨ D j ω = -eOne := by
      apply (hD.ae_iff (p := fun v => v = eOne ∨ v = -eOne) (measurable_of_countable _)).mpr
      simp only [bernoulliMeasure_def, ae_add_measure_iff]
      exact ⟨Measure.ae_smul_measure (by simp) _, Measure.ae_smul_measure (by simp) _⟩
    filter_upwards [hs] with ω h
    rcases h with h | h <;> simp [β, h, eOne]
  have path : ∀ᵐ ω ∂P, ∀ n, X n ω 0 - X 0 ω 0 + n = 2 * ((∑ j ∈ range n, β j ω : ℕ) : ℤ) := by
    filter_upwards [ae_all_iff.mpr step, ae_all_iff.mpr supp] with ω hst hsu n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [hst n, Pi.add_apply, Finset.sum_range_succ, Nat.cast_add, hsu n]
      push_cast at ih ⊢
      linarith
  obtain ⟨S, hS, htr, h0, hsucc, hinit, hK⟩ :=
    sourceBernoulliGains_original_chain P β halfUnit hβm indep law
  have par : ∀ᵐ ω ∂P, ∀ n : ℕ, Even (X n ω 0 - X 0 ω 0 + n) ∧
      (X n ω 0 - X 0 ω 0 + n) / 2 = ((∑ j ∈ range n, β j ω : ℕ) : ℤ) := by
    filter_upwards [path] with ω h n
    rw [h n]
    exact ⟨even_two_mul _, by omega⟩
  refine ⟨⟨indep, law⟩, par, S, hS, htr, ?_, hinit, ?_⟩
  · filter_upwards [par] with ω h n
    rw [htr, (h n).2]
  · intro x y
    rw [hK]
    simp [halfUnit]

/-- Lines 4045–4046: Vandermonde's formula `∑_{k=0}^n binom(n,k)² = binom(2n,n)`. -/
theorem source_vandermonde_squares (n : ℕ) :
    ∑ k ∈ range (n+1), (n.choose k) ^ 2 = (2*n).choose n :=
  Nat.sum_range_choose_sq n

private theorem multinomial_square_sum (n : ℕ) :
    ∑ r ∈ antidiagonal n, ((n.factorial : ℝ) / (r.1.factorial * r.2.factorial)) ^ 2 =
      ((2*n).factorial : ℝ) / (n.factorial : ℝ) ^ 2 := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have term (k : ℕ) (hk : k ∈ range (n+1)) :
      ((n.factorial : ℝ) / (k.factorial * (n-k).factorial)) ^ 2 = ((n.choose k : ℕ) : ℝ) ^ 2 := by
    rw [Nat.cast_choose ℝ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  rw [Finset.sum_congr rfl term]
  have h := congrArg (fun m : ℕ => (m : ℝ)) (Nat.sum_range_choose_sq n)
  push_cast at h
  rw [h, Nat.cast_choose ℝ (show n ≤ 2*n by omega), show 2*n - n = n by omega, sq]

/-- Lines 4047–4051: for `d = 2`, the displayed chain
`P^{2n}(0,0) = 4^{-2n} ∑_{r₁+r₂=n} (2n)!/(r₁!² r₂!²)
 = (2n)!/(4^{2n} n!²) ∑_{r₁+r₂=n} (n!/(r₁! r₂!))² = (2n)!/(4^{2n} n!²) · (2n)!/n!²`,
each equality separately. -/
theorem source_lattice_walk_planar_vandermonde_chain (n : ℕ) :
    let K := fun x y : Fin 2 → ℤ => latticeWalkStepKernel 2 (by decide) x {y}
    (countableKernelPower K (2*n) 0 0).toReal =
        1 / 4 ^ (2*n) * ∑ r ∈ antidiagonal n,
          ((2*n).factorial : ℝ) / ((r.1.factorial : ℝ) ^ 2 * (r.2.factorial : ℝ) ^ 2) ∧
    1 / 4 ^ (2*n) * ∑ r ∈ antidiagonal n,
          ((2*n).factorial : ℝ) / ((r.1.factorial : ℝ) ^ 2 * (r.2.factorial : ℝ) ^ 2) =
        ((2*n).factorial : ℝ) / (4 ^ (2*n) * (n.factorial : ℝ) ^ 2) *
          ∑ r ∈ antidiagonal n, ((n.factorial : ℝ) / (r.1.factorial * r.2.factorial)) ^ 2 ∧
    ((2*n).factorial : ℝ) / (4 ^ (2*n) * (n.factorial : ℝ) ^ 2) *
          ∑ r ∈ antidiagonal n, ((n.factorial : ℝ) / (r.1.factorial * r.2.factorial)) ^ 2 =
        ((2*n).factorial : ℝ) / (4 ^ (2*n) * (n.factorial : ℝ) ^ 2) *
          (((2*n).factorial : ℝ) / (n.factorial : ℝ) ^ 2) := by
  intro K
  have e2 : 1 / 4 ^ (2*n) * ∑ r ∈ antidiagonal n,
          ((2*n).factorial : ℝ) / ((r.1.factorial : ℝ) ^ 2 * (r.2.factorial : ℝ) ^ 2) =
        ((2*n).factorial : ℝ) / (4 ^ (2*n) * (n.factorial : ℝ) ^ 2) *
          ∑ r ∈ antidiagonal n, ((n.factorial : ℝ) / (r.1.factorial * r.2.factorial)) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    have h1 : (r.1.factorial : ℝ) ≠ 0 := by positivity
    have h2 : (r.2.factorial : ℝ) ≠ 0 := by positivity
    have h3 : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  have e3 := multinomial_square_sum n
  refine ⟨?_, e2, by rw [e3]⟩
  rw [e2, e3]
  have hd := (lattice_walk_planar_recurrence (0 : Fin 2 → ℤ)).1 (2*n)
  change countableKernelPower K (2*n) 0 0 = _ at hd
  rw [hd, (symmetric_integer_walk_return_formula n).2]
  simp only [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
  have h3 : (n.factorial : ℝ) ≠ 0 := by positivity
  rw [show (4:ℝ) ^ (2*n) = (2^(2*n))^2 by rw [← pow_mul, show (4:ℝ) = 2^2 by norm_num, ← pow_mul]; ring_nf]
  field_simp
  rw [← mul_pow, ← mul_pow, one_div, inv_mul_cancel₀ (by norm_num), one_pow, one_pow]

/-- Lines 4045–4053 (composite): for `d = 2`,
`P^{2n}(0,0) = ((2n)!/(4ⁿ n!²))²`, `G(0,0) = ∞` and the walk is recurrent. -/
theorem source_lattice_walk_planar_return_square_and_recurrence :
    let K := fun x y : Fin 2 → ℤ => latticeWalkStepKernel 2 (by decide) x {y}
    (∀ n, (countableKernelPower K (2*n) 0 0).toReal =
      (((2*n).factorial : ℝ) / (4 ^ n * (n.factorial : ℝ) ^ 2)) ^ 2) ∧
    kernelGreenPotential K 0 0 = ⊤ ∧
    sourceStateRecurrent K (fun a => probabilityMeasure_atom_sum (latticeWalkStepKernel 2 (by decide) a)
      ((latticeWalkStepKernel_markov 2 (by decide)).isProbabilityMeasure a)) 0 := by
  intro K
  refine ⟨fun n => ?_, (lattice_walk_planar_recurrence 0).2.1, (lattice_walk_planar_recurrence 0).2.2⟩
  rw [(source_lattice_walk_planar_vandermonde_chain n).1, (source_lattice_walk_planar_vandermonde_chain n).2.1,
    (source_lattice_walk_planar_vandermonde_chain n).2.2]
  have h3 : (n.factorial : ℝ) ≠ 0 := by positivity
  rw [show (4:ℝ) ^ (2*n) = (4^n)^2 by rw [← pow_mul]; ring_nf]
  field_simp

end ProSto.Markov
