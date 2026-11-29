import ProSto.Markov.SourceMetropolisUniformUpdate

/-! An already reversible proposal is left unchanged. Small acceptance on one edge
alone cannot determine the convergence rate of the resulting transition kernel. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
noncomputable section
namespace ProSto.Markov

private theorem stochastic_eq_of_off_diagonal {E : Type*} [DecidableEq E]
    (P R : E → E → ℝ) (p : ∀ x, HasSum (P x) 1) (r : ∀ x, HasSum (R x) 1)
    (same : ∀ x y, x ≠ y → P x y = R x y) : P = R := by
  funext x y
  by_cases h : x = y
  · subst y
    have s (f : E → ℝ) (hf : HasSum f 1) :
        1 = f x + ∑' y, if y = x then 0 else f y :=
      hf.tsum_eq.symm.trans (hf.summable.tsum_eq_add_tsum_ite x)
    have eq : (∑' y, if y = x then 0 else P x y) = ∑' y, if y = x then 0 else R x y := by
      apply tsum_congr
      intro y
      by_cases hy : y = x
      · simp [hy]
      · simp [hy,same x y (Ne.symm hy)]
    linarith [s _ (p x),s _ (r x)]
  · exact same x y h

theorem metropolis_reversible_proposal_fixed {E : Type*} [Countable E] [DecidableEq E]
    (m : E → ℝ) (R : E → E → ℝ) (pos : ∀ x, 0 < m x)
    (n : ∀ x y, 0 ≤ R x y) (rows : ∀ x, ∑' y, R x y = 1)
    (balance : ∀ x y, m x * R x y = m y * R y x) :
    (∀ x y, 0 < R x y → mhAcceptance (m x) (m y) (R x y) (R y x) = 1) ∧
      mhHastingsEntry m R = R := by
  have accept (x y) (h : 0 < R x y) : mhAcceptance (m x) (m y) (R x y) (R y x) = 1 := by
    simp [mhAcceptance,h,← balance x y,(mul_pos (pos x) h).ne']
  refine ⟨accept,stochastic_eq_of_off_diagonal _ _ (metropolis_entry_and_thinning m R pos n rows).2.2.1
    (fun x => ?_) ?_⟩
  · have hs : Summable (R x) := by
      by_contra h
      have := rows x
      simp [tsum_eq_zero_of_not_summable h] at this
    exact (rows x) ▸ hs.hasSum
  · intro x y hxy
    by_cases h : 0 < R x y
    · simp [mhHastingsEntry,hxy,accept x y h]
    · have z := le_antisymm (not_lt.mp h) (n x y)
      simp [mhHastingsEntry,hxy,z]
/-- Conditional on the candidate being y, the actual rejected fraction is 1−a(y). -/
theorem rejection_probability_given_proposal {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [MeasurableSingletonClass E] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → E) (U : Ω → ℝ) (mY : Measurable Y) (mU : Measurable U)
    (coin : P.map U = ProSto.Gaussian.rejectionSamplerUniformLaw) (ind : IndepFun Y U P)
    (a : E → ℝ) (y : E) (b : a y ∈ Set.Icc 0 1) (py : P (Y ⁻¹' {y}) ≠ 0) :
    (P[|Y ⁻¹' {y}]) {ω | a (Y ω) ≤ U ω} = 1 - ENNReal.ofReal (a y) := by
  let H := Y ⁻¹' {y}
  have eq : H ∩ {ω | a (Y ω) ≤ U ω} = H ∩ U ⁻¹' Set.Ici (a y) := by
    ext ω
    change (Y ω = y ∧ a (Y ω) ≤ U ω) ↔ Y ω = y ∧ a y ≤ U ω
    constructor <;> rintro ⟨e,h⟩ <;> exact ⟨e,by simpa [e] using h⟩
  change P[|H] _ = _
  rw [cond_apply (mY (measurableSet_singleton _)),eq,
    ind.measure_inter_preimage_eq_mul {y} (Set.Ici (a y)) (measurableSet_singleton _) measurableSet_Ici,
    ←mul_assoc,ENNReal.inv_mul_cancel py (measure_ne_top P _),one_mul]
  rw [←Set.compl_Iio,Set.preimage_compl,measure_compl (mU measurableSet_Iio) (measure_ne_top P _),
    measure_univ,←Measure.map_apply mU measurableSet_Iio,coin,
    ProSto.Gaussian.rejectionSampler_uniform_threshold _ b.1 b.2]

/-- For any acceptance p in (0,1), one proposal accepts every move, and a second
one accepts the move 1 → 0 with probability p. Both yield the identical kernel. -/
theorem acceptance_size_does_not_determine_mixing (p : ℝ) (hp : 0 < p) (h1 : p < 1) :
    let m := fun x : Fin 2 => if x = 0 then p / (1+p) else 1 / (1+p)
    let Q := fun x y : Fin 2 => if x = 0 then (1/2 : ℝ) else if y = 0 then p/2 else 1-p/2
    let R := fun _ _ : Fin 2 => (1/2 : ℝ)
    (∀ x, 0 < m x) ∧ (∑' x, m x) = 1 ∧
    (∀ x y, 0 < Q x y ∧ 0 < R x y) ∧ (∀ x, ∑' y, Q x y = 1 ∧ ∑' y, R x y = 1) ∧
    (∀ x y, mhAcceptance (m x) (m y) (Q x y) (Q y x) = 1) ∧
    mhAcceptance (m 1) (m 0) (R 1 0) (R 0 1) = p ∧
    mhHastingsEntry m Q = Q ∧ mhHastingsEntry m R = Q := by
  intro m Q R
  have den : 0 < 1+p := by linarith
  have pm x : 0 < m x := by dsimp [m]; split <;> positivity
  have pq x y : 0 < Q x y := by dsimp [Q]; split_ifs <;> linarith
  have pr x y : 0 < R x y := by norm_num [R]
  have qrows x : ∑' y, Q x y = 1 := by
    fin_cases x <;> simp [Q,tsum_fintype,Fin.sum_univ_two] <;> ring
  have rrows x : ∑' y, R x y = 1 := by norm_num [R,tsum_fintype,Fin.sum_univ_two]
  have bal (x y : Fin 2) : m x * Q x y = m y * Q y x := by
    fin_cases x <;> fin_cases y <;> norm_num [Q,m] <;> ring
  obtain ⟨all,fix⟩ := metropolis_reversible_proposal_fixed m Q pm (fun x y => (pq x y).le) qrows bal
  have down : mhAcceptance (m 1) (m 0) (R 1 0) (R 0 1) = p := by
    have ratio : m 0 * R 0 1 / (m 1 * R 1 0) = p := by
      norm_num [m,R]; field_simp
    simp [mhAcceptance,pr,ratio,h1.le]
  have up : mhAcceptance (m 0) (m 1) (R 0 1) (R 1 0) = 1 := by
    apply ((metropolis_acceptance_defect m R 0 1 (pm 0) (pm 1) (pr 0 1) (pr 1 0)).1).mpr
    exact mul_le_mul_of_nonneg_right ((div_le_div_iff_of_pos_right den).mpr h1.le) (pr 0 1).le
  refine ⟨pm,?_,fun x y => ⟨pq x y,pr x y⟩,fun x => ⟨qrows x,rrows x⟩,
    fun x y => all x y (pq x y),down,fix,?_⟩
  · simp [m,tsum_fintype,Fin.sum_univ_two];field_simp;ring
  · apply stochastic_eq_of_off_diagonal _ _ (metropolis_entry_and_thinning m R pm
      (fun x y => (pr x y).le) rrows).2.2.1 (fun x => (qrows x) ▸ (hasSum_fintype _).summable.hasSum)
    intro x y hxy
    fin_cases x <;> fin_cases y <;> first | exact False.elim (hxy rfl) | skip
    · change R 0 1 * mhAcceptance (m 0) (m 1) (R 0 1) (R 1 0) = Q 0 1
      rw [up];norm_num [R,Q]
    · change R 1 0 * mhAcceptance (m 1) (m 0) (R 1 0) (R 0 1) = Q 1 0
      rw [down];norm_num [R,Q];ring
end ProSto.Markov
