import ProSto.Poisson.SourceMMInfClockCtmc
import ProSto.Poisson.SourceImmigrationDeathTransitionLaw
import ProSto.Poisson.ExponentialMeasureMemoryless

/-! ch-poisson.tex 2143–2149 (file M/M/∞), on the ACTUAL atom process of lines 2123–2127
(`SourceMMInfModel`: initial atoms with survival times `V_k ∼ Exp(μ)`, arrival waits
`E_j ∼ Exp(λ)`, lifetimes `L_j ∼ Exp(μ)`, all independent, random `N0`; `X_t` = number of
atoms present at time `t`, the accepted `immigrationCount`).

«Si n=0 alors l'étude est simplifiée car seul A est présent. Cette construction peut être
renouvelée de manière indépendante après le temps T, grâce à l'absence de mémoire des lois
exponentielles. Ce modèle correspond à une chaîne de Markov à temps continu sur E=ℕ avec
temporisation donnée par λ(n)=λ+nμ et noyau de transition donné par
P(n,·) = λ/(λ+nμ) δ_{n+1} + nμ/(λ+nμ) δ_{n-1}.»

The atom data is one vector `w : MmaIdx → ℝ` (`V_k`, `E_j`, `L_j`) of law `mmaLaw`
(independent exponentials). From `n` atoms: `T = min(E_0, V_0, …, V_{n-1})`,
`X_T = n ± 1`, and `mmaTheta n w` is the data seen from `T` on (residual survival times
of the atoms present at `T`, residual arrival wait, untouched future waits/lifetimes,
reindexed).

* `mma_residual_box`, `mma_reidx_law`: competing exponential clocks WITH residuals
  (memorylessness): on the event "clock `i` wins", `T ∈ B`, the residual/untouched vector is
  again independent exponential, independent of `T`, with weight `r_i/R · Exp(R)(B)`.
* `mma_one_step` / `source_mminf_atom_renewal`: renewal after `T` (lines 2144–2145):
  `P(X_T = m, T ∈ B, data after T ∈ A) = P(n,m) Exp(λ+nμ)(B) mmaLaw(A)`.
* `mmaX_before`, `mmaX_shift`: pathwise, `X_t = n` on `[0,T)` and
  `X_{T+s} = X'_s` for the process built from the data after `T`.
* `source_mminf_atom_prefix_law`: finite-dimensional law of the jump states/holding times
  of `X`: `P(X_0 = z_0) ∏ P(z_j,z_{j+1}) ∏ Exp(λ+z_jμ)(B_j)`.
* `source_mminf_atom_seq_law`, `source_mminf_atom_is_ctmc(_original)`: almost surely
  `X_t = Z_{N_t}` for all `t < T_∞`; the laws of `(Z_k, T_k)_k`, of the marked jumps
  `(Z_n, S_n)` and of the path on `[0,T_∞)` equal those of any course construction of the
  continuous-time Markov chain with rates `λ + nμ`, kernel `P` and the same initial law.
* `source_mminf_atom_zero_state`: from `X_0 = 0`, `T = A = E_0` and `X_T = 1`. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

noncomputable section
namespace ProSto.Poisson

/-- `∫_B e^{-a x} Exp(r)(dx) = r/(r+a) · Exp(r+a)(B)`. -/
theorem mma_setLIntegral_exp_expMeasure {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) {B : Set ℝ}
    (hB : MeasurableSet B) :
    ∫⁻ x in B, ENNReal.ofReal (Real.exp (-(a * x))) ∂(expMeasure r) =
      ENNReal.ofReal (r / (r + a)) * expMeasure (r + a) B := by
  have hra : 0 < r + a := by linarith
  have hm1 : Measurable (gammaPDF 1 r) := (measurable_gammaPDFReal 1 r).ennreal_ofReal
  have hm2 : Measurable (gammaPDF 1 (r + a)) := (measurable_gammaPDFReal 1 (r + a)).ennreal_ofReal
  unfold expMeasure gammaMeasure
  rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hm1 (by fun_prop) hB, withDensity_apply _ hB,
    ← lintegral_const_mul _ hm2]
  · refine setLIntegral_congr_fun hB (fun x _ => ?_)
    have h1 := exponentialPDF_eq r x
    have h2 := exponentialPDF_eq (r + a) x
    unfold exponentialPDF exponentialPDFReal at h1 h2
    simp only [Pi.mul_apply, gammaPDF]
    rw [h1, h2]
    split_ifs with hx
    · rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [show -((r + a) * x) = -(a * x) + -(r * x) by ring, Real.exp_add]
      field_simp
    · simp

/-- `Exp(r)({y > x, y - x ∈ A}) = e^{-rx} Exp(r)(A)` for `x ≥ 0` (memorylessness). -/
theorem mma_expMeasure_residual {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) {A : Set ℝ}
    (hA : MeasurableSet A) :
    expMeasure r (Ioi x ∩ {y | y - x ∈ A}) = ENNReal.ofReal (Real.exp (-r * x)) * expMeasure r A := by
  have hm := ExponentialMeasureMemoryless.expMeasure_is_memoryless r hr x hx
  have hpos : expMeasure r (Ioi x) = ENNReal.ofReal (Real.exp (-r * x)) :=
    ExponentialMeasureMemoryless.expMeasure_tail_formula r hr x hx
  have hne : expMeasure r (Ioi x) ≠ 0 := by rw [hpos]; simpa using Real.exp_pos _
  have hfin : expMeasure r (Ioi x) ≠ ∞ := by rw [hpos]; exact ENNReal.ofReal_ne_top
  have := congrArg (fun m => m A) hm
  rw [Measure.map_apply (by fun_prop) hA, ProbabilityTheory.cond_apply measurableSet_Ioi] at this
  rw [← this, ← mul_assoc, ← hpos, ENNReal.mul_inv_cancel hne hfin, one_mul]
  rfl

section Generic
variable {ι : Type*} [Countable ι] [DecidableEq ι]

/-- Competing exponential clocks with residuals, on the product space `ι → ℝ` with
independent coordinates `w j ∼ Exp(r j)`: for a finite family `F` of live clocks, the event
"clock `i` wins, `T = w i ∈ B`, and the residuals `w j - T` (`j ∈ F`) and the untouched
coordinates `w j` (`j ∉ F`) lie in given sets for `j ∈ s` (`i ∉ s`)" has probability
`r i / R · Exp(R)(B) · ∏_{j ∈ s} Exp(r j)(t j)`, `R = ∑_{j ∈ F} r j`. -/
theorem mma_residual_box (r : ι → ℝ) (hr : ∀ j, 0 < r j) (F s : Finset ι) (i : ι) (hiF : i ∈ F)
    (his : i ∉ s) {B : Set ℝ} (hB : MeasurableSet B) (t : ι → Set ℝ)
    (ht : ∀ j, MeasurableSet (t j)) :
    Measure.infinitePi (fun j => expMeasure (r j))
      {w | (∀ j ∈ F, j ≠ i → w i < w j) ∧ w i ∈ B ∧
        ∀ j ∈ s, w j - (if j ∈ F then w i else 0) ∈ t j} =
      ENNReal.ofReal (r i / ∑ j ∈ F, r j) * expMeasure (∑ j ∈ F, r j) B *
        ∏ j ∈ s, expMeasure (r j) (t j) := by
  have hP : ∀ j, IsProbabilityMeasure (expMeasure (r j)) :=
    fun j => isProbabilityMeasure_expMeasure (hr j)
  set ρ := Measure.infinitePi (fun j => expMeasure (r j))
  set K' : Finset ι := (F ∪ s).erase i
  let X : (ι → ℝ) → ℝ := fun w => w i
  let Y : (ι → ℝ) → (K' → ℝ) := fun w j => w j
  have hdisj : Disjoint ({i} : Finset ι) K' := by simp [K']
  have hI0 := (iIndepFun_infinitePi (P := fun j => expMeasure (r j)) (X := fun _ y => y)
    (fun _ => measurable_id)).indepFun_finset {i} K' hdisj (fun j => measurable_pi_apply j)
  have hind : IndepFun X Y ρ := by
    have := hI0.comp (measurable_pi_apply (⟨i, Finset.mem_singleton_self i⟩ : ({i} : Finset ι)))
      measurable_id
    exact this
  have hXm : Measurable X := measurable_pi_apply i
  have hYm : Measurable Y := measurable_pi_iff.2 fun j => measurable_pi_apply _
  have hlawX : ρ.map X = expMeasure (r i) := Measure.infinitePi_map_eval _ i
  have hlawY : ρ.map Y = Measure.pi (fun j : K' => expMeasure (r j)) :=
    Measure.infinitePi_map_restrict _
  have hprod : ρ.map (fun w => (X w, Y w)) =
      (expMeasure (r i)).prod (Measure.pi (fun j : K' => expMeasure (r j))) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hXm.aemeasurable hYm.aemeasurable).1 hind,
      hlawX, hlawY]
  let G : ℝ → K' → Set ℝ := fun x j =>
    (if (j : ι) ∈ F then Ioi x else univ) ∩
      (if (j : ι) ∈ s then {y | y - (if (j : ι) ∈ F then x else 0) ∈ t j} else univ)
  let S : Set (ℝ × (K' → ℝ)) := {p | p.1 ∈ B ∧ ∀ j : K', p.2 j ∈ G p.1 j}
  have hset : {w : ι → ℝ | (∀ j ∈ F, j ≠ i → w i < w j) ∧ w i ∈ B ∧
        ∀ j ∈ s, w j - (if j ∈ F then w i else 0) ∈ t j} = (fun w => (X w, Y w)) ⁻¹' S := by
    ext w
    simp only [mem_ofPred_eq, mem_preimage, S, G, X, Y, mem_inter_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h2, fun j => ⟨?_, ?_⟩⟩
      · split_ifs with hj
        · exact h1 j hj (Finset.ne_of_mem_erase j.2)
        · trivial
      · by_cases hj : (j : ι) ∈ s
        · simp only [hj, ite_true]; exact h3 j hj
        · simp only [hj, ite_false]; trivial
    · rintro ⟨h2, h⟩
      refine ⟨fun j hj hji => ?_, h2, fun j hj => ?_⟩
      · have hk : j ∈ K' := Finset.mem_erase.2 ⟨hji, Finset.mem_union_left _ hj⟩
        have := (h ⟨j, hk⟩).1
        simp only [hj, ite_true] at this
        exact this
      · have hji : j ≠ i := fun h => his (h ▸ hj)
        have hk : j ∈ K' := Finset.mem_erase.2 ⟨hji, Finset.mem_union_right _ hj⟩
        have := (h ⟨j, hk⟩).2
        simp only [hj, ite_true] at this
        exact this
  have hSm : MeasurableSet S := by
    change MeasurableSet ({p : ℝ × (K' → ℝ) | p.1 ∈ B} ∩ {p | ∀ j : K', p.2 j ∈ G p.1 j})
    refine (hB.preimage measurable_fst).inter ?_
    have : {p : ℝ × (K' → ℝ) | ∀ j : K', p.2 j ∈ G p.1 j} =
        ⋂ j : K', {p | p.2 j ∈ G p.1 j} := by ext p; simp
    show MeasurableSet {p : ℝ × (K' → ℝ) | ∀ j : K', p.2 j ∈ G p.1 j}
    rw [this]
    refine MeasurableSet.iInter fun j => ?_
    have hc : Measurable (fun p : ℝ × (K' → ℝ) => p.2 j) :=
      (measurable_pi_apply j).comp measurable_snd
    simp only [G, mem_inter_iff, ofPred_and]
    refine MeasurableSet.inter ?_ ?_
    · split_ifs
      · exact measurableSet_lt measurable_fst hc
      all_goals simp
    · split_ifs with h1 h2
      · exact (ht j).preimage (hc.sub measurable_fst)
      · exact (ht j).preimage (hc.sub measurable_const)
      all_goals simp
  rw [hset, ← Measure.map_apply (hXm.prodMk hYm) hSm, hprod, Measure.prod_apply hSm]
  -- the sections
  have hsec : ∀ x, 0 ≤ x → (Measure.pi (fun j : K' => expMeasure (r j))) (Prod.mk x ⁻¹' S) =
      B.indicator (fun x => ENNReal.ofReal (Real.exp (-((∑ j ∈ F, r j) - r i) * x)) *
        ∏ j ∈ s, expMeasure (r j) (t j)) x := by
    intro x hx
    by_cases hxB : x ∈ B
    · rw [indicator_of_mem hxB]
      have : Prod.mk x ⁻¹' S = univ.pi (G x) := by
        ext y; simp [S, hxB]
      rw [this, Measure.pi_pi]
      have hfac : ∀ j : K', expMeasure (r j) (G x j) =
          (if (j : ι) ∈ F then ENNReal.ofReal (Real.exp (-(r j * x))) else 1) *
            (if (j : ι) ∈ s then expMeasure (r j) (t j) else 1) := by
        intro j
        simp only [G]
        by_cases hF : (j : ι) ∈ F <;> by_cases hs : (j : ι) ∈ s <;>
          simp only [hF, hs, ite_true, ite_false, univ_inter, inter_univ, mul_one, one_mul]
        · rw [mma_expMeasure_residual (hr j) hx (ht j)]; ring_nf
        · rw [ExponentialMeasureMemoryless.expMeasure_tail_formula _ (hr j) x hx]; ring_nf
        · simp only [sub_zero]; rfl
        · exact measure_univ
      simp_rw [hfac]
      rw [Finset.prod_mul_distrib]
      rw [Finset.prod_coe_sort K' (fun j => if j ∈ F then ENNReal.ofReal (Real.exp (-(r j * x)))
          else 1),
        Finset.prod_coe_sort K' (fun j => if j ∈ s then expMeasure (r j) (t j) else 1),
        Finset.prod_ite_mem, Finset.prod_ite_mem]
      have hKF : K' ∩ F = F.erase i := by
        ext j; simp [K'] <;> tauto
      have hKs : K' ∩ s = s := by
        ext j; simp only [K', Finset.mem_inter, Finset.mem_erase, Finset.mem_union]
        constructor
        · exact fun h => h.2
        · intro h; exact ⟨⟨fun e => his (e ▸ h), Or.inr h⟩, h⟩
      rw [hKF, hKs, ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le),
        ← Real.exp_sum, ← Finset.sum_erase_add F r hiF]
      congr 2
      rw [Finset.sum_neg_distrib, ← Finset.sum_mul]; ring_nf
    · rw [indicator_of_notMem hxB]
      have : Prod.mk x ⁻¹' S = ∅ := by ext y; simp [S, hxB]
      rw [this, measure_empty]
  have hae : ∀ᵐ x ∂(expMeasure (r i)), 0 ≤ x := by
    have hm1 : Measurable (gammaPDF 1 (r i)) := (measurable_gammaPDFReal 1 (r i)).ennreal_ofReal
    unfold expMeasure gammaMeasure
    rw [ae_withDensity_iff hm1]
    refine Filter.Eventually.of_forall fun x hx => ?_
    by_contra h
    exact hx (gammaPDF_of_neg (lt_of_not_ge h))
  rw [lintegral_congr_ae (hae.mono fun x hx => hsec x hx),
    lintegral_indicator hB, lintegral_mul_const _ (by fun_prop)]
  have hR : 0 ≤ (∑ j ∈ F, r j) - r i := by
    rw [← Finset.sum_erase_add F r hiF]; simp only [add_sub_cancel_right]
    exact Finset.sum_nonneg fun j _ => (hr j).le
  have := mma_setLIntegral_exp_expMeasure (hr i) hR hB
  simp only [neg_mul] at this ⊢
  rw [this, show r i + ((∑ j ∈ F, r j) - r i) = ∑ j ∈ F, r j by ring]

/-- The same with the residual vector reindexed by an injective `σ` avoiding the winner and
preserving the rates: the law of the reindexed residual vector on the winner event, jointly
with `T ∈ B`, is `r i / R · Exp(R)(B)` times the original product law. -/
theorem mma_reidx_law (r : ι → ℝ) (hr : ∀ j, 0 < r j) (F : Finset ι) (i : ι) (hiF : i ∈ F)
    (σ : ι → ι) (hσ : Function.Injective σ) (hσi : ∀ x, σ x ≠ i) (hrσ : ∀ x, r (σ x) = r x)
    {B : Set ℝ} (hB : MeasurableSet B) {A : Set (ι → ℝ)} (hA : MeasurableSet A) :
    Measure.infinitePi (fun j => expMeasure (r j))
      {w | (∀ j ∈ F, j ≠ i → w i < w j) ∧ w i ∈ B ∧
        (fun x => w (σ x) - if σ x ∈ F then w i else 0) ∈ A} =
      ENNReal.ofReal (r i / ∑ j ∈ F, r j) * expMeasure (∑ j ∈ F, r j) B *
        Measure.infinitePi (fun j => expMeasure (r j)) A := by
  have hP : ∀ j, IsProbabilityMeasure (expMeasure (r j)) :=
    fun j => isProbabilityMeasure_expMeasure (hr j)
  set ρ := Measure.infinitePi (fun j => expMeasure (r j))
  set W : Set (ι → ℝ) := {w | (∀ j ∈ F, j ≠ i → w i < w j) ∧ w i ∈ B}
  let Φ : (ι → ℝ) → (ι → ℝ) := fun w x => w (σ x) - if σ x ∈ F then w i else 0
  have hΦ : Measurable Φ := measurable_pi_iff.2 fun x => by
    by_cases h : σ x ∈ F
    · simp only [Φ, h, ite_true]; exact (measurable_pi_apply _).sub (measurable_pi_apply _)
    · simp only [Φ, h, ite_false]; exact (measurable_pi_apply _).sub measurable_const
  have hW : MeasurableSet W := by
    change MeasurableSet ({w : ι → ℝ | ∀ j ∈ F, j ≠ i → w i < w j} ∩ {w | w i ∈ B})
    refine MeasurableSet.inter ?_ (hB.preimage (measurable_pi_apply i))
    have : {w : ι → ℝ | ∀ j ∈ F, j ≠ i → w i < w j} = ⋂ j ∈ F, {w | j ≠ i → w i < w j} := by
      ext w; simp
    show MeasurableSet {w : ι → ℝ | ∀ j ∈ F, j ≠ i → w i < w j}
    rw [this]
    refine Finset.measurableSet_biInter _ fun j _ => ?_
    by_cases h : j = i
    · simp [h]
    · simp only [h, ne_eq, not_false_eq_true, true_implies]
      exact measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
  have hRpos : 0 < ∑ j ∈ F, r j := Finset.sum_pos (fun j _ => hr j) ⟨i, hiF⟩
  have := isProbabilityMeasure_expMeasure hRpos
  set a := ENNReal.ofReal (r i / ∑ j ∈ F, r j) * expMeasure (∑ j ∈ F, r j) B
  -- boxes
  have hbox : ∀ (s' : Finset ι) (t' : ι → Set ℝ), (∀ x, MeasurableSet (t' x)) →
      ρ (W ∩ Φ ⁻¹' (s' : Set ι).pi t') = a * ∏ x ∈ s', expMeasure (r x) (t' x) := by
    intro s' t' ht'
    have : Nonempty ι := ⟨i⟩
    let t : ι → Set ℝ := fun j => t' (Function.invFun σ j)
    have hinv : ∀ x, Function.invFun σ (σ x) = x := Function.leftInverse_invFun hσ
    have hset : W ∩ Φ ⁻¹' (s' : Set ι).pi t' = {w | (∀ j ∈ F, j ≠ i → w i < w j) ∧ w i ∈ B ∧
        ∀ j ∈ s'.map ⟨σ, hσ⟩, w j - (if j ∈ F then w i else 0) ∈ t j} := by
      ext w
      simp only [W, Φ, t, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_pi, Finset.mem_coe,
        Finset.mem_map, Function.Embedding.coeFn_mk, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂, hinv]
      tauto
    have his : i ∉ s'.map ⟨σ, hσ⟩ := by
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
      exact fun x _ => hσi x
    rw [hset, mma_residual_box r hr F (s'.map ⟨σ, hσ⟩) i hiF his hB t (fun j => ht' _),
      Finset.prod_map]
    simp only [Function.Embedding.coeFn_mk, t, hinv, hrσ]
    rfl
  have hκ : (ρ.restrict W).map Φ = a • ρ := by
    by_cases ha : a = 0
    · have h0 := hbox ∅ (fun _ => univ) (fun _ => MeasurableSet.univ)
      simp only [Finset.coe_empty, Set.empty_pi, preimage_univ, inter_univ, Finset.prod_empty,
        mul_one] at h0
      rw [ha] at h0 ⊢
      rw [zero_smul, ← Measure.measure_univ_eq_zero, Measure.map_apply hΦ MeasurableSet.univ,
        preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter, h0]
    · have hat : a ≠ ∞ := by
        refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
      have : a⁻¹ • (ρ.restrict W).map Φ = ρ := by
        refine Measure.eq_infinitePi _ fun s' t' ht' => ?_
        rw [smul_apply, Measure.map_apply hΦ (MeasurableSet.pi s'.countable_toSet
          fun x _ => ht' x), Measure.restrict_apply (hΦ (MeasurableSet.pi s'.countable_toSet
          fun x _ => ht' x)), inter_comm, hbox s' t' ht', smul_eq_mul, ← mul_assoc,
          ENNReal.inv_mul_cancel ha hat, one_mul]
      calc (ρ.restrict W).map Φ = a • (a⁻¹ • (ρ.restrict W).map Φ) := by
            rw [smul_smul, ENNReal.mul_inv_cancel ha hat, one_smul]
        _ = a • ρ := by rw [this]
  have := congrArg (fun m => m A) hκ
  simp only [smul_apply, smul_eq_mul] at this
  rw [Measure.map_apply hΦ hA, Measure.restrict_apply (hΦ hA)] at this
  rw [← this]
  congr 1
  ext w; simp only [W, mem_inter_iff, mem_ofPred_eq, mem_preimage, Φ]; tauto

end Generic


/-- Indices of the atom data: `inl k` survival time `V_k` of the `k`-th present atom,
`inr (inl j)` the `j`-th arrival wait `E_j`, `inr (inr j)` the lifetime `L_j` of the
`j`-th arriving atom. -/
abbrev MmaIdx := ℕ ⊕ (ℕ ⊕ ℕ)

def mmaV (k : ℕ) : MmaIdx := Sum.inl k
def mmaE (j : ℕ) : MmaIdx := Sum.inr (Sum.inl j)
def mmaL (j : ℕ) : MmaIdx := Sum.inr (Sum.inr j)

theorem mmaV_injective : Function.Injective mmaV := fun _ _ h => Sum.inl_injective h

def mmaRate (lam mu : ℝ) : MmaIdx → ℝ := Sum.elim (fun _ => mu) (Sum.elim (fun _ => lam) (fun _ => mu))

/-- The live clocks in state `n`: the arrival wait `E_0` and the survival times `V_0..V_{n-1}`. -/
def mmaLive (n : ℕ) : Finset MmaIdx := insert (mmaE 0) ((Finset.range n).map ⟨mmaV, mmaV_injective⟩)

theorem mmaE_mem_live (n : ℕ) : mmaE 0 ∈ mmaLive n := Finset.mem_insert_self _ _

theorem mmaV_mem_live {n k : ℕ} : mmaV k ∈ mmaLive n ↔ k < n := by
  simp [mmaLive, mmaV, mmaE]

theorem mma_rate_sum_live (lam mu : ℝ) (n : ℕ) :
    ∑ j ∈ mmaLive n, mmaRate lam mu j = lam + n * mu := by
  rw [mmaLive, Finset.sum_insert (by simp [mmaV, mmaE])]
  simp [mmaRate, mmaE, mmaV]

theorem mmaLive_nonempty (n : ℕ) : (mmaLive n).Nonempty := ⟨_, mmaE_mem_live n⟩

/-- `T = min(A, V_1, …, V_n)`. -/
def mmaT (n : ℕ) (w : MmaIdx → ℝ) : ℝ := (mmaLive n).inf' (mmaLive_nonempty n) w

/-- `X_T = n + 1` on `{T = A}`, `n - 1` otherwise. -/
def mmaNext (n : ℕ) (w : MmaIdx → ℝ) : ℕ := if mmaT n w = w (mmaE 0) then n + 1 else n - 1

/-- Index of the dying atom (meaningful when a survival time realizes `T`). -/
def mmaDie (n : ℕ) (w : MmaIdx → ℝ) : ℕ := by
  classical
  exact Nat.find (⟨n, Or.inl (Nat.le_succ n)⟩ : ∃ k, n ≤ k + 1 ∨ w (mmaV k) = mmaT n w)

/-- Reindexing after an arrival: `V'_k = V_k - T` (`k < n`), `V'_n = L_0` (the new atom),
`V'_{n+1+m} = V_{n+m}`, `E'_j = E_{j+1}`, `L'_j = L_{j+1}`. -/
def mmaSigUp (n : ℕ) : MmaIdx → MmaIdx
  | Sum.inl k => if k < n then Sum.inl k else if k = n then mmaL 0 else Sum.inl (k - 1)
  | Sum.inr (Sum.inl j) => mmaE (j + 1)
  | Sum.inr (Sum.inr j) => mmaL (j + 1)

/-- Reindexing after the death of atom `i`: the other atoms keep their order,
`E'_0 = E_0 - T`. -/
def mmaSigDown (i : ℕ) : MmaIdx → MmaIdx
  | Sum.inl k => if k < i then Sum.inl k else Sum.inl (k + 1)
  | q => q

/-- New data: reindexed coordinates, live clocks replaced by their residuals. -/
def mmaReidx (σ : MmaIdx → MmaIdx) (n : ℕ) (w : MmaIdx → ℝ) : MmaIdx → ℝ :=
  fun x => w (σ x) - if σ x ∈ mmaLive n then mmaT n w else 0

/-- The data seen from the first jump time `T` on. -/
def mmaTheta (n : ℕ) (w : MmaIdx → ℝ) : MmaIdx → ℝ :=
  if mmaT n w = w (mmaE 0) then mmaReidx (mmaSigUp n) n w else mmaReidx (mmaSigDown (mmaDie n w)) n w

theorem mmaSigUp_injective (n : ℕ) : Function.Injective (mmaSigUp n) := by
  intro a b h
  rcases a with k | j | j <;> rcases b with k' | j' | j' <;>
    simp only [mmaSigUp, mmaE, mmaL] at h <;> (try split_ifs at h) <;> simp_all <;> omega

theorem mmaSigDown_injective (i : ℕ) : Function.Injective (mmaSigDown i) := by
  intro a b h
  rcases a with k | j | j <;> rcases b with k' | j' | j' <;>
    simp only [mmaSigDown] at h <;> (try split_ifs at h) <;> simp_all <;> omega

theorem mmaSigUp_ne (n : ℕ) (x : MmaIdx) : mmaSigUp n x ≠ mmaE 0 := by
  rcases x with k | j | j <;> simp only [mmaSigUp, mmaE, mmaL] <;> (try split_ifs) <;> simp

theorem mmaSigDown_ne (i : ℕ) (x : MmaIdx) : mmaSigDown i x ≠ mmaV i := by
  rcases x with k | j | j <;> simp only [mmaSigDown, mmaV] <;> (try split_ifs) <;> simp <;> omega

theorem mmaSigUp_rate (lam mu : ℝ) (n : ℕ) (x : MmaIdx) :
    mmaRate lam mu (mmaSigUp n x) = mmaRate lam mu x := by
  rcases x with k | j | j <;> simp only [mmaSigUp, mmaE, mmaL] <;> (try split_ifs) <;> rfl

theorem mmaSigDown_rate (lam mu : ℝ) (i : ℕ) (x : MmaIdx) :
    mmaRate lam mu (mmaSigDown i x) = mmaRate lam mu x := by
  rcases x with k | j | j <;> simp only [mmaSigDown] <;> (try split_ifs) <;> rfl

/-- The law of the atom data: independent `V_k ∼ Exp(μ)`, `E_j ∼ Exp(λ)`, `L_j ∼ Exp(μ)`. -/
def mmaLaw (lam mu : ℝ) : Measure (MmaIdx → ℝ) :=
  Measure.infinitePi (fun q => expMeasure (mmaRate lam mu q))

theorem mmaRate_pos {lam mu : ℝ} (hl : 0 < lam) (hm : 0 < mu) (q : MmaIdx) : 0 < mmaRate lam mu q := by
  rcases q with k | j | j <;> simp [mmaRate, hl, hm]

instance mmaLaw_prob {lam mu : ℝ} [Fact (0 < lam)] [Fact (0 < mu)] :
    IsProbabilityMeasure (mmaLaw lam mu) := by
  have : ∀ q, IsProbabilityMeasure (expMeasure (mmaRate lam mu q)) := fun q =>
    isProbabilityMeasure_expMeasure (mmaRate_pos (Fact.out) (Fact.out) q)
  unfold mmaLaw; infer_instance

theorem measurable_mmaT (n : ℕ) : Measurable (mmaT n) := by
  have e : mmaT n = (mmaLive n).inf' (mmaLive_nonempty n) (fun j (w : MmaIdx → ℝ) => w j) := by
    funext w; rw [Finset.inf'_apply]; rfl
  rw [e]
  exact Finset.inf'_induction _ _ (p := Measurable) (fun f hf g hg => hf.inf hg)
    (fun k _ => measurable_pi_apply _)

theorem measurable_mmaNext (n : ℕ) : Measurable (mmaNext n) := by
  have hs : MeasurableSet {w : MmaIdx → ℝ | mmaT n w = w (mmaE 0)} :=
    measurableSet_eq_fun (measurable_mmaT n) (measurable_pi_apply _)
  exact Measurable.ite hs measurable_const measurable_const

theorem measurable_mmaDie (n : ℕ) : Measurable (mmaDie n) := by
  classical
  refine measurable_to_countable' fun k => ?_
  have : mmaDie n ⁻¹' {k} = {w | (n ≤ k + 1 ∨ w (mmaV k) = mmaT n w) ∧
      ∀ j < k, ¬ (n ≤ j + 1 ∨ w (mmaV j) = mmaT n w)} := by
    ext w
    simp only [mem_preimage, mem_singleton_iff, mmaDie, mem_ofPred_eq]
    rw [Nat.find_eq_iff]
  rw [this]
  have hp : ∀ j, MeasurableSet {w : MmaIdx → ℝ | n ≤ j + 1 ∨ w (mmaV j) = mmaT n w} := fun j =>
    (MeasurableSet.const _).union (measurableSet_eq_fun (measurable_pi_apply _) (measurable_mmaT n))
  rw [Set.ofPred_and]
  refine (hp k).inter ?_
  have : {w : MmaIdx → ℝ | ∀ j < k, ¬ (n ≤ j + 1 ∨ w (mmaV j) = mmaT n w)} =
      ⋂ j ∈ Finset.range k, {w | n ≤ j + 1 ∨ w (mmaV j) = mmaT n w}ᶜ := by
    ext w; simp
  show MeasurableSet {w : MmaIdx → ℝ | ∀ j < k, ¬ (n ≤ j + 1 ∨ w (mmaV j) = mmaT n w)}
  rw [this]
  exact Finset.measurableSet_biInter _ fun j _ => (hp j).compl

theorem measurable_mmaReidx (σ : MmaIdx → MmaIdx) (n : ℕ) : Measurable (mmaReidx σ n) :=
  measurable_pi_iff.2 fun x => by
    unfold mmaReidx
    by_cases h : σ x ∈ mmaLive n
    · simp only [h, ite_true]; exact (measurable_pi_apply _).sub (measurable_mmaT n)
    · simp only [h, ite_false]; exact (measurable_pi_apply _).sub measurable_const

theorem measurable_mmaTheta (n : ℕ) : Measurable (mmaTheta n) := by
  have hs : MeasurableSet {w : MmaIdx → ℝ | mmaT n w = w (mmaE 0)} :=
    measurableSet_eq_fun (measurable_mmaT n) (measurable_pi_apply _)
  refine Measurable.ite hs (measurable_mmaReidx _ n) ?_
  have h : Measurable (fun p : (MmaIdx → ℝ) × ℕ => mmaReidx (mmaSigDown p.2) n p.1) :=
    measurable_from_prod_countable_left fun i => (measurable_mmaReidx (mmaSigDown i) n).comp
      measurable_id
  exact h.comp (measurable_id.prodMk (measurable_mmaDie n))

/-- Strict-winner events. -/
def mmaWin (n : ℕ) (q : MmaIdx) : Set (MmaIdx → ℝ) :=
  {w | ∀ j ∈ mmaLive n, j ≠ q → w q < w j}

theorem measurableSet_mmaWin (n : ℕ) (q : MmaIdx) : MeasurableSet (mmaWin n q) := by
  have : mmaWin n q = ⋂ j ∈ mmaLive n, {w | j ≠ q → w q < w j} := by ext w; simp [mmaWin]
  rw [this]
  refine Finset.measurableSet_biInter _ fun j _ => ?_
  by_cases h : j = q
  · simp [h]
  · simp only [h, ne_eq, not_false_eq_true, true_implies]
    exact measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)

theorem mmaT_of_win {n : ℕ} {q : MmaIdx} (hq : q ∈ mmaLive n) {w : MmaIdx → ℝ}
    (hw : w ∈ mmaWin n q) : mmaT n w = w q := by
  refine le_antisymm (Finset.inf'_le _ hq) (Finset.le_inf' _ _ fun j hj => ?_)
  by_cases h : j = q
  · rw [h]
  · exact (hw j hj h).le

theorem mma_up_facts {n : ℕ} {w : MmaIdx → ℝ} (hw : w ∈ mmaWin n (mmaE 0)) :
    mmaT n w = w (mmaE 0) ∧ mmaNext n w = n + 1 ∧ mmaTheta n w = mmaReidx (mmaSigUp n) n w := by
  have hT := mmaT_of_win (mmaE_mem_live n) hw
  exact ⟨hT, by simp [mmaNext, hT], by simp [mmaTheta, hT]⟩

theorem mma_down_facts {n i : ℕ} (hi : i < n) {w : MmaIdx → ℝ} (hw : w ∈ mmaWin n (mmaV i)) :
    mmaT n w = w (mmaV i) ∧ mmaNext n w = n - 1 ∧ mmaDie n w = i ∧
      mmaTheta n w = mmaReidx (mmaSigDown i) n w := by
  classical
  have hT := mmaT_of_win (mmaV_mem_live.2 hi) hw
  have hlt : w (mmaV i) < w (mmaE 0) := hw _ (mmaE_mem_live n) (by simp [mmaV, mmaE])
  have hne : mmaT n w ≠ w (mmaE 0) := by rw [hT]; exact hlt.ne
  have hdie : mmaDie n w = i := by
    unfold mmaDie
    rw [Nat.find_eq_iff]
    refine ⟨Or.inr hT.symm, fun j hj => ?_⟩
    rintro (h | h)
    · omega
    · have := hw (mmaV j) (mmaV_mem_live.2 (by omega)) (by simp [mmaV]; omega)
      rw [← hT, ← h] at this; exact lt_irrefl _ this
  exact ⟨hT, by simp [mmaNext, hne], hdie, by simp [mmaTheta, hne, hdie]⟩

theorem mma_ae_distinct {lam mu : ℝ} (hl : 0 < lam) (hm : 0 < mu) :
    ∀ᵐ w ∂(mmaLaw lam mu), ∀ a b : MmaIdx, a ≠ b → w a ≠ w b := by
  have hP : ∀ q, IsProbabilityMeasure (expMeasure (mmaRate lam mu q)) := fun q =>
    isProbabilityMeasure_expMeasure (mmaRate_pos hl hm q)
  have : IsProbabilityMeasure (mmaLaw lam mu) := by unfold mmaLaw; infer_instance
  have hI := iIndepFun_infinitePi (P := fun q => expMeasure (mmaRate lam mu q))
    (X := fun _ y => y) (fun _ => measurable_id)
  rw [ae_all_iff]; intro a; rw [ae_all_iff]; intro b
  by_cases hab : a = b
  · exact Filter.Eventually.of_forall fun w h => absurd hab h
  · have h0 := measure_independent_exponential_tie_zero (mmaLaw lam mu) (fun w => w a)
      (fun w => w b) (mmaRate lam mu a) (mmaRate lam mu b)
      ⟨(measurable_pi_apply a).aemeasurable, Measure.infinitePi_map_eval _ a⟩
      ⟨(measurable_pi_apply b).aemeasurable, Measure.infinitePi_map_eval _ b⟩
      (hI.indepFun hab)
    rw [ae_iff]
    refine measure_mono_null (fun w hw => ?_) h0
    simp only [mem_ofPred_eq, not_forall, not_not] at hw
    exact hw.2

theorem mma_ae_winner {lam mu : ℝ} (hl : 0 < lam) (hm : 0 < mu) (n : ℕ) :
    ∀ᵐ w ∂(mmaLaw lam mu), w ∈ mmaWin n (mmaE 0) ∨ ∃ i < n, w ∈ mmaWin n (mmaV i) := by
  filter_upwards [mma_ae_distinct hl hm] with w hw
  obtain ⟨q, hq, hmin⟩ := (mmaLive n).exists_min_image w (mmaLive_nonempty n)
  have hwin : w ∈ mmaWin n q := fun j hj hjq =>
    lt_of_le_of_ne (hmin j hj) (hw q j (Ne.symm hjq))
  simp only [mmaLive, Finset.mem_insert, Finset.mem_map, Finset.mem_range,
    Function.Embedding.coeFn_mk] at hq
  rcases hq with rfl | ⟨i, hi, rfl⟩
  · exact Or.inl hwin
  · exact Or.inr ⟨i, hi, hwin⟩

/-- One step of the atom dynamics (lines 2128–2145): from `n` atoms, with the atom data of
law `mmaLaw`, `P(X_T = m, T ∈ B, data after T ∈ A) = P(n,m) Exp(λ+nμ)(B) · mmaLaw(A)`: the
data seen from the jump time `T` on (residual survival times of the present atoms, residual
arrival wait, untouched future waits and lifetimes) is again of law `mmaLaw`, independent of
`(T, X_T)` (memorylessness of the exponential laws). -/
theorem mma_one_step {lam mu : ℝ} (hl : 0 < lam) (hm : 0 < mu) (n m : ℕ) {B : Set ℝ}
    (hB : MeasurableSet B) {A : Set (MmaIdx → ℝ)} (hA : MeasurableSet A) :
    mmaLaw lam mu {w | mmaNext n w = m ∧ mmaT n w ∈ B ∧ mmaTheta n w ∈ A} =
      immigrationDeathKernel lam mu n m * expMeasure (immigrationDeathRate lam mu n) B *
        mmaLaw lam mu A := by
  classical
  have hr := mmaRate_pos hl hm
  set ρ := mmaLaw lam mu
  set E := {w | mmaNext n w = m ∧ mmaT n w ∈ B ∧ mmaTheta n w ∈ A}
  set R := ∑ j ∈ mmaLive n, mmaRate lam mu j
  have hR : R = immigrationDeathRate lam mu n := mma_rate_sum_live lam mu n
  -- the pieces
  let EU : Set (MmaIdx → ℝ) := {w | (∀ j ∈ mmaLive n, j ≠ mmaE 0 → w (mmaE 0) < w j) ∧
    w (mmaE 0) ∈ B ∧ (fun x => w (mmaSigUp n x) - if mmaSigUp n x ∈ mmaLive n then w (mmaE 0)
      else 0) ∈ A}
  let ED : ℕ → Set (MmaIdx → ℝ) := fun i => {w | (∀ j ∈ mmaLive n, j ≠ mmaV i →
    w (mmaV i) < w j) ∧ w (mmaV i) ∈ B ∧ (fun x => w (mmaSigDown i x) -
      if mmaSigDown i x ∈ mmaLive n then w (mmaV i) else 0) ∈ A}
  have hEU : E ∩ mmaWin n (mmaE 0) = if n + 1 = m then EU else ∅ := by
    ext w
    simp only [E, EU, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, hw⟩
      obtain ⟨hT, hN, hTh⟩ := mma_up_facts hw
      rw [hN] at h1
      simp only [h1, ite_true, mem_ofPred_eq]
      rw [hT] at h2; rw [hTh] at h3
      refine ⟨hw, h2, ?_⟩
      have e : mmaReidx (mmaSigUp n) n w = fun x => w (mmaSigUp n x) -
          if mmaSigUp n x ∈ mmaLive n then w (mmaE 0) else 0 := by funext x; simp [mmaReidx, hT]
      rwa [e] at h3
    · intro h
      split_ifs at h with hnm
      · obtain ⟨hw, h2, h3⟩ := h
        obtain ⟨hT, hN, hTh⟩ := mma_up_facts hw
        refine ⟨⟨hN.trans hnm, hT ▸ h2, ?_⟩, hw⟩
        have e : mmaReidx (mmaSigUp n) n w = fun x => w (mmaSigUp n x) -
            if mmaSigUp n x ∈ mmaLive n then w (mmaE 0) else 0 := by funext x; simp [mmaReidx, hT]
        rw [hTh, e]; exact h3
      · exact absurd h (Set.notMem_empty w)
  have hED : ∀ i < n, E ∩ mmaWin n (mmaV i) = if n - 1 = m then ED i else ∅ := by
    intro i hi
    ext w
    simp only [E, ED, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, hw⟩
      obtain ⟨hT, hN, -, hTh⟩ := mma_down_facts hi hw
      rw [hN] at h1
      simp only [h1, ite_true, mem_ofPred_eq]
      rw [hT] at h2; rw [hTh] at h3
      refine ⟨hw, h2, ?_⟩
      have e : mmaReidx (mmaSigDown i) n w = fun x => w (mmaSigDown i x) -
          if mmaSigDown i x ∈ mmaLive n then w (mmaV i) else 0 := by funext x; simp [mmaReidx, hT]
      rwa [e] at h3
    · intro h
      split_ifs at h with hnm
      · obtain ⟨hw, h2, h3⟩ := h
        obtain ⟨hT, hN, -, hTh⟩ := mma_down_facts hi hw
        refine ⟨⟨hN.trans hnm, hT ▸ h2, ?_⟩, hw⟩
        have e : mmaReidx (mmaSigDown i) n w = fun x => w (mmaSigDown i x) -
            if mmaSigDown i x ∈ mmaLive n then w (mmaV i) else 0 := by funext x; simp [mmaReidx, hT]
        rw [hTh, e]; exact h3
      · exact absurd h (Set.notMem_empty w)
  have hPU : ρ EU = ENNReal.ofReal (lam / R) * expMeasure R B * ρ A := by
    have := mma_reidx_law (mmaRate lam mu) hr (mmaLive n) (mmaE 0) (mmaE_mem_live n)
      (mmaSigUp n) (mmaSigUp_injective n) (mmaSigUp_ne n) (mmaSigUp_rate lam mu n) hB hA
    exact this
  have hPD : ∀ i < n, ρ (ED i) = ENNReal.ofReal (mu / R) * expMeasure R B * ρ A := by
    intro i hi
    have := mma_reidx_law (mmaRate lam mu) hr (mmaLive n) (mmaV i) (mmaV_mem_live.2 hi)
      (mmaSigDown i) (mmaSigDown_injective i) (mmaSigDown_ne i) (mmaSigDown_rate lam mu i) hB hA
    exact this
  -- measurability of the pieces
  have hres : ∀ (σ : MmaIdx → MmaIdx) (q : MmaIdx), Measurable (fun (w : MmaIdx → ℝ) x =>
      w (σ x) - if σ x ∈ mmaLive n then w q else 0) := fun σ q =>
    measurable_pi_iff.2 fun x => by
      by_cases h : σ x ∈ mmaLive n
      · simp only [h, ite_true]; exact (measurable_pi_apply _).sub (measurable_pi_apply _)
      · simp only [h, ite_false]; exact (measurable_pi_apply _).sub measurable_const
  have hmU : MeasurableSet EU :=
    (measurableSet_mmaWin n (mmaE 0)).inter ((hB.preimage (measurable_pi_apply _)).inter
      (hA.preimage (hres (mmaSigUp n) (mmaE 0))))
  have hmD : ∀ i, MeasurableSet (ED i) := fun i =>
    (measurableSet_mmaWin n (mmaV i)).inter ((hB.preimage (measurable_pi_apply _)).inter
      (hA.preimage (hres (mmaSigDown i) (mmaV i))))
  -- decomposition along the winner
  let G : Set (MmaIdx → ℝ) := mmaWin n (mmaE 0) ∪ ⋃ i ∈ Finset.range n, mmaWin n (mmaV i)
  have hG : ρ Gᶜ = 0 := by
    have := mma_ae_winner hl hm n
    rw [ae_iff] at this
    refine measure_mono_null (fun w hw => ?_) this
    simpa [G] using hw
  have hdecomp : E ∩ G = (E ∩ mmaWin n (mmaE 0)) ∪ ⋃ i ∈ Finset.range n, E ∩ mmaWin n (mmaV i) := by
    simp only [G, inter_union_distrib_left, inter_iUnion₂]
  have hUsub : EU ⊆ mmaWin n (mmaE 0) := fun w h => h.1
  have hDsub : ∀ i, ED i ⊆ mmaWin n (mmaV i) := fun i w h => h.1
  have hdisjU : ∀ i < n, Disjoint (mmaWin n (mmaE 0)) (mmaWin n (mmaV i)) := by
    intro i hi
    refine Set.disjoint_left.2 fun w h1 h2 => ?_
    have a := h1 (mmaV i) (mmaV_mem_live.2 hi) (by simp [mmaV, mmaE])
    have b := h2 (mmaE 0) (mmaE_mem_live n) (by simp [mmaV, mmaE])
    exact lt_asymm a b
  have hdisjD : ∀ i < n, ∀ j < n, i ≠ j → Disjoint (mmaWin n (mmaV i)) (mmaWin n (mmaV j)) := by
    intro i hi j hj hij
    refine Set.disjoint_left.2 fun w h1 h2 => ?_
    have a := h1 (mmaV j) (mmaV_mem_live.2 hj) (by simp [mmaV]; omega)
    have b := h2 (mmaV i) (mmaV_mem_live.2 hi) (by simp [mmaV]; omega)
    exact lt_asymm a b
  let PU : Set (MmaIdx → ℝ) := if n + 1 = m then EU else ∅
  let PD : ℕ → Set (MmaIdx → ℝ) := fun i => if n - 1 = m then ED i else ∅
  have hPUm : MeasurableSet PU := by simp only [PU]; split_ifs; exacts [hmU, MeasurableSet.empty]
  have hPDm : ∀ i, MeasurableSet (PD i) := fun i => by
    simp only [PD]; split_ifs; exacts [hmD i, MeasurableSet.empty]
  have hPUs : PU ⊆ mmaWin n (mmaE 0) := by
    simp only [PU]; split_ifs; exacts [hUsub, empty_subset _]
  have hPDs : ∀ i, PD i ⊆ mmaWin n (mmaV i) := fun i => by
    simp only [PD]; split_ifs; exacts [hDsub i, empty_subset _]
  have hEG : E ∩ G = PU ∪ ⋃ i ∈ Finset.range n, PD i := by
    rw [hdecomp, hEU]
    congr 1
    exact iUnion₂_congr fun i hi => hED i (Finset.mem_range.1 hi)
  have hmeasE : ρ E = ρ PU + ∑ i ∈ Finset.range n, ρ (PD i) := by
    rw [← measure_inter_conull hG, hEG, measure_union _ (Finset.measurableSet_biUnion _
      fun i _ => hPDm i), measure_biUnion_finset _ (fun i _ => hPDm i)]
    · intro i hi j hj hij
      exact (hdisjD i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj) hij).mono (hPDs i) (hPDs j)
    · rw [Set.disjoint_iUnion₂_right]
      exact fun i hi => (hdisjU i (Finset.mem_range.1 hi)).mono hPUs (hPDs i)
  have hK := (source_immigrationDeath_kernel lam mu hl hm.le).2.2.1 n m
  rw [hmeasE, hK]
  have hR' : R = lam + n * mu := hR
  unfold immigrationDeathRate
  rw [← hR']
  have hsumD : ∑ i ∈ Finset.range n, ρ (PD i) =
      if n - 1 = m then (n : ℝ≥0∞) * (ENNReal.ofReal (mu / R) * expMeasure R B * ρ A) else 0 := by
    split_ifs with h
    · rw [Finset.sum_congr rfl fun i hi => (show ρ (PD i) = _ by
        simp only [PD, h, ite_true]; exact hPD i (Finset.mem_range.1 hi)), Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
    · simp [PD, h]
  rw [hsumD]
  have hPUv : ρ PU = if n + 1 = m then ENNReal.ofReal (lam / R) * expMeasure R B * ρ A else 0 := by
    simp only [PU]; split_ifs; exacts [hPU, measure_empty]
  rw [hPUv]
  have hRpos : 0 < R := by rw [hR]; unfold immigrationDeathRate; positivity
  by_cases h1 : m = n + 1
  · subst h1
    have h2 : ¬ (n - 1 = n + 1) := by omega
    have h3 : ¬ (n + 1 + 1 = n) := by omega
    simp [h2, h3]
  · have h1' : ¬ (n + 1 = m) := fun h => h1 h.symm
    simp only [h1, h1', ite_false, zero_add]
    by_cases h4 : m + 1 = n
    · have h5 : n - 1 = m := by omega
      simp only [h4, h5, ite_true]
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      congr 3
      ring
    · by_cases h5 : n - 1 = m
      · -- then `n = 0`, `m = 0`: no survival clocks
        have hn : n = 0 := by omega
        subst hn
        simp [h4]
      · simp [h4, h5]

/-- The holding time from `n` atoms has law `Exp(λ + nμ)`. -/
theorem mma_hold_law {lam mu : ℝ} (hl : 0 < lam) (hm : 0 < mu) (n : ℕ) {B : Set ℝ}
    (hB : MeasurableSet B) :
    mmaLaw lam mu {w | mmaT n w ∈ B} = expMeasure (immigrationDeathRate lam mu n) B := by
  have hP : ∀ q, IsProbabilityMeasure (expMeasure (mmaRate lam mu q)) := fun q =>
    isProbabilityMeasure_expMeasure (mmaRate_pos hl hm q)
  have hU : {w | mmaT n w ∈ B} = ⋃ m, {w | mmaNext n w = m ∧ mmaT n w ∈ B ∧ mmaTheta n w ∈ univ} := by
    ext w; simp
  rw [hU, measure_iUnion]
  · simp_rw [mma_one_step hl hm n _ hB MeasurableSet.univ]
    have : mmaLaw lam mu univ = 1 := by unfold mmaLaw; exact measure_univ
    simp only [this, mul_one]
    rw [ENNReal.tsum_mul_right, (source_immigrationDeath_kernel lam mu hl hm.le).2.1 n,
      one_mul]
  · intro i j hij
    exact Set.disjoint_left.2 fun w h1 h2 => hij (h1.1.symm.trans h2.1)
  · intro m
    exact ((measurableSet_singleton m).preimage (measurable_mmaNext n)).inter
      ((hB.preimage (measurable_mmaT n)).inter (MeasurableSet.univ.preimage (measurable_mmaTheta n)))

/-- The (state, holding time) sequence of the atom process started from `n` atoms with data `w`:
`(Z_0, T_0) = (n, T)`, then the sequence of the data seen from the first jump time. -/
def mmaSeqAux : ℕ → ℕ → (MmaIdx → ℝ) → ℕ × ℝ
  | 0, n, w => (n, mmaT n w)
  | k + 1, n, w => mmaSeqAux k (mmaNext n w) (mmaTheta n w)

def mmaSeq (n : ℕ) (w : MmaIdx → ℝ) (k : ℕ) : ℕ × ℝ := mmaSeqAux k n w

theorem measurable_mmaSeqAux (k : ℕ) : ∀ n, Measurable (mmaSeqAux k n) := by
  induction k with
  | zero => intro n; exact measurable_const.prodMk (measurable_mmaT n)
  | succ k ih =>
    intro n
    have h : Measurable (fun p : (MmaIdx → ℝ) × ℕ => mmaSeqAux k p.2 p.1) :=
      measurable_from_prod_countable_left fun m => ih m
    exact h.comp ((measurable_mmaTheta n).prodMk (measurable_mmaNext n))

theorem measurable_mmaSeq (n : ℕ) : Measurable (mmaSeq n) :=
  measurable_pi_iff.2 fun k => measurable_mmaSeqAux k n

/-- Prefix events of the (state, holding time) sequence. -/
def mmaPrefix (k n : ℕ) (z : ℕ → ℕ) (B : ℕ → Set ℝ) : Set (MmaIdx → ℝ) :=
  {w | ∀ j ≤ k, (mmaSeq n w j).1 = z j ∧ (mmaSeq n w j).2 ∈ B j}

theorem measurableSet_mmaPrefix (k n : ℕ) (z : ℕ → ℕ) (B : ℕ → Set ℝ)
    (hB : ∀ j, MeasurableSet (B j)) : MeasurableSet (mmaPrefix k n z B) := by
  have : mmaPrefix k n z B = ⋂ j ∈ Finset.range (k + 1),
      (fun w => mmaSeqAux j n w) ⁻¹' ({z j} ×ˢ B j) := by
    ext w; simp [mmaPrefix, mmaSeq, Nat.lt_succ_iff, Set.mem_prod]
  rw [this]
  exact Finset.measurableSet_biInter _ fun j _ =>
    ((measurableSet_singleton _).prod (hB j)).preimage (measurable_mmaSeqAux j n)

/-- Prefix law of the atom dynamics:
`P(Z_j = z_j, T_j ∈ B_j, j ≤ k) = 1_{n = z_0} ∏_{j<k} P(z_j,z_{j+1}) ∏_{j≤k} Exp(λ+z_jμ)(B_j)`. -/
theorem mma_prefix_law {lam mu : ℝ} (hl : 0 < lam) (hm : 0 < mu) (k : ℕ) :
    ∀ (n : ℕ) (z : ℕ → ℕ) (B : ℕ → Set ℝ), (∀ j, MeasurableSet (B j)) →
      mmaLaw lam mu (mmaPrefix k n z B) = (if n = z 0 then 1 else 0) *
        ((∏ j ∈ Finset.range k, immigrationDeathKernel lam mu (z j) (z (j + 1))) *
          ∏ j ∈ Finset.range (k + 1), expMeasure (immigrationDeathRate lam mu (z j)) (B j)) := by
  induction k with
  | zero =>
    intro n z B hB
    have : mmaPrefix 0 n z B = {w | n = z 0 ∧ mmaT n w ∈ B 0} := by
      ext w; simp [mmaPrefix, mmaSeq, mmaSeqAux]
    rw [this]
    by_cases h : n = z 0
    · subst h; simp [mma_hold_law hl hm _ (hB 0)]
    · simp [h]
  | succ k ih =>
    intro n z B hB
    have hset : mmaPrefix (k + 1) n z B = if n = z 0 then {w | mmaNext n w = z 1 ∧
        mmaT n w ∈ B 0 ∧ mmaTheta n w ∈ mmaPrefix k (z 1) (fun j => z (j + 1))
          (fun j => B (j + 1))} else ∅ := by
      ext w
      split_ifs with h
      · simp only [mmaPrefix, mmaSeq, mem_ofPred_eq]
        constructor
        · intro H
          have h1 := H 1 (by omega)
          simp only [mmaSeqAux] at h1
          refine ⟨h1.1, (H 0 (by omega)).2, fun j hj => ?_⟩
          have := H (j + 1) (by omega)
          simp only [mmaSeqAux] at this
          rw [← h1.1]; exact this
        · rintro ⟨h1, h2, H⟩ j hj
          rcases j with _ | j
          · exact ⟨h.symm ▸ rfl, h2⟩
          · simp only [mmaSeqAux]
            rw [h1]; exact H j (by omega)
      · simp only [mmaPrefix, mmaSeq, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall]
        exact ⟨0, by omega, fun h' => h (by simpa [mmaSeqAux] using h'.1)⟩
    rw [hset]
    split_ifs with h
    · rw [mma_one_step hl hm n (z 1) (hB 0) (measurableSet_mmaPrefix k _ _ _ fun j => hB _),
        ih (z 1) (fun j => z (j + 1)) (fun j => B (j + 1)) (fun j => hB _),
        Finset.prod_range_succ' (fun j => immigrationDeathKernel lam mu (z j) (z (j + 1))) k,
        Finset.prod_range_succ' (fun j => expMeasure (immigrationDeathRate lam mu (z j)) (B j))
          (k + 1)]
      simp only [ite_true, one_mul, h]
      ring
    · simp

/-! ### Pathwise: the atom count seen from the first jump time -/

/-- Arrival time of the `j`-th new atom: `E_0 + ⋯ + E_j`. -/
def mmaArr (w : MmaIdx → ℝ) (j : ℕ) : ℝ := ∑ i ∈ Finset.range (j + 1), w (mmaE i)

/-- The number of atoms present at time `t` (lines 2123–2127) for `n` initial atoms and data `w`. -/
def mmaX (n : ℕ) (w : MmaIdx → ℝ) (t : ℝ) : ℕ :=
  ((Finset.range n).filter (fun k => t < w (mmaV k))).card +
    Set.ncard {j : ℕ | mmaArr w j ≤ t ∧ t < mmaArr w j + w (mmaL j)}

/-- Good data: positive coordinates, pairwise distinct, arrivals unbounded. -/
def mmaGood : Set (MmaIdx → ℝ) :=
  {w | (∀ q, 0 < w q) ∧ (∀ a b, a ≠ b → w a ≠ w b) ∧ ∀ x : ℝ, ∃ j, x < mmaArr w j}

theorem mma_winner_of_distinct {n : ℕ} {w : MmaIdx → ℝ} (hw : ∀ a b, a ≠ b → w a ≠ w b) :
    w ∈ mmaWin n (mmaE 0) ∨ ∃ i < n, w ∈ mmaWin n (mmaV i) := by
  obtain ⟨q, hq, hmin⟩ := (mmaLive n).exists_min_image w (mmaLive_nonempty n)
  have hwin : w ∈ mmaWin n q := fun j hj hjq =>
    lt_of_le_of_ne (hmin j hj) (hw q j (Ne.symm hjq))
  simp only [mmaLive, Finset.mem_insert, Finset.mem_map, Finset.mem_range,
    Function.Embedding.coeFn_mk] at hq
  rcases hq with rfl | ⟨i, hi, rfl⟩
  · exact Or.inl hwin
  · exact Or.inr ⟨i, hi, hwin⟩

theorem mmaT_pos {n : ℕ} {w : MmaIdx → ℝ} (hw : ∀ q, 0 < w q) : 0 < mmaT n w :=
  (Finset.lt_inf'_iff _).2 fun q _ => hw q

theorem mmaArr_ge {w : MmaIdx → ℝ} (hw : ∀ q, 0 < w q) (j : ℕ) : w (mmaE 0) ≤ mmaArr w j := by
  unfold mmaArr
  rw [Finset.sum_range_succ']
  have : 0 ≤ ∑ i ∈ Finset.range j, w (mmaE (i + 1)) := Finset.sum_nonneg fun i _ => (hw _).le
  linarith

theorem mmaArr_finite {w : MmaIdx → ℝ} (hw : ∀ q, 0 < w q) (hu : ∀ x : ℝ, ∃ j, x < mmaArr w j)
    (t : ℝ) (p : ℕ → Prop) : {j : ℕ | mmaArr w j ≤ t ∧ p j}.Finite := by
  obtain ⟨N, hN⟩ := hu t
  have hmono : Monotone (mmaArr w) := by
    refine monotone_nat_of_le_succ fun j => ?_
    unfold mmaArr; rw [Finset.sum_range_succ _ (j + 1)]; linarith [hw (mmaE (j + 1))]
  refine (Set.finite_lt_nat N).subset fun j hj => ?_
  by_contra h
  simp only [mem_ofPred_eq, not_lt] at h
  linarith [hmono h, hj.1]

/-- Before the first jump time the count is `n`. -/
theorem mmaX_before {n : ℕ} {w : MmaIdx → ℝ} (hw : ∀ q, 0 < w q) {t : ℝ}
    (ht : t < mmaT n w) : mmaX n w t = n := by
  unfold mmaX
  have h1 : (Finset.range n).filter (fun k => t < w (mmaV k)) = Finset.range n :=
    Finset.filter_true_of_mem fun k hk =>
      ht.trans_le (Finset.inf'_le _ (mmaV_mem_live.2 (Finset.mem_range.1 hk)))
  have h2 : {j : ℕ | mmaArr w j ≤ t ∧ t < mmaArr w j + w (mmaL j)} = ∅ := by
    ext j
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro h
    have := mmaArr_ge hw j
    have := Finset.inf'_le w (mmaE_mem_live n)
    exfalso; unfold mmaT at ht; linarith
  rw [h1, h2, Finset.card_range, Set.ncard_empty, add_zero]

theorem mmaReidx_apply (σ : MmaIdx → MmaIdx) (n : ℕ) (w : MmaIdx → ℝ) (x : MmaIdx) :
    mmaReidx σ n w x = w (σ x) - if σ x ∈ mmaLive n then mmaT n w else 0 := rfl

theorem mmaE_succ_not_live (n j : ℕ) : mmaE (j + 1) ∉ mmaLive n := by
  simp [mmaLive, mmaE, mmaV]

theorem mmaL_not_live (n j : ℕ) : mmaL j ∉ mmaLive n := by
  simp [mmaLive, mmaE, mmaV, mmaL]

/-- After an arrival at `T = A`, the count from `T` on is the count of the new data. -/
theorem mmaX_shift_up {n : ℕ} {w : MmaIdx → ℝ} (hw : w ∈ mmaGood)
    (hwin : w ∈ mmaWin n (mmaE 0)) {s : ℝ} (hs : 0 ≤ s) :
    mmaX n w (mmaT n w + s) = mmaX (mmaNext n w) (mmaTheta n w) s := by
  obtain ⟨hT, hN, hTh⟩ := mma_up_facts hwin
  rw [hN, hTh, hT]
  set a := w (mmaE 0)
  set w' := mmaReidx (mmaSigUp n) n w
  have hV : ∀ k < n, w' (mmaV k) = w (mmaV k) - a := fun k hk => by
    have hσ : mmaSigUp n (mmaV k) = mmaV k := by simp [mmaSigUp, mmaV, hk]
    rw [show w' (mmaV k) = _ from mmaReidx_apply _ _ _ _, hσ, ite_eq_left (mmaV_mem_live.2 hk), hT]
  have hVn : w' (mmaV n) = w (mmaL 0) := by
    have hσ : mmaSigUp n (mmaV n) = mmaL 0 := by simp [mmaSigUp, mmaV]
    rw [show w' (mmaV n) = _ from mmaReidx_apply _ _ _ _, hσ, ite_eq_right (mmaL_not_live n 0), sub_zero]
  have hVgt : ∀ k, n < k → w' (mmaV k) = w (mmaV (k - 1)) := fun k hk => by
    have hσ : mmaSigUp n (mmaV k) = mmaV (k - 1) := by
      simp [mmaSigUp, mmaV, show ¬ k < n by omega, show k ≠ n by omega]
    rw [show w' (mmaV k) = _ from mmaReidx_apply _ _ _ _, hσ,
      ite_eq_right (by rw [mmaV_mem_live]; omega), sub_zero]
  have hE : ∀ j, w' (mmaE j) = w (mmaE (j + 1)) := fun j => by
    simp only [w', mmaReidx_apply]
    show w (mmaE (j + 1)) - (if mmaE (j + 1) ∈ mmaLive n then mmaT n w else 0) = _
    rw [ite_eq_right (mmaE_succ_not_live n j), sub_zero]
  have hL : ∀ j, w' (mmaL j) = w (mmaL (j + 1)) := fun j => by
    simp only [w', mmaReidx_apply]
    show w (mmaL (j + 1)) - (if mmaL (j + 1) ∈ mmaLive n then mmaT n w else 0) = _
    rw [ite_eq_right (mmaL_not_live n _), sub_zero]
  have hArr : ∀ j, mmaArr w (j + 1) = a + mmaArr w' j := fun j => by
    unfold mmaArr
    rw [Finset.sum_range_succ', add_comm]
    simp only [hE]
    rfl
  unfold mmaX
  -- initial atoms
  have hF : ((Finset.range (n + 1)).filter (fun k => s < w' (mmaV k))).card =
      ((Finset.range n).filter (fun k => a + s < w (mmaV k))).card +
        (if s < w (mmaL 0) then 1 else 0) := by
    rw [Finset.range_add_one, Finset.filter_insert, hVn]
    have hcongr : (Finset.range n).filter (fun k => s < w' (mmaV k)) =
        (Finset.range n).filter (fun k => a + s < w (mmaV k)) :=
      Finset.filter_congr fun k hk => by
        rw [hV k (Finset.mem_range.1 hk)]; constructor <;> intro h <;> linarith
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp), hcongr]
    · rw [hcongr, add_zero]
  -- immigrants
  set S' := {j : ℕ | mmaArr w' j ≤ s ∧ s < mmaArr w' j + w' (mmaL j)}
  have hS : {j : ℕ | mmaArr w j ≤ a + s ∧ a + s < mmaArr w j + w (mmaL j)} =
      (if s < w (mmaL 0) then {0} else ∅) ∪ Nat.succ '' S' := by
    ext j
    rcases j with _ | j
    · have h0 : mmaArr w 0 = a := by simp [mmaArr, a]
      simp only [mem_ofPred_eq, h0, mem_union, mem_image, Nat.succ_ne_zero, and_false,
        exists_false, or_false]
      split_ifs with h
      · simp only [mem_singleton_iff, iff_true]; constructor <;> linarith
      · simp only [mem_empty_iff_false, iff_false, not_and, not_lt]; intro; linarith
    · simp only [mem_ofPred_eq, hArr, mem_union, mem_image, Nat.succ_eq_add_one,
        Nat.add_right_cancel_iff, exists_eq_right, S', hL]
      have : (j + 1) ∉ (if s < w (mmaL 0) then ({0} : Set ℕ) else ∅) := by split_ifs <;> simp
      simp only [this, false_or]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hS'fin : S'.Finite := by
    have hw'pos : ∀ q, 0 < w' q := by
      intro q
      rcases q with k | j | j
      · by_cases hk : k < n
        · rw [show (Sum.inl k : MmaIdx) = mmaV k from rfl, hV k hk]
          have := hwin (mmaV k) (mmaV_mem_live.2 hk) (by simp [mmaV, mmaE]); linarith
        · rcases Nat.lt_or_ge n k with h | h
          · rw [show (Sum.inl k : MmaIdx) = mmaV k from rfl, hVgt k h]; exact hw.1 _
          · obtain rfl : k = n := by omega
            rw [show (Sum.inl k : MmaIdx) = mmaV k from rfl, hVn]; exact hw.1 _
      · rw [show (Sum.inr (Sum.inl j) : MmaIdx) = mmaE j from rfl, hE]; exact hw.1 _
      · rw [show (Sum.inr (Sum.inr j) : MmaIdx) = mmaL j from rfl, hL]; exact hw.1 _
    refine mmaArr_finite hw'pos (fun x => ?_) s _
    obtain ⟨j, hj⟩ := hw.2.2 (x + a)
    refine ⟨j, ?_⟩
    rcases j with _ | j
    · have := mmaArr_ge hw'pos 0
      have h0 : mmaArr w 0 = a := by simp [mmaArr, a]
      rw [h0] at hj
      have := hw'pos (mmaE 0); linarith
    · rw [hArr] at hj
      have : mmaArr w' j ≤ mmaArr w' (j + 1) := by
        unfold mmaArr; rw [Finset.sum_range_succ _ (j + 1)]; linarith [hw'pos (mmaE (j + 1))]
      linarith
  rw [hS, hF]
  split_ifs with h
  · rw [Set.ncard_union_eq (by simp) (Set.finite_singleton 0) (hS'fin.image _),
      Set.ncard_singleton, Set.ncard_image_of_injective _ Nat.succ_injective]
    ring
  · rw [Set.empty_union, Set.ncard_image_of_injective _ Nat.succ_injective]
    ring

/-- After the death of atom `i` at `T = V_i`, the count from `T` on is the count of the new data. -/
theorem mmaX_shift_down {n i : ℕ} (hi : i < n) {w : MmaIdx → ℝ} (hw : w ∈ mmaGood)
    (hwin : w ∈ mmaWin n (mmaV i)) {s : ℝ} (hs : 0 ≤ s) :
    mmaX n w (mmaT n w + s) = mmaX (mmaNext n w) (mmaTheta n w) s := by
  obtain ⟨hT, hN, -, hTh⟩ := mma_down_facts hi hwin
  rw [hN, hTh, hT]
  set a := w (mmaV i)
  set w' := mmaReidx (mmaSigDown i) n w
  have hVlt : ∀ k < i, w' (mmaV k) = w (mmaV k) - a := fun k hk => by
    have hσ : mmaSigDown i (mmaV k) = mmaV k := by simp [mmaSigDown, mmaV, hk]
    rw [show w' (mmaV k) = _ from mmaReidx_apply _ _ _ _, hσ,
      ite_eq_left (mmaV_mem_live.2 (by omega)), hT]
  have hVge : ∀ k, i ≤ k → k + 1 < n → w' (mmaV k) = w (mmaV (k + 1)) - a := fun k hk hk' => by
    have hσ : mmaSigDown i (mmaV k) = mmaV (k + 1) := by
      simp [mmaSigDown, mmaV, show ¬ k < i by omega]
    rw [show w' (mmaV k) = _ from mmaReidx_apply _ _ _ _, hσ, ite_eq_left (mmaV_mem_live.2 hk'), hT]
  have hE0 : w' (mmaE 0) = w (mmaE 0) - a := by
    rw [show w' (mmaE 0) = _ from mmaReidx_apply _ _ _ _]
    show w (mmaE 0) - (if mmaE 0 ∈ mmaLive n then mmaT n w else 0) = _
    rw [ite_eq_left (mmaE_mem_live n), hT]
  have hE : ∀ j, w' (mmaE (j + 1)) = w (mmaE (j + 1)) := fun j => by
    rw [show w' (mmaE (j + 1)) = _ from mmaReidx_apply _ _ _ _]
    show w (mmaE (j + 1)) - (if mmaE (j + 1) ∈ mmaLive n then mmaT n w else 0) = _
    rw [ite_eq_right (mmaE_succ_not_live n j), sub_zero]
  have hL : ∀ j, w' (mmaL j) = w (mmaL j) := fun j => by
    rw [show w' (mmaL j) = _ from mmaReidx_apply _ _ _ _]
    show w (mmaL j) - (if mmaL j ∈ mmaLive n then mmaT n w else 0) = _
    rw [ite_eq_right (mmaL_not_live n j), sub_zero]
  have hArr : ∀ j, mmaArr w' j = mmaArr w j - a := fun j => by
    unfold mmaArr
    rw [Finset.sum_range_succ', Finset.sum_range_succ' (fun i => w (mmaE i)), hE0]
    simp only [hE]; ring
  unfold mmaX
  have hF : ((Finset.range (n - 1)).filter (fun k => s < w' (mmaV k))).card =
      ((Finset.range n).filter (fun k => a + s < w (mmaV k))).card := by
    refine Finset.card_bij (fun k _ => if k < i then k else k + 1) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
      split_ifs with h
      · rw [hVlt k h] at hk; exact ⟨by omega, by linarith [hk.2]⟩
      · rw [hVge k (by omega) (by omega)] at hk; exact ⟨by omega, by linarith [hk.2]⟩
    · intro k1 _ k2 _ h
      split_ifs at h <;> omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      have hki : k ≠ i := by
        rintro rfl; linarith [hk.2]
      rcases Nat.lt_or_gt_of_ne hki with h | h
      · refine ⟨k, ?_, by simp [h]⟩
        simp only [Finset.mem_filter, Finset.mem_range]
        rw [hVlt k h]; exact ⟨by omega, by linarith [hk.2]⟩
      · refine ⟨k - 1, ?_, by simp [show ¬ k - 1 < i by omega]; omega⟩
        simp only [Finset.mem_filter, Finset.mem_range]
        rw [hVge (k - 1) (by omega) (by omega), show k - 1 + 1 = k by omega]
        exact ⟨by omega, by linarith [hk.2]⟩
  have hS : {j : ℕ | mmaArr w j ≤ a + s ∧ a + s < mmaArr w j + w (mmaL j)} =
      {j : ℕ | mmaArr w' j ≤ s ∧ s < mmaArr w' j + w' (mmaL j)} := by
    ext j
    simp only [mem_ofPred_eq, hArr, hL]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hF, hS]

/-- The shift identity in both cases. -/
theorem mmaX_shift {n : ℕ} {w : MmaIdx → ℝ} (hw : w ∈ mmaGood) {s : ℝ} (hs : 0 ≤ s) :
    mmaX n w (mmaT n w + s) = mmaX (mmaNext n w) (mmaTheta n w) s := by
  rcases mma_winner_of_distinct (n := n) hw.2.1 with h | ⟨i, hi, h⟩
  · exact mmaX_shift_up hw h hs
  · exact mmaX_shift_down hi hw h hs

/-! ### Iterating the renewal -/

/-- State and data after `k` jumps. -/
def mmaIter : ℕ → ℕ → (MmaIdx → ℝ) → ℕ × (MmaIdx → ℝ)
  | 0, n, w => (n, w)
  | k + 1, n, w => mmaIter k (mmaNext n w) (mmaTheta n w)

theorem mmaSeqAux_eq_iter (k : ℕ) : ∀ n w, mmaSeqAux k n w =
    ((mmaIter k n w).1, mmaT (mmaIter k n w).1 (mmaIter k n w).2) := by
  induction k with
  | zero => intro n w; rfl
  | succ k ih => intro n w; exact ih _ _

theorem measurable_mmaIter (k : ℕ) : ∀ n, Measurable (mmaIter k n) := by
  induction k with
  | zero => intro n; exact measurable_const.prodMk measurable_id
  | succ k ih =>
    intro n
    have h : Measurable (fun p : (MmaIdx → ℝ) × ℕ => mmaIter k p.2 p.1) :=
      measurable_from_prod_countable_left fun m => ih m
    exact h.comp ((measurable_mmaTheta n).prodMk (measurable_mmaNext n))

/-- Null sets of data stay null after any number of renewals. -/
theorem mma_iter_null {lam mu : ℝ} (hl : 0 < lam) (hm : 0 < mu) (k : ℕ) :
    ∀ (n : ℕ) {A : Set (MmaIdx → ℝ)}, MeasurableSet A → mmaLaw lam mu A = 0 →
      mmaLaw lam mu {w | (mmaIter k n w).2 ∈ A} = 0 := by
  induction k with
  | zero => intro n A _ h; exact h
  | succ k ih =>
    intro n A hA h0
    have hU : {w | (mmaIter (k + 1) n w).2 ∈ A} = ⋃ m, {w | mmaNext n w = m ∧ mmaT n w ∈ univ ∧
        mmaTheta n w ∈ {w' | (mmaIter k m w').2 ∈ A}} := by
      ext w; simp [mmaIter]
    rw [hU]
    refine measure_iUnion_null fun m => ?_
    rw [mma_one_step hl hm n m MeasurableSet.univ (A := {w' | (mmaIter k m w').2 ∈ A})
      (hA.preimage (measurable_snd.comp (measurable_mmaIter k m))), ih m hA h0, mul_zero]

theorem mma_good_ae {lam mu : ℝ} (hl : 0 < lam) (hm : 0 < mu) :
    mmaLaw lam mu mmaGoodᶜ = 0 := by
  have hP : ∀ q, IsProbabilityMeasure (expMeasure (mmaRate lam mu q)) := fun q =>
    isProbabilityMeasure_expMeasure (mmaRate_pos hl hm q)
  have : IsProbabilityMeasure (mmaLaw lam mu) := by unfold mmaLaw; infer_instance
  have hlaw : ∀ q, HasLaw (fun w : MmaIdx → ℝ => w q) (expMeasure (mmaRate lam mu q))
      (mmaLaw lam mu) := fun q =>
    ⟨(measurable_pi_apply q).aemeasurable, Measure.infinitePi_map_eval _ q⟩
  have hpos : ∀ᵐ w ∂(mmaLaw lam mu), ∀ q, 0 < w q := by
    rw [ae_all_iff]; intro q
    have := sourcePoisson_wait_positive_ae (mmaLaw lam mu) (fun _ w => w q) (mmaRate lam mu q)
      (mmaRate_pos hl hm q) (fun _ => hlaw q)
    filter_upwards [this] with w hw using hw 0
  have hI := iIndepFun_infinitePi (P := fun q => expMeasure (mmaRate lam mu q))
    (X := fun _ y => y) (fun _ => measurable_id)
  have hEind : iIndepFun (fun j (w : MmaIdx → ℝ) => w (mmaE j)) (mmaLaw lam mu) :=
    hI.precomp (g := mmaE) (fun a b h => by simpa [mmaE] using h)
  have hgood := sourcePoisson_clock_good_ae (mmaLaw lam mu) (fun j w => w (mmaE j)) lam hl
    (fun j => hlaw (mmaE j)) hEind
  have hall : ∀ᵐ w ∂(mmaLaw lam mu), w ∈ mmaGood := by
    filter_upwards [hpos, mma_ae_distinct hl hm, hgood] with w h1 h2 h3
    refine ⟨h1, h2, fun x => ?_⟩
    obtain ⟨m, hmx⟩ := h3.2 x
    refine ⟨m, hmx.trans_le ?_⟩
    unfold mmaArr sourcePoissonArrival
    rw [Finset.sum_range_succ]; linarith [h1 (mmaE m)]
  rw [ae_iff] at hall
  exact hall

theorem mma_good_iter_ae {lam mu : ℝ} (hl : 0 < lam) (hm : 0 < mu) (n : ℕ) :
    ∀ᵐ w ∂(mmaLaw lam mu), ∀ k, (mmaIter k n w).2 ∈ mmaGood := by
  rw [ae_all_iff]; intro k
  set N := toMeasurable (mmaLaw lam mu) mmaGoodᶜ
  have hN : mmaLaw lam mu N = 0 := by rw [measure_toMeasurable]; exact mma_good_ae hl hm
  have := mma_iter_null hl hm k n (measurableSet_toMeasurable _ _) hN
  rw [ae_iff]
  refine measure_mono_null (fun w hw => ?_) this
  exact subset_toMeasurable (mmaLaw lam mu) mmaGoodᶜ hw

/-! ### The count is the path of the (state, holding time) sequence -/

theorem mmaSeq_hold_pos {n : ℕ} {w : MmaIdx → ℝ} (hg : ∀ k, (mmaIter k n w).2 ∈ mmaGood) (j : ℕ) :
    0 < (mmaSeq n w j).2 := by
  rw [mmaSeq, mmaSeqAux_eq_iter]; exact mmaT_pos (hg j).1

theorem mmaX_eq_seq_bracket (K : ℕ) : ∀ (n : ℕ) (w : MmaIdx → ℝ),
    (∀ k, (mmaIter k n w).2 ∈ mmaGood) → ∀ t : ℝ,
      sourcePoissonArrival (fun j => (mmaSeq n w j).2) K ≤ t →
      t < sourcePoissonArrival (fun j => (mmaSeq n w j).2) (K + 1) →
      mmaX n w t = (mmaSeq n w K).1 := by
  induction K with
  | zero =>
    intro n w hg t _ h2
    have h2' : t < mmaT n w := by simpa [sourcePoissonArrival, mmaSeq, mmaSeqAux] using h2
    exact mmaX_before (hg 0).1 h2'
  | succ K ih =>
    intro n w hg t h1 h2
    have hg' : ∀ k, (mmaIter k (mmaNext n w) (mmaTheta n w)).2 ∈ mmaGood := fun k => hg (k + 1)
    have hrec : ∀ m, sourcePoissonArrival (fun j => (mmaSeq n w j).2) (m + 1) =
        mmaT n w + sourcePoissonArrival (fun j => (mmaSeq (mmaNext n w) (mmaTheta n w) j).2) m := by
      intro m
      unfold sourcePoissonArrival
      rw [Finset.sum_range_succ', add_comm]
      rfl
    rw [hrec] at h1 h2
    have hnn : 0 ≤ sourcePoissonArrival (fun j => (mmaSeq (mmaNext n w) (mmaTheta n w) j).2) K :=
      Finset.sum_nonneg fun j _ => (mmaSeq_hold_pos hg' j).le
    have hs : 0 ≤ t - mmaT n w := by linarith
    have hg0 : w ∈ mmaGood := hg 0
    have := mmaX_shift (n := n) hg0 hs
    rw [add_sub_cancel] at this
    rw [this]
    exact ih _ _ hg' _ (by linarith) (by linarith)

/-- Pathwise identification below the explosion time: for data whose renewals are all good,
the atom count `X_t` is `Z_{N_t}`, `N_t = #{n ≥ 1 : T_0 + ⋯ + T_{n-1} ≤ t}`, for every
`t < T_∞ = ∑ T_k`. -/
theorem mmaX_eq_path {n : ℕ} {w : MmaIdx → ℝ} (hg : ∀ k, (mmaIter k n w).2 ∈ mmaGood)
    (t : ℝ≥0) (ht : (t : ℝ≥0∞) < mmcSeqExplosion (mmaSeq n w)) :
    mmaX n w t = mmcSeqPath (mmaSeq n w) t := by
  have hp := mmaSeq_hold_pos hg
  obtain ⟨m, hm⟩ := lt_iSup_iff.1 ht
  have hK : (t : ℝ) < sourcePoissonArrival (fun j => (mmaSeq n w j).2) (m + 1) := by
    change (t : ℝ≥0∞) < ∑ k ∈ Finset.range (m + 1), ENNReal.ofReal (mmaSeq n w k).2 at hm
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => (hp k).le), ← ENNReal.ofReal_coe_nnreal] at hm
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg t.2).1 hm
  have hb := (sourcePoissonCount_eq_iff_bracket_of_lt _ hp t t.2 _ hK _).1 rfl
  exact mmaX_eq_seq_bracket _ n w hg t hb.1 hb.2

/-! ### The actual atom model -/

namespace SourceMMInfModel
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {lam mu : ℝ}

/-- All atom data of the model as one vector indexed by `MmaIdx`. -/
def atomData (M : SourceMMInfModel P lam mu) (ω : Ω) : MmaIdx → ℝ :=
  Sum.elim (fun k => M.V k ω) (Sum.elim (fun j => M.E j ω) (fun j => M.L j ω))

theorem measurable_atomData (M : SourceMMInfModel P lam mu) : Measurable M.atomData := by
  refine measurable_pi_iff.2 fun q => ?_
  rcases q with k | j | j
  · exact M.measurable_V k
  · exact M.measurable_E j
  · exact M.measurable_L j

/-- Box probabilities of the data jointly with `N0`. -/
theorem atomData_box [IsProbabilityMeasure P] (M : SourceMMInfModel P lam mu) (n : ℕ)
    (s : Finset MmaIdx) (t : MmaIdx → Set ℝ) (ht : ∀ q, MeasurableSet (t q)) :
    P ({ω | M.N0 ω = n} ∩ M.atomData ⁻¹' (s : Set MmaIdx).pi t) =
      P {ω | M.N0 ω = n} * ∏ q ∈ s, expMeasure (mmaRate lam mu q) (t q) := by
  set sV := s.toLeft
  set sE := s.toRight.toLeft
  set sL := s.toRight.toRight
  let SV : Set (ℕ → ℝ) := {v | ∀ k ∈ sV, v k ∈ t (Sum.inl k)}
  let SE : Set (ℕ → ℝ) := {e | ∀ j ∈ sE, e j ∈ t (Sum.inr (Sum.inl j))}
  let SL : Set (ℕ → ℝ) := {l | ∀ j ∈ sL, l j ∈ t (Sum.inr (Sum.inr j))}
  have hSV : MeasurableSet SV := by
    have : SV = ⋂ k ∈ sV, (fun v : ℕ → ℝ => v k) ⁻¹' t (Sum.inl k) := by ext; simp [SV]
    rw [this]; exact Finset.measurableSet_biInter _ fun k _ => (ht _).preimage (measurable_pi_apply k)
  have hSE : MeasurableSet SE := by
    have : SE = ⋂ k ∈ sE, (fun v : ℕ → ℝ => v k) ⁻¹' t (Sum.inr (Sum.inl k)) := by ext; simp [SE]
    rw [this]; exact Finset.measurableSet_biInter _ fun k _ => (ht _).preimage (measurable_pi_apply k)
  have hSL : MeasurableSet SL := by
    have : SL = ⋂ k ∈ sL, (fun v : ℕ → ℝ => v k) ⁻¹' t (Sum.inr (Sum.inr k)) := by ext; simp [SL]
    rw [this]; exact Finset.measurableSet_biInter _ fun k _ => (ht _).preimage (measurable_pi_apply k)
  let fV : Ω → ℕ → ℝ := fun ω k => M.V k ω
  let fE : Ω → ℕ → ℝ := fun ω k => M.E k ω
  let fL : Ω → ℕ → ℝ := fun ω k => M.L k ω
  have hset : {ω | M.N0 ω = n} ∩ M.atomData ⁻¹' (s : Set MmaIdx).pi t =
      ((fun ω => (M.N0 ω, fV ω)) ⁻¹' ({n} ×ˢ SV)) ∩
        ((fun ω => (fE ω, fL ω)) ⁻¹' (SE ×ˢ SL)) := by
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_pi, Finset.mem_coe, mem_prod,
      mem_singleton_iff, SV, SE, SL, sV, sE, sL, Finset.mem_toLeft, Finset.mem_toRight, fV, fE, fL]
    constructor
    · rintro ⟨h0, h⟩
      exact ⟨⟨h0, fun k hk => h _ hk⟩, fun j hj => h _ hj, fun j hj => h _ hj⟩
    · rintro ⟨⟨h0, hV⟩, hE, hL⟩
      refine ⟨h0, fun q hq => ?_⟩
      rcases q with k | j | j
      · exact hV k hq
      · exact hE j hq
      · exact hL j hq
  have hfV : Measurable fV := measurable_pi_iff.2 M.measurable_V
  have hfE : Measurable fE := measurable_pi_iff.2 M.measurable_E
  have hfL : Measurable fL := measurable_pi_iff.2 M.measurable_L
  rw [hset, M.indep_initial_new.measure_inter_preimage_eq_mul _ _
    ((measurableSet_singleton n).prod hSV) (hSE.prod hSL)]
  have h1 : P ((fun ω => (M.N0 ω, fV ω)) ⁻¹' ({n} ×ˢ SV)) = P {ω | M.N0 ω = n} * P (fV ⁻¹' SV) := by
    have := M.indep_N0_V.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton n) hSV
    exact this
  have h2 : P ((fun ω => (fE ω, fL ω)) ⁻¹' (SE ×ˢ SL)) = P (fE ⁻¹' SE) * P (fL ⁻¹' SL) := by
    have := M.indep_E_L.measure_inter_preimage_eq_mul _ _ hSE hSL
    exact this
  have hiV : P (fV ⁻¹' SV) = ∏ k ∈ sV, expMeasure mu (t (Sum.inl k)) := by
    have : fV ⁻¹' SV = ⋂ k ∈ sV, M.V k ⁻¹' t (Sum.inl k) := by ext; simp [fV, SV]
    rw [this, M.iIndep_V.measure_inter_preimage_eq_mul _ (fun k _ => ht _)]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← (M.law_V k).map_eq, Measure.map_apply (M.measurable_V k) (ht _)]
  have hiE : P (fE ⁻¹' SE) = ∏ k ∈ sE, expMeasure lam (t (Sum.inr (Sum.inl k))) := by
    have : fE ⁻¹' SE = ⋂ k ∈ sE, M.E k ⁻¹' t (Sum.inr (Sum.inl k)) := by ext; simp [fE, SE]
    rw [this, M.iIndep_E.measure_inter_preimage_eq_mul _ (fun k _ => ht _)]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← (M.law_E k).map_eq, Measure.map_apply (M.measurable_E k) (ht _)]
  have hiL : P (fL ⁻¹' SL) = ∏ k ∈ sL, expMeasure mu (t (Sum.inr (Sum.inr k))) := by
    have : fL ⁻¹' SL = ⋂ k ∈ sL, M.L k ⁻¹' t (Sum.inr (Sum.inr k)) := by ext; simp [fL, SL]
    rw [this, M.iIndep_L.measure_inter_preimage_eq_mul _ (fun k _ => ht _)]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← (M.law_L k).map_eq, Measure.map_apply (M.measurable_L k) (ht _)]
  rw [h1, h2, hiV, hiE, hiL, Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight,
    Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight]
  simp only [mmaRate, Sum.elim_inl, Sum.elim_inr]
  ring

/-- Lines 2123–2127: given `N0 = n`, the atom data has the law `mmaLaw`. -/
theorem atomData_law [IsProbabilityMeasure P] (M : SourceMMInfModel P lam mu) (hl : 0 < lam)
    (hm : 0 < mu) (n : ℕ) {A : Set (MmaIdx → ℝ)} (hA : MeasurableSet A) :
    P ({ω | M.N0 ω = n} ∩ M.atomData ⁻¹' A) = P {ω | M.N0 ω = n} * mmaLaw lam mu A := by
  have hP : ∀ q, IsProbabilityMeasure (expMeasure (mmaRate lam mu q)) := fun q =>
    isProbabilityMeasure_expMeasure (mmaRate_pos hl hm q)
  set p := P {ω | M.N0 ω = n}
  have hN : MeasurableSet {ω | M.N0 ω = n} := measurableSet_eq_fun M.measurable_N0 measurable_const
  by_cases hp : p = 0
  · rw [hp, zero_mul]; exact measure_mono_null inter_subset_left hp
  · have hpt : p ≠ ∞ := measure_ne_top _ _
    have heq : p⁻¹ • (P.restrict {ω | M.N0 ω = n}).map M.atomData = mmaLaw lam mu := by
      refine Measure.eq_infinitePi _ fun s t ht => ?_
      rw [smul_apply, Measure.map_apply M.measurable_atomData
        (MeasurableSet.pi s.countable_toSet fun q _ => ht q), Measure.restrict_apply
        (M.measurable_atomData (MeasurableSet.pi s.countable_toSet fun q _ => ht q)), inter_comm,
        atomData_box M n s t ht, smul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel hp hpt, one_mul]
    rw [← heq, smul_apply, Measure.map_apply M.measurable_atomData hA,
      Measure.restrict_apply (M.measurable_atomData hA), smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel hp hpt, one_mul, inter_comm]

/-- The (state, holding time) sequence of the actual atom process. -/
def atomSeq (M : SourceMMInfModel P lam mu) (ω : Ω) : ℕ → ℕ × ℝ := mmaSeq (M.N0 ω) (M.atomData ω)

theorem measurable_atomSeq (M : SourceMMInfModel P lam mu) : Measurable M.atomSeq := by
  have h : Measurable (fun p : (MmaIdx → ℝ) × ℕ => mmaSeq p.2 p.1) :=
    measurable_from_prod_countable_left fun n => measurable_mmaSeq n
  exact h.comp (M.measurable_atomData.prodMk M.measurable_N0)

/-- Prefix law of the actual atom process. -/
theorem atomSeq_prefix_law [IsProbabilityMeasure P] (M : SourceMMInfModel P lam mu) (hl : 0 < lam)
    (hm : 0 < mu) (k : ℕ) (z : ℕ → ℕ) (B : ℕ → Set ℝ) (hB : ∀ j, MeasurableSet (B j)) :
    P {ω | ∀ j ≤ k, (M.atomSeq ω j).1 = z j ∧ (M.atomSeq ω j).2 ∈ B j} =
      P {ω | M.N0 ω = z 0} *
        ((∏ j ∈ Finset.range k, immigrationDeathKernel lam mu (z j) (z (j + 1))) *
          ∏ j ∈ Finset.range (k + 1), expMeasure (immigrationDeathRate lam mu (z j)) (B j)) := by
  have hset : {ω | ∀ j ≤ k, (M.atomSeq ω j).1 = z j ∧ (M.atomSeq ω j).2 ∈ B j} =
      {ω | M.N0 ω = z 0} ∩ M.atomData ⁻¹' mmaPrefix k (z 0) z B := by
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mmaPrefix, atomSeq]
    constructor
    · intro h
      have h0 : M.N0 ω = z 0 := (h 0 (Nat.zero_le _)).1
      exact ⟨h0, h0 ▸ h⟩
    · rintro ⟨h0, h⟩
      rw [h0]; exact h
  rw [hset, atomData_law M hl hm _ (measurableSet_mmaPrefix k _ z B hB),
    mma_prefix_law hl hm k _ z B hB]
  simp

theorem X_eq_mmaX (M : SourceMMInfModel P lam mu) (t : ℝ) (ω : Ω) :
    M.X t ω = mmaX (M.N0 ω) (M.atomData ω) t := rfl

/-- The atom process on `[0, T_∞)`, `T_∞ = ∑_k T_k`, with a cemetery value afterwards. -/
def atomKilledPath (M : SourceMMInfModel P lam mu) (ω : Ω) (t : ℝ≥0) : ℕ ⊕ Unit :=
  if (t : ℝ≥0∞) < mmcSeqExplosion (M.atomSeq ω) then Sum.inl (M.X t ω) else Sum.inr ()

/-- Almost surely all the successive renewed data are good. -/
theorem good_iter_ae [IsProbabilityMeasure P] (M : SourceMMInfModel P lam mu) (hl : 0 < lam)
    (hm : 0 < mu) : ∀ᵐ ω ∂P, ∀ k, (mmaIter k (M.N0 ω) (M.atomData ω)).2 ∈ mmaGood := by
  set Bad : ℕ → Set (MmaIdx → ℝ) := fun n => ⋃ k,
    {w | (mmaIter k n w).2 ∈ toMeasurable (mmaLaw lam mu) mmaGoodᶜ}
  have hBad : ∀ n, MeasurableSet (Bad n) := fun n => MeasurableSet.iUnion fun k =>
    (measurableSet_toMeasurable _ _).preimage (measurable_snd.comp (measurable_mmaIter k n))
  have hBad0 : ∀ n, mmaLaw lam mu (Bad n) = 0 := fun n => measure_iUnion_null fun k =>
    mma_iter_null hl hm k n (measurableSet_toMeasurable _ _)
      (by rw [measure_toMeasurable]; exact mma_good_ae hl hm)
  rw [ae_iff]
  have hsub : {ω | ¬ ∀ k, (mmaIter k (M.N0 ω) (M.atomData ω)).2 ∈ mmaGood} ⊆
      ⋃ n, {ω | M.N0 ω = n} ∩ M.atomData ⁻¹' Bad n := by
    intro ω hω
    simp only [mem_ofPred_eq, not_forall] at hω
    obtain ⟨k, hk⟩ := hω
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, mem_preimage, Bad]
    exact ⟨M.N0 ω, rfl, k, subset_toMeasurable _ _ hk⟩
  refine measure_mono_null hsub (measure_iUnion_null fun n => ?_)
  rw [atomData_law M hl hm n (hBad n), hBad0 n, mul_zero]

/-- Pathwise identification, almost surely: `X_t = Z_{N_t}` for every `t < T_∞`. -/
theorem X_eq_path_ae [IsProbabilityMeasure P] (M : SourceMMInfModel P lam mu) (hl : 0 < lam)
    (hm : 0 < mu) : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) < mmcSeqExplosion (M.atomSeq ω) →
      M.X t ω = mmcSeqPath (M.atomSeq ω) t := by
  filter_upwards [M.good_iter_ae hl hm] with ω hω t ht
  exact mmaX_eq_path hω t ht

theorem atomKilledPath_ae_eq [IsProbabilityMeasure P] (M : SourceMMInfModel P lam mu)
    (hl : 0 < lam) (hm : 0 < mu) :
    M.atomKilledPath =ᵐ[P] mmcSeqKilledPath ∘ M.atomSeq := by
  filter_upwards [M.X_eq_path_ae hl hm] with ω hω
  funext t
  simp only [atomKilledPath, Function.comp_apply, mmcSeqKilledPath]
  split_ifs with h
  · rw [hω t h]
  · rfl

end SourceMMInfModel

/-! ### Source endpoints (lines 2143–2149, on the actual atom process) -/

section AtomEndpoints
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {lam mu : ℝ}

/-- Line 2143, «Si n=0 alors l'étude est simplifiée car seul A est présent»: from `X_0 = 0`
the first jump time is the arrival time `A = E_0` and the next state is `1`. -/
theorem source_mminf_atom_zero_state (M : SourceMMInfModel P lam mu) (ω : Ω) (h : M.N0 ω = 0) :
    (M.atomSeq ω 0).2 = M.E 0 ω ∧ (M.atomSeq ω 1).1 = 1 := by
  have hT : ∀ w : MmaIdx → ℝ, mmaT 0 w = w (mmaE 0) := fun w =>
    le_antisymm (Finset.inf'_le _ (mmaE_mem_live 0))
      (Finset.le_inf' _ _ fun j hj => by simp [mmaLive] at hj; rw [hj])
  simp only [SourceMMInfModel.atomSeq, mmaSeq, mmaSeqAux, h, hT, mmaNext, ite_true]
  exact ⟨rfl, trivial⟩

/-- Lines 2143–2145, «Cette construction peut être renouvelée de manière indépendante après le
temps `T`, grâce à l'absence de mémoire des lois exponentielles», on the actual atom process:
given `X_0 = n`, the data seen from the first jump time `T` (residual survival times of the
atoms present at `T`, residual arrival wait, untouched future waits and lifetimes) has again
the original law (independent `Exp(μ)`, `Exp(λ)`, `Exp(μ)`) and is independent of `(T, X_T)`,
with `P(X_T = m, T ∈ B) = P(n,m) Exp(λ+nμ)(B)`. -/
theorem source_mminf_atom_renewal [IsProbabilityMeasure P] (M : SourceMMInfModel P lam mu)
    (hl : 0 < lam) (hm : 0 < mu) (n m : ℕ) {B : Set ℝ} (hB : MeasurableSet B)
    {A : Set (MmaIdx → ℝ)} (hA : MeasurableSet A) :
    P ({ω | M.N0 ω = n} ∩ M.atomData ⁻¹'
        {w | mmaNext n w = m ∧ mmaT n w ∈ B ∧ mmaTheta n w ∈ A}) =
      P {ω | M.N0 ω = n} * (immigrationDeathKernel lam mu n m *
        expMeasure (immigrationDeathRate lam mu n) B * mmaLaw lam mu A) := by
  have hmeas : MeasurableSet {w | mmaNext n w = m ∧ mmaT n w ∈ B ∧ mmaTheta n w ∈ A} :=
    ((measurableSet_singleton m).preimage (measurable_mmaNext n)).inter
      ((hB.preimage (measurable_mmaT n)).inter (hA.preimage (measurable_mmaTheta n)))
  rw [M.atomData_law hl hm n hmeas, mma_one_step hl hm n m hB hA]

/-- Lines 2145–2149 (finite-dimensional form) for the actual atom process:
`P(Z_j = z_j, T_j ∈ B_j, j ≤ k) = P(X_0 = z_0) ∏_{j<k} P(z_j,z_{j+1}) ∏_{j≤k} Exp(λ+z_jμ)(B_j)`
for the jump states `Z_j` and holding times `T_j` of `X`. -/
theorem source_mminf_atom_prefix_law [IsProbabilityMeasure P] (M : SourceMMInfModel P lam mu)
    (hl : 0 < lam) (hm : 0 < mu) (k : ℕ) (z : ℕ → ℕ) (B : ℕ → Set ℝ)
    (hB : ∀ j, MeasurableSet (B j)) :
    P {ω | ∀ j ≤ k, (M.atomSeq ω j).1 = z j ∧ (M.atomSeq ω j).2 ∈ B j} =
      P {ω | M.N0 ω = z 0} *
        ((∏ j ∈ Finset.range k, immigrationDeathKernel lam mu (z j) (z (j + 1))) *
          ∏ j ∈ Finset.range (k + 1), expMeasure (immigrationDeathRate lam mu (z j)) (B j)) :=
  M.atomSeq_prefix_law hl hm k z B hB

/-- Lines 2145–2149: the (state, holding time) sequence of the actual atom process has the
law of that of the course's continuous-time Markov chain built from `λ(n) = λ + nμ` and
`P(n,·) = λ/(λ+nμ) δ_{n+1} + nμ/(λ+nμ) δ_{n-1}` with the same initial law. -/
theorem source_mminf_atom_seq_law [IsProbabilityMeasure P] (M : SourceMMInfModel P lam mu)
    (hl : 0 < lam) (hm : 0 < mu) (C : SourceCtmcRawConstruction Ω' ℕ)
    (hrate : C.rate = immigrationDeathRate lam mu)
    (hK : C.chain.transition = immigrationDeathKernel lam mu)
    (hinit : ∀ z, C.chain.initialLaw z = P {ω | M.N0 ω = z}) :
    P.map M.atomSeq = C.chain.measure.map (mmcCtmcSeq C) := by
  have := C.chain.probability
  refine mmc_seq_law_ext fun k z B hB => ?_
  have hmeas : MeasurableSet {s : ℕ → ℕ × ℝ | ∀ j ≤ k, (s j).1 = z j ∧ (s j).2 ∈ B j} := by
    have : {s : ℕ → ℕ × ℝ | ∀ j ≤ k, (s j).1 = z j ∧ (s j).2 ∈ B j} =
        ⋂ j ∈ Finset.range (k + 1), (fun s : ℕ → ℕ × ℝ => s j) ⁻¹' ({z j} ×ˢ B j) := by
      ext s; simp [Nat.lt_succ_iff, Set.mem_prod]
    rw [this]
    exact Finset.measurableSet_biInter _ fun j _ =>
      ((measurableSet_singleton _).prod (hB j)).preimage (measurable_pi_apply j)
  rw [Measure.map_apply M.measurable_atomSeq hmeas, Measure.map_apply (measurable_mmcCtmcSeq C) hmeas]
  have e1 := M.atomSeq_prefix_law hl hm k z B hB
  have e2 := mmc_ctmc_prefix_prob C k z B hB
  rw [hrate, hK, hinit] at e2
  exact e1.trans e2.symm

/-- Lines 2145–2149, «Ce modèle correspond à une chaîne de Markov à temps continu sur `ℕ` avec
temporisation `λ(n) = λ + nμ` et noyau `P(n,·) = λ/(λ+nμ) δ_{n+1} + nμ/(λ+nμ) δ_{n-1}`»: for the
actual atom process `X` (number of atoms present) and any course construction `C` of the
continuous-time Markov chain with these rates and kernel and the same initial law,
* almost surely `X_t = Z_{N_t}` for all `t < T_∞` (the atom process is the path of its own
  jump sequence);
* the marked jump sequences `(Z_n, S_n)` have the same law;
* the paths on `[0, T_∞)` (killed at `T_∞`, cemetery afterwards) have the same law. -/
theorem source_mminf_atom_is_ctmc [IsProbabilityMeasure P] (M : SourceMMInfModel P lam mu)
    (hl : 0 < lam) (hm : 0 < mu) (C : SourceCtmcRawConstruction Ω' ℕ)
    (hrate : C.rate = immigrationDeathRate lam mu)
    (hK : C.chain.transition = immigrationDeathKernel lam mu)
    (hinit : ∀ z, C.chain.initialLaw z = P {ω | M.N0 ω = z}) :
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) < mmcSeqExplosion (M.atomSeq ω) →
      M.X t ω = mmcSeqPath (M.atomSeq ω) t) ∧
    P.map (mmcSeqJumps ∘ M.atomSeq) = C.chain.measure.map (mmcSeqJumps ∘ mmcCtmcSeq C) ∧
    P.map M.atomKilledPath = C.chain.measure.map C.killedPath := by
  have h := source_mminf_atom_seq_law M hl hm C hrate hK hinit
  have hM := M.measurable_atomSeq
  have hC := measurable_mmcCtmcSeq C
  refine ⟨M.X_eq_path_ae hl hm, ?_, ?_⟩
  · rw [← Measure.map_map measurable_mmcSeqJumps hM, ← Measure.map_map measurable_mmcSeqJumps hC, h]
  · rw [Measure.map_congr (M.atomKilledPath_ae_eq hl hm), mmcCtmc_killedPath_eq,
      ← Measure.map_map measurable_mmcSeqKilledPath hM,
      ← Measure.map_map measurable_mmcSeqKilledPath hC, h]

/-- Same, for the course's non-explosive construction (`SourceCtmcOriginalConstruction`, e.g.
`immigrationDeathConstruction`). -/
theorem source_mminf_atom_is_ctmc_original [IsProbabilityMeasure P]
    (M : SourceMMInfModel P lam mu) (hl : 0 < lam) (hm : 0 < mu)
    (C : SourceCtmcOriginalConstruction Ω' ℕ) (hrate : C.rate = immigrationDeathRate lam mu)
    (hK : C.chain.transition = immigrationDeathKernel lam mu)
    (hinit : ∀ z, C.chain.initialLaw z = P {ω | M.N0 ω = z}) :
    P.map M.atomSeq = C.chain.measure.map (mmcCtmcSeq C.toRaw) ∧
    P.map M.atomKilledPath = C.chain.measure.map C.toRaw.killedPath :=
  ⟨source_mminf_atom_seq_law M hl hm C.toRaw hrate hK hinit,
    (source_mminf_atom_is_ctmc M hl hm C.toRaw hrate hK hinit).2.2⟩

end AtomEndpoints

end ProSto.Poisson
