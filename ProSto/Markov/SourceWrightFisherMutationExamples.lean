import ProSto.Markov.SourceWrightFisherMarkov
import ProSto.Markov.SourceMarkovUnboundedConditionalMean
import ProSto.Markov.CanonicalInitialRestrictionAndPowers
import ProSto.Markov.NaturalPositivePaths
import Mathlib.Probability.Martingale.Basic

/-! Wright–Fisher chain with mutations, `ch-markov.tex` lines 4384–4411.

One generation: each of the `d = N` new individuals first draws its type as
in the chain without mutation (type A iff its uniform `u ≤ x/d`), then
mutates independently, from A to B with probability `p_AB` (iff its second
uniform `w ≤ p_AB`) and from B to A with probability `p_BA` (iff `w ≤ p_BA`).
The kernel `P'(x,·)` is the law of the number of A individuals so obtained. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology ProbabilityTheory
noncomputable section
namespace ProSto.Markov

/-- Final type of one individual: A after reproduction (`u ≤ p`) and no
mutation A→B (`p_AB < w`), or B after reproduction (`p < u`) and a mutation
B→A (`w ≤ p_BA`). -/
def wrightFisherMutatedTypeA (p pAB pBA : unitInterval) (uw : unitInterval × unitInterval) : Prop :=
  (uw.1 ≤ p ∧ pAB < uw.2) ∨ (p < uw.1 ∧ uw.2 ≤ pBA)

/-- Parameter `q_AB p + p_BA (1 - p)` of the final type, `q_AB = 1 - p_AB`. -/
def wrightFisherMutationParameter (p pAB pBA : unitInterval) : unitInterval :=
  ⟨(1 - (pAB : ℝ)) * p + pBA * (1 - p), by
    have := p.2.1; have := p.2.2; have := pAB.2.1; have := pAB.2.2
    have := pBA.2.1; have := pBA.2.2
    constructor <;> nlinarith⟩

private lemma typeSet_eq (p a b : unitInterval) :
    {uw : unitInterval × unitInterval | wrightFisherMutatedTypeA p a b uw} =
      (Iic p ×ˢ Ioi a) ∪ (Ioi p ×ˢ Iic b) := by
  ext uw; simp [wrightFisherMutatedTypeA]

private lemma typeSet_measurable (p a b : unitInterval) :
    MeasurableSet {uw : unitInterval × unitInterval | wrightFisherMutatedTypeA p a b uw} := by
  rw [typeSet_eq]
  exact (measurableSet_Iic.prod measurableSet_Ioi).union (measurableSet_Ioi.prod measurableSet_Iic)

private lemma type_measurable (p a b : unitInterval) :
    Measurable (wrightFisherMutatedTypeA p a b) := by
  apply measurable_to_prop
  rw [Set.preimage_singleton_true]
  exact typeSet_measurable p a b

private lemma typeSet_volume (p a b : unitInterval) :
    (volume : Measure (unitInterval × unitInterval))
      {uw | wrightFisherMutatedTypeA p a b uw} =
      ENNReal.ofReal (wrightFisherMutationParameter p a b) := by
  have hdisj : Disjoint (Iic p ×ˢ Ioi a) (Ioi p ×ˢ Iic b) := by
    rw [Set.disjoint_left]
    rintro ⟨u, w⟩ h1 h2
    exact (not_lt.mpr (show u ≤ p from h1.1)) (show p < u from h2.1)
  rw [typeSet_eq, measure_union hdisj (measurableSet_Ioi.prod measurableSet_Iic),
    Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod, unitInterval.volume_Iic,
    unitInterval.volume_Ioi, unitInterval.volume_Ioi, unitInterval.volume_Iic,
    ← ENNReal.ofReal_mul p.2.1, ← ENNReal.ofReal_mul (sub_nonneg.mpr p.2.2),
    ← ENNReal.ofReal_add (mul_nonneg p.2.1 (sub_nonneg.mpr a.2.2))
      (mul_nonneg (sub_nonneg.mpr p.2.2) b.2.1)]
  congr 1
  simp only [wrightFisherMutationParameter]
  ring

private lemma type_law (p a b : unitInterval) :
    (volume : Measure (unitInterval × unitInterval)).map (wrightFisherMutatedTypeA p a b) =
      Ber(True, False, wrightFisherMutationParameter p a b) := by
  set θ := wrightFisherMutationParameter p a b
  apply Measure.ext_of_singleton
  intro c
  rw [Measure.map_apply (type_measurable p a b) (measurableSet_singleton _)]
  by_cases hc : c
  · rw [eq_true hc, Set.preimage_singleton_true, typeSet_volume,
      bernoulliMeasure_apply_of_mem_of_notMem θ (measurableSet_singleton _) (by simp) (by simp)]
    exact @ENNReal.ofReal_coe_nnreal (unitInterval.toNNReal θ)
  · rw [eq_false hc]
    have he : wrightFisherMutatedTypeA p a b ⁻¹' {False} =
        {uw | wrightFisherMutatedTypeA p a b uw}ᶜ := by ext; simp
    rw [he, prob_compl_eq_one_sub (typeSet_measurable p a b), typeSet_volume,
      bernoulliMeasure_apply_of_notMem_of_mem θ (measurableSet_singleton _) (by simp) (by simp)]
    rw [show ((unitInterval.toNNReal (unitInterval.symm θ) : ℝ≥0∞)) =
      ENNReal.ofReal (1 - (θ : ℝ)) from (@ENNReal.ofReal_coe_nnreal
        (unitInterval.toNNReal (unitInterval.symm θ))).symm]
    rw [ENNReal.ofReal_sub 1 θ.2.1, ENNReal.ofReal_one]

variable {N : ℕ} [NeZero N]

open Classical in
/-- Number of A individuals in the next generation. -/
def wrightFisherMutationUpdate (pAB pBA : unitInterval) (x : Fin (N+1))
    (v : Fin N → unitInterval × unitInterval) : Fin (N+1) :=
  ⟨(Finset.univ.filter (fun i => wrightFisherMutatedTypeA (wrightFisherFrequency x) pAB pBA (v i))).card,
    by have h := Finset.card_filter_le (s := (Finset.univ : Finset (Fin N)))
           (p := fun i => wrightFisherMutatedTypeA (wrightFisherFrequency x) pAB pBA (v i))
       simpa using Nat.lt_succ_of_le h⟩

private lemma update_measurable (pAB pBA : unitInterval) (x : Fin (N+1)) :
    Measurable (wrightFisherMutationUpdate pAB pBA x) := by
  classical
  have h : Measurable (fun v : Fin N → unitInterval × unitInterval =>
      (wrightFisherMutationUpdate pAB pBA x v).val) := by
    simp only [wrightFisherMutationUpdate, Finset.card_filter]
    apply Finset.measurable_fun_sum
    intro i _
    exact Measurable.ite ((typeSet_measurable _ _ _).preimage (measurable_pi_apply i))
      measurable_const measurable_const
  apply measurable_to_countable'
  intro y
  exact (show (wrightFisherMutationUpdate pAB pBA x) ⁻¹' {y} =
      (fun v => (wrightFisherMutationUpdate pAB pBA x v).val) ⁻¹' {y.val}
    from Set.ext fun _ => Fin.val_inj.symm) ▸ (h (measurableSet_singleton y.val))

/-- The mutated transition row `P'(x,·)`: law of the next count when the
`d` pairs of uniforms (reproduction, mutation) are independent. -/
def wrightFisherMutationRow (pAB pBA : unitInterval) (x : Fin (N+1)) : Measure (Fin (N+1)) :=
  (Measure.pi (fun _ : Fin N => (volume : Measure (unitInterval × unitInterval)))).map
    (wrightFisherMutationUpdate pAB pBA x)

instance (pAB pBA : unitInterval) (x : Fin (N+1)) :
    IsProbabilityMeasure (wrightFisherMutationRow pAB pBA x) :=
  ⟨by simp [wrightFisherMutationRow, Measure.map_apply (update_measurable pAB pBA x)]⟩

/-- Lines 4385–4397: `Loi(X'_{n+1} | X'_n = x') = Bin(d, q_AB x'/d + p_BA (1 - x'/d))
= Bin(d, p_BA + (q_AB - p_BA) x'/d)` with `q_AB = 1 - p_AB`. -/
theorem source_wrightFisherMutationRow_binomial (pAB pBA : unitInterval) (x : Fin (N+1)) :
    let θ := wrightFisherMutationParameter (wrightFisherFrequency x) pAB pBA
    (wrightFisherMutationRow pAB pBA x).map Fin.val = Bin(N, θ) ∧
    (θ : ℝ) = (1 - (pAB : ℝ)) * ((x.val : ℝ) / N) + pBA * (1 - (x.val : ℝ) / N) ∧
    (θ : ℝ) = pBA + ((1 - (pAB : ℝ)) - pBA) * ((x.val : ℝ) / N) := by
  classical
  intro θ
  refine ⟨?_, rfl, by simp only [θ, wrightFisherMutationParameter]; push_cast [wrightFisherFrequency]; ring⟩
  let T := fun (u : Fin N → unitInterval × unitInterval) (i : Fin N) =>
    wrightFisherMutatedTypeA (wrightFisherFrequency x) pAB pBA (u i)
  let A := fun (b : Fin N → Prop) => {i | b i}
  let μ := Measure.pi (fun _ : Fin N => (volume : Measure (unitInterval × unitInterval)))
  have hT : Measurable T := measurable_pi_iff.mpr fun i =>
    (type_measurable _ _ _).comp (measurable_pi_apply i)
  have hA : Measurable A := MeasurableEquiv.setOfPred.measurable
  have hbits : μ.map T = Measure.infinitePi (fun _ : Fin N => Ber(True, False, θ)) := by
    unfold μ T
    rw [← Measure.infinitePi_eq_pi, Measure.infinitePi_map_pi
      (f := fun _ : Fin N => wrightFisherMutatedTypeA (wrightFisherFrequency x) pAB pBA)
      _ (fun _ => type_measurable _ _ _), type_law]
  have hset : (μ.map T).map A = setBer((univ : Set (Fin N)), θ) := by
    rw [hbits, setBernoulli_eq_map]
    simp [A]
  have he (u : Fin N → unitInterval × unitInterval) :
      (A (T u)).ncard = (wrightFisherMutationUpdate pAB pBA x u).val := by
    simp only [wrightFisherMutationUpdate]
    rw [← Set.ncard_coe_finset]
    congr 1
    ext i
    simp [A, T]
  have heq : (wrightFisherMutationRow pAB pBA x).map Fin.val =
      (setBer((univ : Set (Fin N)), θ)).map Set.ncard := by
    rw [← hset, Measure.map_map (measurable_of_countable Set.ncard) hA,
      Measure.map_map ((measurable_of_countable Set.ncard).comp hA) hT, wrightFisherMutationRow,
      Measure.map_map (measurable_of_countable Fin.val) (update_measurable pAB pBA x)]
    exact congrArg (fun g => μ.map g) (funext fun u => (he u).symm)
  rw [heq]
  apply Measure.ext_of_singleton
  intro y
  rw [map_ncard_setBernoulli_singleton (Set.finite_univ) θ, binomial_singleton]
  simp

/-- Entrywise form of the mutated kernel. -/
theorem source_wrightFisherMutationRow_singleton (pAB pBA : unitInterval) (x y : Fin (N+1)) :
    wrightFisherMutationRow pAB pBA x {y} = ENNReal.ofReal ((N.choose y.val : ℝ) *
      (wrightFisherMutationParameter (wrightFisherFrequency x) pAB pBA : ℝ) ^ y.val *
      (1 - (wrightFisherMutationParameter (wrightFisherFrequency x) pAB pBA : ℝ)) ^ (N - y.val)) := by
  have hpre : (Fin.val : Fin (N+1) → ℕ) ⁻¹' {y.val} = {y} := by ext z; simp [Fin.ext_iff]
  rw [← hpre, ← Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    (source_wrightFisherMutationRow_binomial pAB pBA x).1, binomial_singleton]

/-- Lines 4397–4398: `0` is no longer absorbing as soon as `p_BA > 0`, and
`d` is no longer absorbing as soon as `p_AB > 0`. -/
theorem source_wrightFisherMutation_not_absorbing (pAB pBA : unitInterval) :
    ((0 : ℝ) < pBA → wrightFisherMutationRow (N := N) pAB pBA 0 {0} < 1) ∧
    ((0 : ℝ) < pAB → wrightFisherMutationRow pAB pBA (Fin.last N) {Fin.last N} < 1) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  constructor
  · intro h
    rw [source_wrightFisherMutationRow_singleton]
    simp only [Fin.val_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero]
    rw [ENNReal.ofReal_lt_one]
    have : (wrightFisherMutationParameter (wrightFisherFrequency (0 : Fin (N+1))) pAB pBA : ℝ) = pBA := by
      simp [wrightFisherMutationParameter, wrightFisherFrequency]
    rw [this]
    exact pow_lt_one₀ (sub_nonneg.mpr pBA.2.2) (by linarith) (NeZero.ne N)
  · intro h
    rw [source_wrightFisherMutationRow_singleton]
    simp only [Fin.val_last, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]
    rw [ENNReal.ofReal_lt_one]
    have : (wrightFisherMutationParameter (wrightFisherFrequency (Fin.last N)) pAB pBA : ℝ) = 1 - pAB := by
      simp [wrightFisherMutationParameter, wrightFisherFrequency]
    rw [this]
    exact pow_lt_one₀ (sub_nonneg.mpr pAB.2.2) (by linarith) (NeZero.ne N)

/-- Mean of a mutated row: `∑_x x P'(y,x) = d p_BA + (q_AB - p_BA) y`. -/
theorem source_wrightFisherMutation_row_mean (pAB pBA : unitInterval) (y : Fin (N+1)) :
    (∫ x, ((x : Fin (N+1)).val : ℝ) ∂wrightFisherMutationRow pAB pBA y) =
      ∑ x : Fin (N+1), (x.val : ℝ) * (wrightFisherMutationRow pAB pBA y).real {x} ∧
    ∑ x : Fin (N+1), (x.val : ℝ) * (wrightFisherMutationRow pAB pBA y).real {x} =
      N * pBA + ((1 - (pAB : ℝ)) - pBA) * y.val := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hint := integral_fintype (μ := wrightFisherMutationRow pAB pBA y)
    (f := fun x : Fin (N+1) => ((x.val : ℝ))) Integrable.of_finite
  have hsumeq : (∫ x, ((x : Fin (N+1)).val : ℝ) ∂wrightFisherMutationRow pAB pBA y) =
      ∑ x : Fin (N+1), (x.val : ℝ) * (wrightFisherMutationRow pAB pBA y).real {x} := by
    rw [hint]; simp [mul_comm]
  refine ⟨hsumeq, ?_⟩
  rw [← hsumeq]
  obtain ⟨hbin, -, hθ⟩ := source_wrightFisherMutationRow_binomial pAB pBA y
  have hlaw : HasLaw (fun x : Fin (N+1) => (x.val : ℝ))
      Bin(ℝ, N, wrightFisherMutationParameter (wrightFisherFrequency y) pAB pBA)
      (wrightFisherMutationRow pAB pBA y) := by
    refine ⟨(measurable_of_countable _).aemeasurable, ?_⟩
    rw [← hbin, Measure.map_map (measurable_of_countable (Nat.cast : ℕ → ℝ))
      (measurable_of_countable Fin.val)]
    rfl
  rw [integral_of_hasLaw_binomial hlaw, hθ]
  field_simp

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma row_measure_eq (S : SourceMarkovProcess Ω (Fin (N+1))) (pAB pBA : unitInterval)
    (hK : ∀ x y, S.transition x y = wrightFisherMutationRow pAB pBA x {y}) (x : Fin (N+1)) :
    transitionRowMeasure S.transition x = wrightFisherMutationRow pAB pBA x := by
  apply Measure.ext_of_singleton
  intro y
  rw [source_transitionRowMeasure_singleton, hK]

/-- Lines 4401–4402, the identity
`E(X'_{n+1} | X'_n) = d p_BA + (q_AB - p_BA) X'_n` (for the natural
filtration, which gives the same conditional mean by the Markov property). -/
theorem source_wrightFisherMutation_condExp (S : SourceMarkovProcess Ω (Fin (N+1)))
    (pAB pBA : unitInterval)
    (hK : ∀ x y, S.transition x y = wrightFisherMutationRow pAB pBA x {y}) (n : ℕ) :
    S.measure[fun ω => ((S.trajectory ω (n+1)).val : ℝ) | sourceMarkovProcessFiltration S n]
      =ᵐ[S.measure] fun ω => N * (pBA : ℝ) + ((1 - (pAB : ℝ)) - pBA) * (S.trajectory ω n).val := by
  let := S.probability
  have hi : Integrable (fun ω => ((S.trajectory ω (n+1)).val : ℝ)) S.measure :=
    (integrable_const (N : ℝ)).mono'
      ((measurable_of_countable (fun z : Fin (N+1) => (z.val : ℝ))).comp
        (sourceMarkovProcess_coordinate_measurable S (n+1))).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast Nat.lt_succ_iff.mp (S.trajectory ω (n+1)).isLt)
  filter_upwards [sourceMarkovProcess_condExp_integrable_next S n
    (fun z : Fin (N+1) => (z.val : ℝ)) hi] with ω h
  rw [h, sourceMarkovTransitionAverage, row_measure_eq S pAB pBA hK,
    (source_wrightFisherMutation_row_mean pAB pBA _).1, (source_wrightFisherMutation_row_mean pAB pBA _).2]

private lemma param_pos (pAB pBA : unitInterval) (hBA : (0 : ℝ) < pBA) (x : Fin (N+1))
    (hx : x ≠ Fin.last N) :
    (0 : ℝ) < wrightFisherMutationParameter (wrightFisherFrequency x) pAB pBA := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hxN : (x.val : ℝ) < N := by
    exact_mod_cast lt_of_le_of_ne (Nat.lt_succ_iff.mp x.isLt) (fun h => hx (Fin.ext (by simp [h])))
  have hp : (x.val : ℝ) / N < 1 := (div_lt_one hN).mpr hxN
  have hp0 : (0 : ℝ) ≤ (x.val : ℝ) / N := by positivity
  change (0 : ℝ) < (1 - (pAB : ℝ)) * ((x.val : ℝ) / N) + pBA * (1 - (x.val : ℝ) / N)
  have := pAB.2.2
  nlinarith

private lemma param_lt_one (pAB pBA : unitInterval) (hAB : (0 : ℝ) < pAB) (x : Fin (N+1))
    (hx : x ≠ 0) :
    (wrightFisherMutationParameter (wrightFisherFrequency x) pAB pBA : ℝ) < 1 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hx0 : (0 : ℝ) < x.val := by
    exact_mod_cast Nat.pos_of_ne_zero (fun h => hx (Fin.ext h))
  have hp : (0 : ℝ) < (x.val : ℝ) / N := by positivity
  have hp1 : (x.val : ℝ) / N ≤ 1 :=
    (div_le_one hN).mpr (by exact_mod_cast Nat.lt_succ_iff.mp x.isLt)
  change (1 - (pAB : ℝ)) * ((x.val : ℝ) / N) + pBA * (1 - (x.val : ℝ) / N) < 1
  have := pBA.2.2
  nlinarith

omit [NeZero N] in
/-- Some time `n ∈ {0,1}` has `P(X'_n = z) > 0`, whenever every state
other than `w` reaches `z` in one step with positive probability. -/
private lemma reach_pos (S : SourceMarkovProcess Ω (Fin (N+1))) (z w : Fin (N+1))
    (hpos : ∀ x, x ≠ w → 0 < S.transition x z) (hw : w = z) :
    ∃ n, S.measure {ω | S.trajectory ω n = z} ≠ 0 := by
  by_cases h0 : S.measure {ω | S.trajectory ω 0 = z} = 0
  · refine ⟨1, ?_⟩
    rw [sourceMarkovProcess_marginal]
    have hz : S.initialLaw z = 0 := by rw [← S.initial_atom]; exact h0
    have hsum := S.initialLaw_sum
    obtain ⟨x, hx⟩ : ∃ x, S.initialLaw x ≠ 0 := by
      by_contra hc
      push Not at hc
      simp [hc] at hsum
    have hxz : x ≠ w := fun h => hx (by rw [h, hw]; exact hz)
    refine ne_of_gt (lt_of_lt_of_le ?_ (ENNReal.le_tsum x))
    rw [countableKernelPower_one]
    exact ENNReal.mul_pos hx (hpos x hxz).ne'
  · exact ⟨0, h0⟩

/-- Lines 4401–4402: under `p_AB > 0` and `p_BA > 0` (in particular when
`0 < p_AB p_BA < 1`), whatever the initial law, the mutated chain is neither
a submartingale nor a supermartingale for its natural filtration. -/
theorem source_wrightFisherMutation_not_sub_super (S : SourceMarkovProcess Ω (Fin (N+1)))
    (pAB pBA : unitInterval) (hAB : (0 : ℝ) < pAB) (hBA : (0 : ℝ) < pBA)
    (hK : ∀ x y, S.transition x y = wrightFisherMutationRow pAB pBA x {y}) :
    ¬ Submartingale (fun n ω => ((S.trajectory ω n).val : ℝ)) (sourceMarkovProcessFiltration S) S.measure ∧
    ¬ Supermartingale (fun n ω => ((S.trajectory ω n).val : ℝ)) (sourceMarkovProcessFiltration S) S.measure := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  constructor
  · intro hsub
    -- reach `d`: possible from every state except possibly `d` itself
    obtain ⟨n, hn⟩ := reach_pos S (Fin.last N) (Fin.last N) (fun x hx => by
      rw [hK, source_wrightFisherMutationRow_singleton, ENNReal.ofReal_pos]
      simp only [Fin.val_last, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]
      exact pow_pos (param_pos pAB pBA hBA x hx) _) rfl
    apply hn
    have hle := hsub.ae_le_condExp (Nat.le_succ n)
    have hce := source_wrightFisherMutation_condExp S pAB pBA hK n
    rw [← nonpos_iff_eq_zero]
    refine le_of_eq (measure_mono_null (fun ω hω => ?_) (ae_iff.mp (hle.and hce)))
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rintro ⟨h1, h2⟩
    rw [h2, hω] at h1
    simp only [Fin.val_last] at h1
    nlinarith
  · intro hsup
    obtain ⟨n, hn⟩ := reach_pos S 0 0 (fun x hx => by
      rw [hK, source_wrightFisherMutationRow_singleton, ENNReal.ofReal_pos]
      simp only [Fin.val_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero]
      exact pow_pos (sub_pos.mpr (param_lt_one pAB pBA hAB x hx)) _) rfl
    apply hn
    have hle := hsup.condExp_ae_le (Nat.le_succ n)
    have hce := source_wrightFisherMutation_condExp S pAB pBA hK n
    rw [← nonpos_iff_eq_zero]
    refine le_of_eq (measure_mono_null (fun ω hω => ?_) (ae_iff.mp (hle.and hce)))
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rintro ⟨h1, h2⟩
    rw [h2, hω] at h1
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, add_zero] at h1
    nlinarith

/-- Lines 4404–4411: for every invariant probability `μ` of the mutated
kernel, `m = ∑ x μ(x) = ∑_x x ∑_y μ(y) P'(y,x) = ∑_y μ(y) ∑_x x P'(y,x)`,
and therefore `m = d p_BA / (p_AB + p_BA)` (when `p_AB + p_BA > 0`, in
particular when `0 < p_AB p_BA < 1`). -/
theorem source_wrightFisherMutation_invariant_mean (pAB pBA : unitInterval)
    (μ : Fin (N+1) → ℝ) (hsum : ∑ y, μ y = 1)
    (hinv : ∀ x, ∑ y, μ y * (wrightFisherMutationRow pAB pBA y).real {x} = μ x) :
    let P' := fun y x : Fin (N+1) => (wrightFisherMutationRow pAB pBA y).real {x}
    let m := ∑ x : Fin (N+1), (x.val : ℝ) * μ x
    m = ∑ x : Fin (N+1), (x.val : ℝ) * ∑ y, μ y * P' y x ∧
    (∑ x : Fin (N+1), (x.val : ℝ) * ∑ y, μ y * P' y x) =
      ∑ y : Fin (N+1), μ y * ∑ x : Fin (N+1), (x.val : ℝ) * P' y x ∧
    (∀ y, ∑ x : Fin (N+1), (x.val : ℝ) * P' y x = N * pBA + ((1 - (pAB : ℝ)) - pBA) * y.val) ∧
    ((0 : ℝ) < pAB + pBA → m = N * pBA / (pAB + pBA)) := by
  intro P' m
  have h1 : m = ∑ x : Fin (N+1), (x.val : ℝ) * ∑ y, μ y * P' y x :=
    Finset.sum_congr rfl fun x _ => by rw [hinv x]
  have h2 : (∑ x : Fin (N+1), (x.val : ℝ) * ∑ y, μ y * P' y x) =
      ∑ y : Fin (N+1), μ y * ∑ x : Fin (N+1), (x.val : ℝ) * P' y x := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h3 (y : Fin (N+1)) : ∑ x : Fin (N+1), (x.val : ℝ) * P' y x =
      N * pBA + ((1 - (pAB : ℝ)) - pBA) * y.val :=
    (source_wrightFisherMutation_row_mean pAB pBA y).2
  refine ⟨h1, h2, h3, fun hpos => ?_⟩
  have hm : m = N * pBA + ((1 - (pAB : ℝ)) - pBA) * m := by
    have e1 : m = ∑ y : Fin (N+1), μ y * (N * pBA + ((1 - (pAB : ℝ)) - pBA) * y.val) := by
      rw [h1, h2]; exact Finset.sum_congr rfl fun y _ => by rw [h3]
    have e2 : (∑ y : Fin (N+1), μ y * (N * pBA + ((1 - (pAB : ℝ)) - pBA) * y.val)) =
        (N * pBA) * ∑ y, μ y + ((1 - (pAB : ℝ)) - pBA) * m := by
      simp only [m, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [e2, hsum, mul_one] at e1
    exact e1
  rw [eq_div_iff hpos.ne']
  linarith

end ProSto.Markov
