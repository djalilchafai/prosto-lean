import ProSto.Markov.SourceGaltonWatsonMarkov
import ProSto.Markov.DirichletSourceStoppedExpectation
import Mathlib.MeasureTheory.Group.Convolution

/-! Galton–Watson process, `ch-markov.tex` lines 4443–4493.

The model: on a probability space `(Ω, P)`, `V 0 ω 0` is the initial
population `Z_0`, and for `n ≥ 0` the row `V (n+1)` is the sequence
`(X_{n+1,k+1})_{k ≥ 0}` of offspring numbers of generation `n+1`. The rows
are independent and each row has the product law `P^{⊗ℕ}`, i.e. the
`X_{n,k}` (`n ≥ 1`) are iid of law `P = μ` (the reproduction law), independent
of `Z_0`. The population is `Z_{n+1} = ∑_{k=1}^{Z_n} X_{n+1,k}`. -/

open MeasureTheory ProbabilityTheory Filter Set ProSto.Conditioning
open scoped ENNReal Topology ProbabilityTheory
noncomputable section
namespace ProSto.Markov

/-- The convolution power `P^{*z}`, with `P^{*0} = δ_0`. -/
def galtonWatsonConvPow (μ : Measure ℕ) : ℕ → Measure ℕ
  | 0 => Measure.dirac 0
  | z+1 => galtonWatsonConvPow μ z ∗ μ

/-- The one-step law from `z` individuals is `P^{*z}`. -/
theorem source_galtonWatsonTransition_convPow (μ : Measure ℕ) [IsProbabilityMeasure μ] (z : ℕ) :
    galtonWatsonTransitionMeasure μ z = galtonWatsonConvPow μ z := by
  have := galtonWatson_rowLaw_probability μ
  induction z with
  | zero =>
    simp [galtonWatsonTransitionMeasure, galtonWatsonConvPow, galtonWatsonNextPopulation,
      Measure.map_const]
  | succ z ih =>
    have hind : iIndepFun (fun k (r : ℕ → ℕ) => r k) (galtonWatsonOffspringRowLaw μ) :=
      iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)
    have hI := hind.indepFun_finsetSum_of_notMem (fun k => measurable_pi_apply k)
      (s := Finset.range z) (i := z) (by simp)
    have e2' : (∑ j ∈ Finset.range z, fun r : ℕ → ℕ => r j) =
        fun r => galtonWatsonNextPopulation z r := by
      funext r; simp [galtonWatsonNextPopulation]
    have hsm : Measurable (∑ j ∈ Finset.range z, fun r : ℕ → ℕ => r j) := by
      rw [e2']; exact galtonWatsonNextPopulation_measurable.comp (measurable_const.prodMk measurable_id)
    have h := hI.map_add_eq_map_conv_map hsm (measurable_pi_apply z)
    have e1 : (∑ j ∈ Finset.range z, fun r : ℕ → ℕ => r j) + (fun r => r z) =
        fun r => galtonWatsonNextPopulation (z+1) r := by
      funext r; simp [galtonWatsonNextPopulation, Finset.sum_range_succ]
    have e2 : (∑ j ∈ Finset.range z, fun r : ℕ → ℕ => r j) =
        fun r => galtonWatsonNextPopulation z r := by
      funext r; simp [galtonWatsonNextPopulation]
    rw [e1, e2] at h
    rw [galtonWatsonTransitionMeasure, h, ← galtonWatsonTransitionMeasure, ih,
      show (galtonWatsonOffspringRowLaw μ).map (fun f : ℕ → ℕ => f z) = μ from
        Measure.infinitePi_map_eval (fun _ : ℕ => μ) z]
    rfl

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma coord_law (P : Measure Ω) (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (V : ℕ → Ω → ℕ → ℕ) (hu : ∀ j : ℕ, HasLaw (V (j+1)) (galtonWatsonOffspringRowLaw μ) P)
    (n k : ℕ) : HasLaw (fun ω => V (n+1) ω k) μ P :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) k).hasLaw.comp (hu n)

/-- Lines 4443–4451 and 4459–4465: the population satisfies
`Z_{n+1} = ∑_{k=1}^{Z_n} X_{n+1,k}` with offspring of law `P`; an empty
generation stays empty (`∑_∅ = 0`); `Z` is a Markov chain on `ℕ` on the
original space with kernel `P(z,·) = P^{*z}`; `0` is absorbing; and the
extinction time `T = inf {n ≥ 0 : Z_n = 0} ∈ ℕ ∪ {∞}` is a stopping time. -/
theorem source_galtonWatson_model (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℕ) [IsProbabilityMeasure μ] (V : ℕ → Ω → ℕ → ℕ)
    (hm : ∀ j, Measurable (V j)) (hi : iIndepFun V P)
    (hu : ∀ j : ℕ, HasLaw (V (j+1)) (galtonWatsonOffspringRowLaw μ) P) :
    let Z := fun n ω => branchingPopulation (fun j => V j ω) n
    (∀ ω, Z 0 ω = V 0 ω 0) ∧
    (∀ n ω, Z (n+1) ω = ∑ k ∈ Finset.range (Z n ω), V (n+1) ω k) ∧
    (∀ n k, HasLaw (fun ω => V (n+1) ω k) μ P) ∧
    (∀ n ω, Z n ω = 0 → Z (n+1) ω = 0) ∧
    ∃ S : SourceMarkovProcess Ω ℕ, S.measure = P ∧
      S.trajectory = (fun ω n => Z n ω) ∧
      (∀ z y, S.transition z y = galtonWatsonConvPow μ z {y}) ∧
      S.transition 0 0 = 1 ∧
      IsStoppingTime (sourceMarkovProcessFiltration S)
        (fun ω => sourcePathFirstHit {0} (fun n => Z n ω)) ∧
      ∀ ω, (sourcePathFirstHit {0} (fun n => Z n ω) = ⊤ ↔ ∀ n, Z n ω ≠ 0) ∧
        ∀ t : ℕ, (sourcePathFirstHit {0} (fun n => Z n ω) = t ↔
          Z t ω = 0 ∧ ∀ k < t, Z k ω ≠ 0) := by
  intro Z
  obtain ⟨S, hP, htr, h0, hrec, hK⟩ := galtonWatson_original_markov_chain P μ V hm hi hu
  refine ⟨fun _ => rfl, fun _ _ => rfl, coord_law P μ V hu, fun n ω h => ?_, S, hP, htr,
    fun z y => by
      rw [hK]; show galtonWatsonTransitionMeasure μ z {y} = _
      rw [source_galtonWatsonTransition_convPow], ?_, ?_, fun ω => ⟨?_, fun t => ?_⟩⟩
  · change galtonWatsonNextPopulation (Z n ω) _ = 0
    rw [h]; simp [galtonWatsonNextPopulation]
  · rw [hK]; show galtonWatsonTransitionMeasure μ 0 {0} = _
    rw [source_galtonWatsonTransition_convPow]; simp [galtonWatsonConvPow]
  · have := sourceMarkovProcess_firstHit_stopping S {0}
    simpa [htr] using this
  · rw [sourcePathFirstHit_eq_top_iff]; simp
  · rw [sourcePathFirstHit_eq_coe_iff]; simp

/-- Lines 4481–4482: if `p_z = 1` then `P = δ_z`, and almost surely, for all
`n ≥ 0`, `Z_{n+1} = z Z_n = z^{n+1} Z_0`. -/
theorem source_galtonWatson_dirac (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℕ) [IsProbabilityMeasure μ] (V : ℕ → Ω → ℕ → ℕ)
    (hu : ∀ j : ℕ, HasLaw (V (j+1)) (galtonWatsonOffspringRowLaw μ) P)
    (z : ℕ) (hz : μ {z} = 1) :
    let Z := fun n ω => branchingPopulation (fun j => V j ω) n
    μ = Measure.dirac z ∧
    ∀ᵐ ω ∂P, ∀ n, Z (n+1) ω = z * Z n ω ∧ Z (n+1) ω = z^(n+1) * Z 0 ω := by
  intro Z
  have hc : μ {z}ᶜ = 0 := by rw [prob_compl_eq_zero_iff (measurableSet_singleton z)]; exact hz
  have hμ : μ = Measure.dirac z := by
    apply Measure.ext_of_singleton
    intro y
    by_cases hy : y = z
    · subst hy; simp [hz]
    · rw [Measure.dirac_apply, Set.indicator_of_notMem (show z ∉ ({y} : Set ℕ) by simpa using Ne.symm hy)]
      exact measure_mono_null (by simpa [eq_comm] using hy) hc
  refine ⟨hμ, ?_⟩
  have hall : ∀ᵐ ω ∂P, ∀ n k, V (n+1) ω k = z := by
    rw [ae_all_iff]; intro n; rw [ae_all_iff]; intro k
    have hl := coord_law P μ V hu n k
    have : P ((fun ω => V (n+1) ω k) ⁻¹' {z}ᶜ) = 0 := by
      rw [← Measure.map_apply_of_aemeasurable hl.aemeasurable (measurableSet_singleton z).compl,
        hl.map_eq, hc]
    exact measure_eq_zero_iff_ae_notMem.mp this |>.mono fun ω h => by simpa using h
  filter_upwards [hall] with ω hω
  have hstep (n : ℕ) : Z (n+1) ω = z * Z n ω := by
    change galtonWatsonNextPopulation (Z n ω) (V (n+1) ω) = _
    simp [galtonWatsonNextPopulation, hω n, mul_comm]
  intro n
  refine ⟨hstep n, ?_⟩
  induction n with
  | zero => rw [hstep 0]; ring
  | succ n ih => rw [hstep (n+1), ih, pow_succ]; ring

/-- Lines 4489–4492: the standing assumption `0 < p_0 ≤ p_0 + p_1 < 1`
implies `p_z < 1` for every `z ∈ ℕ`. -/
theorem source_galtonWatson_no_degenerate_atom (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : 0 < μ {0}) (h01 : μ {0} + μ {1} < 1) (z : ℕ) : μ {z} < 1 := by
  refine lt_of_le_of_ne prob_le_one fun hz => ?_
  have hc : μ {z}ᶜ = 0 := by rw [prob_compl_eq_zero_iff (measurableSet_singleton z)]; exact hz
  by_cases hz0 : z = 0
  · subst hz0
    rw [hz] at h01
    exact absurd h01 (not_lt.mpr le_self_add)
  · have : μ {0} = 0 := measure_mono_null (by simpa [eq_comm] using hz0) hc
    exact absurd this h0.ne'

/-- Lines 4492–4493: with `Z_0 = 1`, `Z_1 ∼ P`. -/
theorem source_galtonWatson_first_generation_law (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℕ) [IsProbabilityMeasure μ] (V : ℕ → Ω → ℕ → ℕ)
    (hu : ∀ j : ℕ, HasLaw (V (j+1)) (galtonWatsonOffspringRowLaw μ) P)
    (hZ0 : ∀ᵐ ω ∂P, V 0 ω 0 = 1) :
    HasLaw (fun ω => branchingPopulation (fun j => V j ω) 1) μ P := by
  refine (coord_law P μ V hu 0 0).congr ?_
  filter_upwards [hZ0] with ω h
  change galtonWatsonNextPopulation (V 0 ω 0) (V 1 ω) = V (0+1) ω 0
  rw [h]; simp [galtonWatsonNextPopulation]

/-- Lines 4485–4488: if `p_0 + p_1 = 1` and `p_0 ≠ 0`, then, given `Z_0 = 1`,
almost surely `Z_n ↘ 0` (non-increasing and eventually `0`), and the
extinction time follows the geometric law `Geo_{ℕ*}(p_0)`:
`P(T = k+1) = (1-p_0)^k p_0 = p_1^k p_0` for `k ≥ 0`, `P(T = 0) = 0`,
`P(T = ∞) = 0`. -/
theorem source_galtonWatson_binary_extinction (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℕ) [IsProbabilityMeasure μ] (V : ℕ → Ω → ℕ → ℕ)
    (hi : iIndepFun V P)
    (hu : ∀ j : ℕ, HasLaw (V (j+1)) (galtonWatsonOffspringRowLaw μ) P)
    (h01 : μ {0} + μ {1} = 1) (hp0 : μ {0} ≠ 0) (hZ0 : ∀ᵐ ω ∂P, V 0 ω 0 = 1) :
    let Z := fun n ω => branchingPopulation (fun j => V j ω) n
    let T := fun ω => sourcePathFirstHit {0} (fun n => Z n ω)
    (∀ᵐ ω ∂P, Antitone (fun n => Z n ω) ∧ ∀ᶠ n in atTop, Z n ω = 0) ∧
    μ {1} = 1 - μ {0} ∧
    P {ω | T ω = 0} = 0 ∧
    (∀ k : ℕ, P {ω | T ω = ((k+1 : ℕ) : WithTop ℕ)} = μ {1} ^ k * μ {0}) ∧
    P {ω | T ω = ⊤} = 0 := by
  intro Z T
  have hμ1 : μ {1} = 1 - μ {0} := by
    rw [← h01, ENNReal.add_sub_cancel_left (measure_ne_top _ _)]
  have hbig : μ {0, 1}ᶜ = 0 := by
    rw [prob_compl_eq_zero_iff (by measurability), Set.insert_eq,
      measure_union (by simp) (measurableSet_singleton _), h01]
  -- offspring of the first individual are 0 or 1, almost surely
  have hbits : ∀ᵐ ω ∂P, ∀ n k, V (n+1) ω k ≤ 1 := by
    rw [ae_all_iff]; intro n; rw [ae_all_iff]; intro k
    have hl := coord_law P μ V hu n k
    have : P ((fun ω => V (n+1) ω k) ⁻¹' ({0, 1} : Set ℕ)ᶜ) = 0 := by
      rw [← Measure.map_apply_of_aemeasurable hl.aemeasurable (by measurability), hl.map_eq, hbig]
    refine (measure_eq_zero_iff_ae_notMem.mp this).mono fun ω h => ?_
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      not_not] at h
    omega
  -- pathwise structure
  have hpath : ∀ᵐ ω ∂P, ∀ n, Z n ω = ∏ j ∈ Finset.range n, V (j+1) ω 0 ∧ Z n ω ≤ 1 := by
    filter_upwards [hbits, hZ0] with ω hb h0 n
    induction n with
    | zero => exact ⟨h0, h0.le⟩
    | succ n ih =>
      have hs : Z (n+1) ω = ∑ k ∈ Finset.range (Z n ω), V (n+1) ω k := rfl
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ih.2 with h | h
      · rw [hs, h, Finset.prod_range_succ, ← ih.1, h]; simp
      · rw [hs, h, Finset.prod_range_succ, ← ih.1, h]; simp [hb n 0]
  have hstep : ∀ᵐ ω ∂P, ∀ n, Z (n+1) ω = Z n ω * V (n+1) ω 0 := by
    filter_upwards [hpath] with ω h n
    rw [(h (n+1)).1, (h n).1, Finset.prod_range_succ]
  -- the event `T = k+1` in terms of the first individuals' offspring
  let Bk := fun (k : ℕ) => {ω | (∀ j < k, V (j+1) ω 0 = 1) ∧ V (k+1) ω 0 = 0}
  let Ck := fun (k : ℕ) => {ω | ∀ j < k, V (j+1) ω 0 = 1}
  have hTk : ∀ k, {ω | T ω = ((k+1 : ℕ) : WithTop ℕ)} =ᵐ[P] Bk k := by
    intro k
    filter_upwards [hpath, hbits] with ω hp hb
    change sourcePathFirstHit {0} (fun n => Z n ω) = ((k+1 : ℕ) : WithTop ℕ) ↔ _
    rw [sourcePathFirstHit_eq_coe_iff]
    simp only [Set.mem_singleton_iff]
    have hpos (i : ℕ) : Z i ω ≠ 0 ↔ ∀ j < i, V (j+1) ω 0 = 1 := by
      rw [(hp i).1, Finset.prod_ne_zero_iff]
      refine ⟨fun h j hj => ?_, fun h j hj => by rw [h j (Finset.mem_range.mp hj)]; norm_num⟩
      have := h j (Finset.mem_range.mpr hj); have := hb j 0; omega
    constructor
    · rintro ⟨hz, hlt⟩
      have hk : ∀ j < k, V (j+1) ω 0 = 1 := (hpos k).mp (hlt k (Nat.lt_succ_self k))
      refine ⟨hk, ?_⟩
      rw [(hp (k+1)).1, Finset.prod_range_succ, Nat.mul_eq_zero] at hz
      rcases hz with hz | hz
      · exact absurd ((hp k).1 ▸ hz) ((hpos k).mpr hk)
      · exact hz
    · rintro ⟨hk, hz⟩
      refine ⟨by rw [(hp (k+1)).1, Finset.prod_range_succ, hz, mul_zero], fun i hi => ?_⟩
      exact (hpos i).mpr fun j hj => hk j (by omega)
  -- independence of the rows gives the product formula
  have hprod : ∀ (k : ℕ) (c : ℕ), P {ω | (∀ j < k, V (j+1) ω 0 = 1) ∧ V (k+1) ω 0 = c} =
      μ {1} ^ k * μ {c} := by
    intro k c
    let sets : ℕ → Set (ℕ → ℕ) := fun i => if i ≤ k then {r | r 0 = 1} else {r | r 0 = c}
    let S : Finset ℕ := (Finset.range (k+1)).map ⟨Nat.succ, Nat.succ_injective⟩
    have hmeas : ∀ i, i ∈ S → MeasurableSet (sets i) := by
      intro i _
      simp only [sets]
      split_ifs
      · exact (measurableSet_singleton 1).preimage (measurable_pi_apply (X := fun _ : ℕ => ℕ) 0)
      · exact (measurableSet_singleton c).preimage (measurable_pi_apply (X := fun _ : ℕ => ℕ) 0)
    have h := hi.measure_inter_preimage_eq_mul S hmeas
    have hset : (⋂ i ∈ S, V i ⁻¹' sets i) =
        {ω | (∀ j < k, V (j+1) ω 0 = 1) ∧ V (k+1) ω 0 = c} := by
      ext ω
      simp only [S, sets, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk,
        Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq]
      constructor
      · intro hω
        refine ⟨fun j hj => ?_, ?_⟩
        · have := hω (j+1) ⟨j, by omega, rfl⟩
          rwa [ite_eq_left (by omega)] at this
        · have := hω (k+1) ⟨k, by omega, rfl⟩
          rwa [ite_eq_right (by omega)] at this
      · rintro ⟨hk, hc⟩ i ⟨j, hj, rfl⟩
        by_cases hjk : j < k
        · rw [ite_eq_left (by omega)]; exact hk j hjk
        · rw [ite_eq_right (by omega)]; have : j = k := by omega
          subst this; exact hc
    rw [hset] at h
    rw [h, Finset.prod_map, Finset.prod_range_succ]
    simp only [Function.Embedding.coeFn_mk, Nat.succ_eq_add_one, sets]
    rw [ite_eq_right (by omega)]
    congr 1
    · rw [Finset.prod_congr rfl (g := fun _ => μ {1}) (fun j hj => by
          rw [ite_eq_left (by simp at hj; omega)]
          have hl := coord_law P μ V hu j 0
          rw [show V (j+1) ⁻¹' {r : ℕ → ℕ | r 0 = 1} = (fun ω => V (j+1) ω 0) ⁻¹' {1} by rfl,
            ← Measure.map_apply_of_aemeasurable hl.aemeasurable (measurableSet_singleton _),
            hl.map_eq]),
        Finset.prod_const, Finset.card_range]
    · have hl := coord_law P μ V hu k 0
      rw [show V (k+1) ⁻¹' {r : ℕ → ℕ | r 0 = c} = (fun ω => V (k+1) ω 0) ⁻¹' {c} by rfl,
        ← Measure.map_apply_of_aemeasurable hl.aemeasurable (measurableSet_singleton _), hl.map_eq]
  have hC : ∀ k, P (Ck k) ≤ μ {1} ^ k := by
    intro k
    calc P (Ck k) ≤ P {ω | (∀ j < k, V (j+1) ω 0 = 1) ∧ V (k+1) ω 0 = 1} +
          P {ω | (∀ j < k, V (j+1) ω 0 = 1) ∧ V (k+1) ω 0 = 0} +
          P {ω | (∀ j < k, V (j+1) ω 0 = 1) ∧ V (k+1) ω 0 ∉ ({0, 1} : Set ℕ)} := by
          refine (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans
            (add_le_add_left (measure_union_le _ _) _))
          by_cases h1 : V (k+1) ω 0 = 1
          · exact Or.inl (Or.inl ⟨hω, h1⟩)
          · by_cases h0 : V (k+1) ω 0 = 0
            · exact Or.inl (Or.inr ⟨hω, h0⟩)
            · exact Or.inr ⟨hω, by simp [h0, h1]⟩
      _ ≤ μ {1} ^ k * μ {1} + μ {1} ^ k * μ {0} + 0 := by
          rw [hprod k 1, hprod k 0]
          refine add_le_add le_rfl (le_of_eq ?_)
          have hl := coord_law P μ V hu k 0
          refine measure_mono_null (t := (fun ω => V (k+1) ω 0) ⁻¹' ({0, 1} : Set ℕ)ᶜ) (fun ω hω => hω.2) ?_
          change P ((fun ω => V (k+1) ω 0) ⁻¹' ({0, 1} : Set ℕ)ᶜ) = 0
          rw [← Measure.map_apply_of_aemeasurable hl.aemeasurable (by measurability), hl.map_eq, hbig]
      _ = μ {1} ^ k := by rw [add_zero, ← mul_add, add_comm, h01, mul_one]
  have hTtop : P {ω | T ω = ⊤} = 0 := by
    have hsub : ∀ k, P {ω | T ω = ⊤} ≤ μ {1} ^ k := by
      intro k
      refine le_trans (measure_mono_ae ?_) (hC k)
      filter_upwards [hpath, hbits] with ω hp hb hT
      change sourcePathFirstHit {0} (fun n => Z n ω) = ⊤ at hT
      rw [sourcePathFirstHit_eq_top_iff] at hT
      intro j _
      have hz : Z (j+1) ω ≠ 0 := fun h => hT ⟨j+1, h⟩
      rw [(hp (j+1)).1, Finset.prod_ne_zero_iff] at hz
      have := hz j (Finset.mem_range.mpr (Nat.lt_succ_self j)); have := hb j 0; omega
    have hlt : μ {1} < 1 := by
      rw [hμ1]; exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hp0
    exact le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt) hsub)
      bot_le
  have hT0 : P {ω | T ω = 0} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hZ0] with ω h hn
    · change sourcePathFirstHit {0} (fun n => Z n ω) = ((0 : ℕ) : WithTop ℕ) at hn
      rw [sourcePathFirstHit_eq_coe_iff] at hn
      have : Z 0 ω = 0 := hn.1
      change V 0 ω 0 = 0 at this
      omega
  refine ⟨?_, hμ1, hT0, fun k => by rw [measure_congr (hTk k)]; exact hprod k 0, hTtop⟩
  have hfin : ∀ᵐ ω ∂P, T ω ≠ ⊤ := measure_eq_zero_iff_ae_notMem.mp hTtop
  filter_upwards [hstep, hpath, hbits, hfin] with ω hs hp hb hf
  refine ⟨antitone_nat_of_succ_le fun n => ?_, ?_⟩
  · rw [hs n]; have := hb n 0; exact (Nat.mul_le_mul_left _ this).trans (by rw [mul_one])
  · change sourcePathFirstHit {0} (fun n => Z n ω) ≠ ⊤ at hf
    rw [Ne, sourcePathFirstHit_eq_top_iff, not_not] at hf
    obtain ⟨t, ht⟩ := hf
    refine eventually_atTop.mpr ⟨t, fun n hn => ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction d with
    | zero => exact ht
    | succ d ih => rw [← add_assoc, hs, ih (by omega), zero_mul]

/-- Lines 4483–4484: if `p_0 = 0` and `p_1 < 1`, then, given `Z_0 = 1`,
almost surely `Z_n ↗ ∞` (non-decreasing and tending to infinity). The proof
compares with the coin tossing `1{X_{n,1} ≥ 2}` (second Borel–Cantelli). -/
theorem source_galtonWatson_no_death_explosion (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℕ) [IsProbabilityMeasure μ] (V : ℕ → Ω → ℕ → ℕ)
    (hm : ∀ j, Measurable (V j)) (hi : iIndepFun V P)
    (hu : ∀ j : ℕ, HasLaw (V (j+1)) (galtonWatsonOffspringRowLaw μ) P)
    (hp0 : μ {0} = 0) (hp1 : μ {1} < 1) (hZ0 : ∀ᵐ ω ∂P, V 0 ω 0 = 1) :
    let Z := fun n ω => branchingPopulation (fun j => V j ω) n
    ∀ᵐ ω ∂P, Monotone (fun n => Z n ω) ∧ Tendsto (fun n => Z n ω) atTop atTop := by
  intro Z
  -- every offspring number is at least one, almost surely
  have hpos : ∀ᵐ ω ∂P, ∀ n k, 1 ≤ V (n+1) ω k := by
    rw [ae_all_iff]; intro n; rw [ae_all_iff]; intro k
    have hl := coord_law P μ V hu n k
    have : P ((fun ω => V (n+1) ω k) ⁻¹' {0}) = 0 := by
      rw [← Measure.map_apply_of_aemeasurable hl.aemeasurable (measurableSet_singleton _),
        hl.map_eq, hp0]
    refine (measure_eq_zero_iff_ae_notMem.mp this).mono fun ω h => ?_
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at h
    omega
  -- the coin tossing events `X_{n+1,1} ≥ 2`
  let B2 : Set (ℕ → ℕ) := {r | 2 ≤ r 0}
  have hB2 : MeasurableSet B2 := measurableSet_le measurable_const (measurable_pi_apply 0)
  let s : ℕ → Set Ω := fun n => V (n+1) ⁻¹' B2
  have hsm : ∀ n, MeasurableSet (s n) := fun n => hB2.preimage (hm (n+1))
  have hind : iIndepSet s P := by
    rw [iIndepSet_iff]
    intro s' f hf
    have hB : ∀ i, ∃ B : Set (ℕ → ℕ), MeasurableSet B ∧
        V (i+1) ⁻¹' B = (if i ∈ s' then f i else Set.univ) := by
      intro i
      by_cases h : i ∈ s'
      · have hle : MeasurableSpace.generateFrom {s i} ≤
            MeasurableSpace.comap (V (i+1)) inferInstance := by
          apply MeasurableSpace.generateFrom_le
          intro t ht
          rw [Set.mem_singleton_iff] at ht
          subst ht
          exact ⟨B2, hB2, rfl⟩
        obtain ⟨B, hBm, hBe⟩ := hle _ (hf i h)
        exact ⟨B, hBm, by rw [hBe]; simp [h]⟩
      · exact ⟨Set.univ, MeasurableSet.univ, by simp [h]⟩
    choose B hBm hBe using hB
    have hi' : iIndepFun (fun i => V (i+1)) P := hi.precomp (g := Nat.succ) Nat.succ_injective
    have h := hi'.measure_inter_preimage_eq_mul s' (sets := B) (fun i _ => hBm i)
    have hfe : ∀ i ∈ s', V (i+1) ⁻¹' B i = f i := fun i hi => by rw [hBe i]; simp [hi]
    calc P (⋂ i ∈ s', f i) = P (⋂ i ∈ s', V (i+1) ⁻¹' B i) := by
          congr 1; exact Set.iInter₂_congr fun i hi => (hfe i hi).symm
      _ = ∏ i ∈ s', P (V (i+1) ⁻¹' B i) := h
      _ = ∏ i ∈ s', P (f i) := Finset.prod_congr rfl fun i hi => by rw [hfe i hi]
  have hps : ∀ n, P (s n) = μ {y | 2 ≤ y} := by
    intro n
    have hl := coord_law P μ V hu n 0
    change P ((fun ω => V (n+1) ω 0) ⁻¹' {y | 2 ≤ y}) = _
    rw [← Measure.map_apply_of_aemeasurable hl.aemeasurable
      (show MeasurableSet {y : ℕ | 2 ≤ y} from (Set.to_countable _).measurableSet), hl.map_eq]
  have hne : μ {y : ℕ | 2 ≤ y} ≠ 0 := by
    have he : {y : ℕ | 2 ≤ y} = ({0, 1} : Set ℕ)ᶜ := by
      ext y; simp only [mem_ofPred_eq, Set.mem_compl_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]; omega
    rw [he, prob_compl_eq_one_sub (by measurability), Set.insert_eq,
      measure_union (by simp) (measurableSet_singleton _), hp0, zero_add]
    exact (tsub_pos_iff_lt.mpr hp1).ne'
  have hsum : (∑' n, P (s n)) = ⊤ := by
    simp_rw [hps]; exact ENNReal.tsum_const_eq_top_of_ne_zero hne
  have hL := measure_limsup_eq_one hsm hind hsum
  have hlim : ∀ᵐ ω ∂P, ω ∈ limsup s atTop := by
    have hmeasL : MeasurableSet (limsup s atTop) := MeasurableSet.measurableSet_limsup hsm
    rw [ae_iff]
    change P (limsup s atTop)ᶜ = 0
    rw [prob_compl_eq_zero_iff hmeasL]; exact hL
  filter_upwards [hpos, hZ0, hlim] with ω hp h0 hl
  have hrec (n : ℕ) : Z (n+1) ω = ∑ k ∈ Finset.range (Z n ω), V (n+1) ω k := rfl
  have hmono (n : ℕ) : Z n ω ≤ Z (n+1) ω := by
    rw [hrec]
    calc Z n ω = ∑ _k ∈ Finset.range (Z n ω), 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun k _ => hp n k
  have hge1 (n : ℕ) : 1 ≤ Z n ω := by
    induction n with
    | zero => exact (show V 0 ω 0 = 1 from h0).ge
    | succ n ih => exact ih.trans (hmono n)
  have hjump (n : ℕ) (hn : ω ∈ s n) : Z n ω + 1 ≤ Z (n+1) ω := by
    obtain ⟨m, hm'⟩ : ∃ m, Z n ω = m + 1 := ⟨Z n ω - 1, by have := hge1 n; omega⟩
    rw [hrec, hm', Finset.sum_range_succ']
    have h2 : 2 ≤ V (n+1) ω 0 := hn
    have hrest : m ≤ ∑ k ∈ Finset.range m, V (n+1) ω (k+1) := by
      calc m = ∑ _k ∈ Finset.range m, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun k _ => hp n (k+1)
    omega
  have hM : Monotone (fun n => Z n ω) := monotone_nat_of_le_succ hmono
  refine ⟨hM, tendsto_atTop_atTop_of_monotone hM fun M => ?_⟩
  have hfreq : ∃ᶠ n in atTop, ω ∈ s n := (Filter.mem_limsup_iff_frequently_mem).mp hl
  induction M with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ M ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨m, hmn, hms⟩ := (frequently_atTop.mp hfreq) n
    exact ⟨m+1, by have := hM hmn; have := hjump m hms; simp only at *; omega⟩

end ProSto.Markov
