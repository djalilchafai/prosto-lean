import ProSto.Martingales.SourceExam2425ReinforcementModel
import ProSto.Markov.SourceRandomRecursionMarkov
import ProSto.Markov.SourceIntegerWalkRecurrence
import ProSto.Markov.SourceCountableRecurrentLiouville
import Mathlib.Probability.StrongLaw

/-! Problem « Renforcement », part 1 (absence of reinforcement, `r(x) = x`),
`examen-prosto-2024-2025.tex` lines 376–390, and its solution, lines 743–754. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology unitInterval
open ProSto.Markov (SourceMarkovProcess)

noncomputable section

namespace ProSto.Martingales

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Without reinforcement the weights stay equal to one (solution, lines 746–747). -/
theorem reinf_none_weights (x0 : Bool) (u : ℕ → I) (n : ℕ) :
    (reinfPath id x0 u n).2 = (1, 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [reinfPath, reinfStep]
    rw [ih]; split_ifs <;> rfl

theorem reinf_none_choice (x0 : Bool) (u : ℕ → I) (n : ℕ) :
    (reinfPath id x0 u (n + 1)).1 = decide ((u (n + 1) : ℝ) ≤ 1 / 2) := by
  simp only [reinfPath, reinfStep]
  rw [reinf_none_weights]
  norm_num
  split_ifs <;> simp_all

/-- The increment `1_{X_{k+1} = α} = 1_{U_{k+1} ≤ 1/2}`. -/
def reinfNoneInc (U : ℕ → Ω → I) (k : ℕ) (ω : Ω) : ℕ :=
  if (U (k + 1) ω : ℝ) ≤ 1 / 2 then 1 else 0

theorem reinf_none_Sα (x0 : Bool) (U : ℕ → Ω → I) (n : ℕ) (ω : Ω) :
    reinfSα (reinfPath id x0 (fun k => U k ω)) n = ∑ k ∈ Finset.range n, reinfNoneInc U k ω := by
  unfold reinfSα reinfNoneInc
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [reinf_none_choice]
  by_cases h : (U (k + 1) ω : ℝ) ≤ 1 / 2 <;> simp [h]

theorem reinf_none_Sβ (x0 : Bool) (U : ℕ → Ω → I) (n : ℕ) (ω : Ω) :
    reinfSβ (reinfPath id x0 (fun k => U k ω)) n =
      ∑ k ∈ Finset.range n, (1 - reinfNoneInc U k ω) := by
  unfold reinfSβ reinfNoneInc
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [reinf_none_choice]
  simp only [one_div]
  by_cases h : (U (k + 1) ω : ℝ) ≤ 2⁻¹
  · simp [h]
  · simp [h]

section Laws

variable (P : Measure Ω) [IsProbabilityMeasure P] (U : ℕ → Ω → I) (hU : ∀ n, Measurable (U n))
  (hind : iIndepFun (fun n => U (n + 1)) P) (hlaw : ∀ n, HasLaw (U (n + 1)) volume P)

omit [IsProbabilityMeasure P] in
include hU in
theorem reinfNoneInc_measurable (k : ℕ) : Measurable (reinfNoneInc U k) :=
  Measurable.ite (measurableSet_le (measurable_subtypeVal.comp (hU (k + 1))) measurable_const)
    measurable_const measurable_const

private lemma half_le_set : MeasurableSet {u : I | (u : ℝ) ≤ 1 / 2} :=
  measurableSet_le measurable_subtypeVal measurable_const

private lemma vol_le_half : volume {u : I | (u : ℝ) ≤ 1 / 2} = 2⁻¹ := by
  have : {u : I | (u : ℝ) ≤ 1 / 2} = Iic (⟨1 / 2, by norm_num, by norm_num⟩ : I) := by
    ext u; simp [← Subtype.coe_le_coe]
  rw [this, unitInterval.volume_Iic]
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp

private lemma vol_gt_half : volume {u : I | ¬ (u : ℝ) ≤ 1 / 2} = 2⁻¹ := by
  rw [show {u : I | ¬ (u : ℝ) ≤ 1 / 2} = {u : I | (u : ℝ) ≤ 1 / 2}ᶜ from rfl,
    measure_compl half_le_set (measure_ne_top _ _), vol_le_half, measure_univ,
    ENNReal.one_sub_inv_two]

omit [IsProbabilityMeasure P] in
include hU hlaw in
theorem reinfNone_prob_le (k : ℕ) : P {ω | (U (k + 1) ω : ℝ) ≤ 1 / 2} = 2⁻¹ := by
  rw [show {ω | (U (k + 1) ω : ℝ) ≤ 1 / 2} = U (k + 1) ⁻¹' {u : I | (u : ℝ) ≤ 1 / 2} from rfl,
    ← Measure.map_apply (hU (k + 1)) half_le_set, (hlaw k).map_eq, vol_le_half]

omit [IsProbabilityMeasure P] in
include hU hlaw in
theorem reinfNone_prob_gt (k : ℕ) : P {ω | ¬ (U (k + 1) ω : ℝ) ≤ 1 / 2} = 2⁻¹ := by
  rw [show {ω | ¬ (U (k + 1) ω : ℝ) ≤ 1 / 2} = U (k + 1) ⁻¹' {u : I | (u : ℝ) ≤ 1 / 2}ᶜ from rfl,
    ← Measure.map_apply (hU (k + 1)) half_le_set.compl, (hlaw k).map_eq, ← vol_gt_half]; rfl

include hU hind hlaw in
/-- Question 1(a) (lines 379–380), with solution lines 746–747: `S(α)` and
`S(β)` are random walks on `ℕ` (`S_0 = 0`, `S_{n+1} = S_n + ξ_{n+1}`) whose
increments `1_{X_{k+1}=α}`, resp. `1_{X_{k+1}=β}`, are i.i.d. with the
symmetric law on `{0,1}`. -/
theorem source_exam2425_reinforcement_none_walks (x0 : Bool) :
    (∀ n ω, (reinfPath id x0 (fun k => U k ω) n).2 = (1, 1)) ∧
    (∀ n ω, reinfSα (reinfPath id x0 (fun k => U k ω)) n =
        ∑ k ∈ Finset.range n, reinfNoneInc U k ω ∧
      reinfSβ (reinfPath id x0 (fun k => U k ω)) n =
        ∑ k ∈ Finset.range n, (1 - reinfNoneInc U k ω)) ∧
    (∀ k ω, reinfNoneInc U k ω = if (reinfPath id x0 (fun k => U k ω) (k + 1)).1 = true then 1 else 0) ∧
    iIndepFun (reinfNoneInc U) P ∧ iIndepFun (fun k ω => 1 - reinfNoneInc U k ω) P ∧
    (∀ k, P {ω | reinfNoneInc U k ω = 1} = 2⁻¹ ∧ P {ω | reinfNoneInc U k ω = 0} = 2⁻¹) ∧
    (∀ k, P {ω | 1 - reinfNoneInc U k ω = 1} = 2⁻¹ ∧ P {ω | 1 - reinfNoneInc U k ω = 0} = 2⁻¹) := by
  have hI : iIndepFun (reinfNoneInc U) P :=
    hind.comp (fun _ u => if (u : ℝ) ≤ 1 / 2 then (1 : ℕ) else 0)
      (fun _ => Measurable.ite half_le_set measurable_const measurable_const)
  have h1 (k : ℕ) : {ω | reinfNoneInc U k ω = 1} = {ω | (U (k + 1) ω : ℝ) ≤ 1 / 2} := by
    ext ω; simp only [reinfNoneInc, mem_ofPred_eq]; split_ifs <;> simp_all
  have h0 (k : ℕ) : {ω | reinfNoneInc U k ω = 0} = {ω | ¬ (U (k + 1) ω : ℝ) ≤ 1 / 2} := by
    ext ω; simp only [reinfNoneInc, mem_ofPred_eq]; split_ifs <;> simp_all
  have h1' (k : ℕ) : {ω | 1 - reinfNoneInc U k ω = 1} = {ω | ¬ (U (k + 1) ω : ℝ) ≤ 1 / 2} := by
    ext ω; simp only [reinfNoneInc, mem_ofPred_eq]; split_ifs <;> simp_all
  have h0' (k : ℕ) : {ω | 1 - reinfNoneInc U k ω = 0} = {ω | (U (k + 1) ω : ℝ) ≤ 1 / 2} := by
    ext ω; simp only [reinfNoneInc, mem_ofPred_eq]; split_ifs <;> simp_all
  refine ⟨fun n ω => reinf_none_weights x0 _ n, fun n ω => ⟨reinf_none_Sα x0 U n ω,
    reinf_none_Sβ x0 U n ω⟩, fun k ω => ?_, hI,
    hI.comp (fun _ m => 1 - m) (fun _ => measurable_of_countable _), fun k => ?_, fun k => ?_⟩
  · rw [reinf_none_choice]; unfold reinfNoneInc
    by_cases h : (U (k + 1) ω : ℝ) ≤ 1 / 2 <;> simp [h]
  · rw [h1, h0]; exact ⟨reinfNone_prob_le P U hU hlaw k, reinfNone_prob_gt P U hU hlaw k⟩
  · rw [h1', h0']; exact ⟨reinfNone_prob_gt P U hU hlaw k, reinfNone_prob_le P U hU hlaw k⟩

include hU hind hlaw in
/-- Question 1(b) (lines 381–383) and solution lines 748–749 (strong law of
large numbers for i.i.d. Bernoulli variables): almost surely
`S_n(α)/n → 1/2` and `S_n(β)/n → 1/2`. -/
theorem source_exam2425_reinforcement_none_slln (x0 : Bool) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (reinfSα (reinfPath id x0 (fun k => U k ω)) n : ℝ) / n)
        atTop (𝓝 (1 / 2)) ∧
      Tendsto (fun n : ℕ => (reinfSβ (reinfPath id x0 (fun k => U k ω)) n : ℝ) / n)
        atTop (𝓝 (1 / 2)) := by
  let ξ : ℕ → Ω → ℝ := fun k ω => (reinfNoneInc U k ω : ℝ)
  have hξm (k : ℕ) : Measurable (ξ k) :=
    (measurable_of_countable (fun m : ℕ => (m : ℝ))).comp (reinfNoneInc_measurable U hU k)
  have hI : iIndepFun ξ P :=
    (hind.comp (fun _ u => if (u : ℝ) ≤ 1 / 2 then (1 : ℝ) else 0)
      (fun _ => Measurable.ite half_le_set measurable_const measurable_const)).congr
      (fun k => ae_of_all _ fun ω => by
        simp only [Function.comp_apply, ξ, reinfNoneInc]; split_ifs <;> simp)
  have hident (k : ℕ) : IdentDistrib (ξ k) (ξ 0) P P := by
        refine ⟨(hξm k).aemeasurable, (hξm 0).aemeasurable, ?_⟩
        have e (j : ℕ) : ξ j = (fun u : I => if (u : ℝ) ≤ 1 / 2 then (1 : ℝ) else 0) ∘ U (j + 1) := by
          funext ω; simp only [ξ, reinfNoneInc, Function.comp_apply]; split_ifs <;> simp
        rw [e k, e 0, ← Measure.map_map (Measurable.ite half_le_set measurable_const measurable_const)
          (hU _), ← Measure.map_map (Measurable.ite half_le_set measurable_const measurable_const)
          (hU _), (hlaw k).map_eq, (hlaw 0).map_eq]
  have hint : Integrable (ξ 0) P :=
    (integrable_const (1 : ℝ)).mono' (hξm 0).aestronglyMeasurable
      (ae_of_all _ fun ω => by simp only [ξ, reinfNoneInc]; split_ifs <;> simp)
  have hmean : P[ξ 0] = 1 / 2 := by
    have e : ξ 0 = {ω | (U 1 ω : ℝ) ≤ 1 / 2}.indicator (fun _ => (1 : ℝ)) := by
      funext ω; simp only [ξ, reinfNoneInc, Set.indicator_apply, mem_ofPred_eq]; split_ifs <;> simp
    have hs : MeasurableSet {ω | (U 1 ω : ℝ) ≤ 1 / 2} :=
      measurableSet_le (measurable_subtypeVal.comp (hU 1)) measurable_const
    rw [e, integral_indicator_const _ hs, measureReal_def,
      show P {ω | (U 1 ω : ℝ) ≤ 1 / 2} = 2⁻¹ from reinfNone_prob_le P U hU hlaw 0]
    norm_num
  have hslln := strong_law_ae ξ hint (fun i j hij => hI.indepFun hij) hident
  filter_upwards [hslln] with ω hω
  rw [hmean] at hω
  have hα : (fun n : ℕ => (reinfSα (reinfPath id x0 (fun k => U k ω)) n : ℝ) / n) =
      fun n : ℕ => (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, ξ i ω := by
    funext n; rw [reinf_none_Sα, smul_eq_mul, div_eq_inv_mul]; push_cast; rfl
  refine ⟨hα ▸ hω, ?_⟩
  have hβ : (fun n : ℕ => (reinfSβ (reinfPath id x0 (fun k => U k ω)) n : ℝ) / n) =ᶠ[atTop]
      fun n : ℕ => 1 - (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, ξ i ω := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hs := (reinfS_zero_and_sum (reinfPath id x0 (fun k => U k ω)) n).2.2
    have hs' : (reinfSβ (reinfPath id x0 (fun k => U k ω)) n : ℝ) =
        n - reinfSα (reinfPath id x0 (fun k => U k ω)) n := by
      rw [eq_sub_iff_add_eq, add_comm]; exact_mod_cast hs
    have hn' : (n : ℝ) ≠ 0 := by positivity
    rw [hs', ← congrFun hα n]; field_simp
  refine (Tendsto.congr' hβ.symm ?_)
  have := (tendsto_const_nhds (x := (1 : ℝ))).sub hω
  convert this using 2
  norm_num

/-- The increment `1_{X_{k+1}=α} - 1_{X_{k+1}=β} = ±1` of `S(α) - S(β)`. -/
def reinfNoneSign (U : ℕ → Ω → I) (k : ℕ) (ω : Ω) : ℤ :=
  if (U (k + 1) ω : ℝ) ≤ 1 / 2 then 1 else -1

theorem reinf_none_Δ_succ (x0 : Bool) (U : ℕ → Ω → I) (n : ℕ) (ω : Ω) :
    reinfΔ (reinfPath id x0 (fun k => U k ω)) (n + 1) =
      reinfΔ (reinfPath id x0 (fun k => U k ω)) n + reinfNoneSign U n ω := by
  rw [reinfΔ_succ, reinf_none_choice]; unfold reinfNoneSign
  by_cases h : (U (n + 1) ω : ℝ) ≤ 1 / 2 <;> simp [h]

theorem reinf_none_Δ (x0 : Bool) (U : ℕ → Ω → I) (n : ℕ) (ω : Ω) :
    reinfΔ (reinfPath id x0 (fun k => U k ω)) n = ∑ k ∈ Finset.range n, reinfNoneSign U k ω := by
  induction n with
  | zero => rfl
  | succ n ih => rw [reinf_none_Δ_succ, ih, Finset.sum_range_succ]

include hU hind hlaw in
/-- Question 1(c) (lines 384–385) and solution line 750 (rewriting with the
uniforms): `S(α) - S(β)` is a random walk on `ℤ` (`Δ_0 = 0`,
`Δ_{n+1} = Δ_n + η_{n+1}`) with i.i.d. increments of symmetric law on `{-1,1}`. -/
theorem source_exam2425_reinforcement_none_difference_walk (x0 : Bool) :
    (∀ n ω, reinfΔ (reinfPath id x0 (fun k => U k ω)) n = ∑ k ∈ Finset.range n, reinfNoneSign U k ω) ∧
    (∀ k ω, reinfNoneSign U k ω =
      (if (reinfPath id x0 (fun k => U k ω) (k + 1)).1 = true then 1 else 0) -
      (if (reinfPath id x0 (fun k => U k ω) (k + 1)).1 = false then 1 else 0)) ∧
    iIndepFun (reinfNoneSign U) P ∧
    (∀ k, P {ω | reinfNoneSign U k ω = 1} = 2⁻¹ ∧ P {ω | reinfNoneSign U k ω = -1} = 2⁻¹) := by
  have h1 (k : ℕ) : {ω | reinfNoneSign U k ω = 1} = {ω | (U (k + 1) ω : ℝ) ≤ 1 / 2} := by
    ext ω; simp only [reinfNoneSign, mem_ofPred_eq]; split_ifs <;> simp_all
  have h0 (k : ℕ) : {ω | reinfNoneSign U k ω = -1} = {ω | ¬ (U (k + 1) ω : ℝ) ≤ 1 / 2} := by
    ext ω; simp only [reinfNoneSign, mem_ofPred_eq]; split_ifs <;> simp_all
  refine ⟨reinf_none_Δ x0 U, fun k ω => ?_,
    hind.comp (fun _ u => if (u : ℝ) ≤ 1 / 2 then (1 : ℤ) else -1)
      (fun _ => Measurable.ite half_le_set measurable_const measurable_const), fun k => ?_⟩
  · rw [reinf_none_choice]; unfold reinfNoneSign
    simp only [one_div]
    split_ifs <;> simp_all <;> linarith
  · rw [h1, h0]; exact ⟨reinfNone_prob_le P U hU hlaw k, reinfNone_prob_gt P U hU hlaw k⟩

include hU hind hlaw in
/-- Solution lines 751–754: `Δ = S(α) - S(β)` is, on the original space, an
irreducible recurrent Markov chain (the symmetric simple walk on `ℤ`), and
almost surely every state, in particular `0`, is visited infinitely often. -/
theorem source_exam2425_reinforcement_none_recurrent_chain (x0 : Bool) :
    ∃ S : ProSto.Markov.SourceMarkovProcess Ω ℤ, S.measure = P ∧
      (∀ ω n, S.trajectory ω n = reinfΔ (reinfPath id x0 (fun k => U k ω)) n) ∧
      S.transition = ProSto.Markov.symmetricIntegerWalkKernel ∧
      S.IsIrreducible ∧ S.IsRecurrent ∧
      ∀ᵐ ω ∂P, ∀ x : ℤ, {n : ℕ | reinfΔ (reinfPath id x0 (fun k => U k ω)) n = x}.Infinite := by
  let X : ℕ → Ω → ℤ := fun n ω => reinfΔ (reinfPath id x0 (fun k => U k ω)) n
  let g : ℤ × I → ℤ := fun z => z.1 + if (z.2 : ℝ) ≤ 1 / 2 then 1 else -1
  have hg : Measurable g := measurable_from_prod_countable_right fun x =>
    show Measurable (fun u : I => x + if (u : ℝ) ≤ 1 / 2 then (1 : ℤ) else -1) from
      measurable_const.add (Measurable.ite half_le_set measurable_const measurable_const)
  have hrec (n : ℕ) (ω : Ω) : X (n + 1) ω = g (X n ω, U (n + 1) ω) := reinf_none_Δ_succ x0 U n ω
  have hX0 : X 0 = fun _ => 0 := rfl
  have h0 : IndepFun (X 0) (fun ω n => U (n + 1) ω) P := by
    rw [hX0]; exact indepFun_const_left 0 _
  have hident (n : ℕ) : IdentDistrib (U (n + 1)) (U 1) P P :=
    ⟨(hU _).aemeasurable, (hU _).aemeasurable, by rw [(hlaw n).map_eq, (hlaw 0).map_eq]⟩
  have hX0m : Measurable (X 0) := by rw [hX0]; exact measurable_const
  obtain ⟨S, hSP, htraj, -, hK⟩ := ProSto.Markov.source_random_recursion_kernel P X U g
    hX0m hg (fun n => hU (n + 1)) hrec hind hident h0
  have hK' : S.transition = ProSto.Markov.symmetricIntegerWalkKernel := by
    rw [hK]
    funext x y
    rw [ProSto.Markov.symmetricIntegerWalkKernel, ProSto.Markov.integerWalkStepKernel_diagonals]
    by_cases h1 : y - x = 1
    · have : {ω | g (x, U 1 ω) = y} = {ω | (U 1 ω : ℝ) ≤ 1 / 2} := by
        ext ω; simp only [g, mem_ofPred_eq]
        constructor
        · intro h; by_contra hc; rw [ite_eq_right hc] at h; omega
        · intro hc; rw [ite_eq_left hc]; omega
      simp only [h1, ↓reduceIte]
      rw [this, show P {ω | (U 1 ω : ℝ) ≤ 1 / 2} = 2⁻¹ from reinfNone_prob_le P U hU hlaw 0]
    · by_cases h2 : y - x = -1
      · have : {ω | g (x, U 1 ω) = y} = {ω | ¬ (U 1 ω : ℝ) ≤ 1 / 2} := by
          ext ω; simp only [g, mem_ofPred_eq]
          constructor
          · intro h hc; rw [ite_eq_left hc] at h; omega
          · intro hc; rw [ite_eq_right hc]; omega
        simp only [h1, h2, ↓reduceIte]
        rw [this, show P {ω | ¬ (U 1 ω : ℝ) ≤ 1 / 2} = 2⁻¹ from reinfNone_prob_gt P U hU hlaw 0,
          ENNReal.one_sub_inv_two]
        simp
      · have : {ω | g (x, U 1 ω) = y} = ∅ := by
          ext ω; simp only [g, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          split_ifs <;> omega
        simp only [h2, ↓reduceIte]; rw [this, measure_empty]; simp [h1]
  have hirr : S.IsIrreducible := by
    unfold ProSto.Markov.SourceMarkovProcess.IsIrreducible
    rw [hK']; exact ProSto.Markov.symmetric_integer_walk_irreducible
  have key : ∀ (K : ℤ → ℤ → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1),
      K = ProSto.Markov.symmetricIntegerWalkKernel → ProSto.Markov.CanonicalKernelRecurrent K hK := by
    rintro K hK rfl x
    exact (ProSto.Markov.sourceStateRecurrent_iff_actual_return _ hK x).mp
      (ProSto.Markov.symmetric_integer_walk_all_recurrent x)
  have hrecur : S.IsRecurrent := key _ _ hK'
  refine ⟨S, hSP, htraj, hK', hirr, hrecur, ?_⟩
  have h := ProSto.Markov.liouville_original_infinite_visits S hirr hrecur
  rw [hSP] at h
  filter_upwards [h] with ω hω x
  simpa only [htraj] using hω x

include hU hind hlaw in
/-- Question 1(d) (lines 388–390; the commented hint on lines 386–387 is not
used): almost surely `liminf_{n→∞} |S_n(α) - S_n(β)| = 0`. -/
theorem source_exam2425_reinforcement_none_liminf (x0 : Bool) :
    ∀ᵐ ω ∂P, liminf (fun n : ℕ => |(reinfΔ (reinfPath id x0 (fun k => U k ω)) n : ℝ)|) atTop = 0 := by
  obtain ⟨S, -, -, -, -, -, h⟩ := source_exam2425_reinforcement_none_recurrent_chain P U hU hind hlaw x0
  filter_upwards [h] with ω hω
  have hfreq : ∃ᶠ n in atTop, |(reinfΔ (reinfPath id x0 (fun k => U k ω)) n : ℝ)| ≤ 0 := by
    refine (Nat.frequently_atTop_iff_infinite.mpr (hω 0)).mono fun n hn => ?_
    rw [hn]; simp
  have hbdd : IsBoundedUnder (· ≥ ·) atTop
      (fun n : ℕ => |(reinfΔ (reinfPath id x0 (fun k => U k ω)) n : ℝ)|) :=
    isBoundedUnder_of ⟨0, fun n => abs_nonneg _⟩
  apply le_antisymm (liminf_le_of_frequently_le hfreq hbdd)
  apply le_liminf_of_le ?_ (Eventually.of_forall fun n => abs_nonneg _)
  refine ⟨0, fun a ha => ?_⟩
  obtain ⟨n, hn1, hn2⟩ := (hfreq.and_eventually (eventually_map.mp ha)).exists
  linarith

end Laws

end ProSto.Martingales
