import ProSto.Conditioning.GaltonWatsonNormalizedMartingale
import ProSto.Conditioning.GaltonWatsonMarkovTransition
import ProSto.Markov.SourceMarkovProcessLawTransfer
import ProSto.Markov.PositiveEdgeEmpiricalFrequencies
import ProSto.Markov.MarkovGeneratorFullSourceTheorem
import Mathlib.Probability.Independence.Integration

/-! The Galton–Watson population chain and the two martingales of the
referenced model, `ch-markov.tex` lines 549–552, `ch-martingales.tex` lines 273–285. -/

open MeasureTheory ProbabilityTheory ProSto.Conditioning
open scoped ENNReal ProbabilityTheory
noncomputable section
namespace ProSto.Markov

local notation "Row" => ℕ → ℕ

/-- Row zero stores the initial count in its first coordinate; row n+1
supplies the offspring for the population at time n. -/
def branchingPopulation (v : ℕ → Row) : ℕ → ℕ
  | 0 => v 0 0
  | n+1 => galtonWatsonNextPopulation (branchingPopulation v n) (v (n+1))

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma pathMeasurable (V : ℕ → Ω → Row) (hm : ∀ j, Measurable (V j)) (k : ℕ) :
    Measurable (fun ω => branchingPopulation (fun j => V j ω) k) := by
  induction k with
  | zero => exact (measurable_pi_apply 0).comp (hm 0)
  | succ k ih => exact galtonWatsonNextPopulation_measurable.comp (ih.prodMk (hm (k+1)))

private lemma pathCongr (v w : ℕ → Row) (k : ℕ) (h : ∀ j ≤ k, v j = w j) :
    branchingPopulation v k = branchingPopulation w k := by
  induction k with
  | zero => exact congrFun (h 0 le_rfl) 0
  | succ k ih => rw [branchingPopulation, branchingPopulation, ih (fun j hj => h j (by omega)), h (k+1) le_rfl]

private lemma historyIndep (P : Measure Ω) (V : ℕ → Ω → Row)
    (hm : ∀ j, Measurable (V j)) (hi : iIndepFun V P) (n : ℕ) :
    IndepFun (fun ω (i : Fin (n+1)) => branchingPopulation (fun j => V j ω) i.val) (V (n+1)) P := by
  let J : Finset ℕ := {n+1}
  let v (j : ℕ) (u : Finset.range (n+1) → Row) :=
    if h : j ∈ Finset.range (n+1) then u ⟨j,h⟩ else 0
  have hv (j : ℕ) : Measurable (v j) := by
    by_cases h : j ∈ Finset.range (n+1)
    · simpa only [v, h, ↓reduceDIte] using
        (measurable_pi_apply (X := fun _ : Finset.range (n+1) => Row) (⟨j,h⟩ : Finset.range (n+1)))
    · simp only [v,h,↓reduceDIte]; exact measurable_const
  let f := fun u (i : Fin (n+1)) => branchingPopulation (fun j => v j u) i.val
  let t : J := ⟨n+1, Finset.mem_singleton_self _⟩
  have hf : Measurable f := measurable_pi_iff.mpr (fun i => pathMeasurable v hv i.val)
  have h := (hi.indepFun_finset (Finset.range (n+1)) J (by simp [J]) hm).comp hf (measurable_pi_apply t)
  have he (ω : Ω) (i : Fin (n+1)) :
      branchingPopulation (fun j => v j (fun l => V l ω)) i.val = branchingPopulation (fun j => V j ω) i.val :=
    pathCongr _ _ _ (fun j hj => by simp only [v, Finset.mem_range.mpr (by omega : j < n+1), ↓reduceDIte])
  simpa only [Function.comp_def, f, he] using h

private lemma prefixMeasurable (z : ℕ) : Measurable (galtonWatsonNextPopulation z) :=
  galtonWatsonNextPopulation_measurable.comp (measurable_const.prodMk measurable_id)

private lemma historyProbability (P : Measure Ω) (μ : Measure ℕ) (V : ℕ → Ω → Row)
    (hm : ∀ j, Measurable (V j)) (hi : iIndepFun V P)
    (hu : ∀ j : ℕ, HasLaw (V (j+1)) (galtonWatsonOffspringRowLaw μ) P)
    (n : ℕ) (a : Fin (n+1) → ℕ) (y : ℕ) :
    let Z := fun k ω => branchingPopulation (fun j => V j ω) k
    P {ω | (∀ i : Fin (n+1), Z i.val ω = a i) ∧ Z (n+1) ω = y} =
      P {ω | ∀ i : Fin (n+1), Z i.val ω = a i} * galtonWatsonTransitionMeasure μ (a (Fin.last n)) {y} := by
  let Z := fun k ω => branchingPopulation (fun j => V j ω) k
  let z := a (Fin.last n)
  let B := galtonWatsonNextPopulation z ⁻¹' {y}
  have hB : MeasurableSet B := prefixMeasurable z (measurableSet_singleton y)
  have h := (historyIndep P V hm hi n).measure_inter_preimage_eq_mul {a} B (measurableSet_singleton a) hB
  have hnext : P (V (n+1) ⁻¹' B) = galtonWatsonTransitionMeasure μ z {y} := by
    rw [← Measure.map_apply (hm _) hB, (hu n).map_eq, galtonWatsonTransitionMeasure,
      Measure.map_apply (prefixMeasurable z) (measurableSet_singleton y)]
  rw [hnext] at h
  convert h using 2
  · ext ω
    change (_ ∧ Z (n+1) ω = y) ↔ (fun i : Fin (n+1) => Z i.val ω) = a ∧ galtonWatsonNextPopulation z (V (n+1) ω) = y
    rw [funext_iff]
    exact and_congr_right fun ha => by
      have he : Z n ω = z := ha (Fin.last n)
      change galtonWatsonNextPopulation (Z n ω) _ = y ↔ _
      rw [he]
  · congr 1
    ext ω
    exact funext_iff.symm

/-- For an independent initial count and iid offspring, the primitive
Markov chain is the actual population process on the original space. -/
theorem galtonWatson_original_markov_chain (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℕ) [IsProbabilityMeasure μ] (V : ℕ → Ω → Row)
    (hm : ∀ j, Measurable (V j)) (hi : iIndepFun V P)
    (hu : ∀ j : ℕ, HasLaw (V (j+1)) (galtonWatsonOffspringRowLaw μ) P) :
    ∃ S : SourceMarkovProcess Ω ℕ, S.measure = P ∧ S.trajectory = (fun ω => branchingPopulation (fun j => V j ω)) ∧
      (∀ ω, S.trajectory ω 0 = V 0 ω 0) ∧
      (∀ n ω, S.trajectory ω (n+1) = ∑ k ∈ Finset.range (S.trajectory ω n), V (n+1) ω k) ∧
      S.transition = (fun z y => galtonWatsonTransitionMeasure μ z {y}) := by
  let Z := fun k ω => branchingPopulation (fun j => V j ω) k
  let ν := P.map (Z 0)
  have hν : IsProbabilityMeasure ν := ⟨by simp [ν]⟩
  let S := sourceMarkovProcess_of_markov_condition Z (pathMeasurable V hm) P inferInstance
    (fun x => ν {x}) (probabilityMeasure_atom_sum _ hν) (fun z y => galtonWatsonTransitionMeasure μ z {y})
    (fun z => probabilityMeasure_atom_sum _ (galtonWatsonTransitionMeasure_probability μ z))
    (fun x => (Measure.map_apply (pathMeasurable V hm 0) (measurableSet_singleton x)).symm)
    (fun n a y hpos => by
      rw [historyProbability P μ V hm hi hu n a y, mul_comm, ENNReal.mul_div_cancel_right hpos (measure_ne_top _ _)])
  exact ⟨S, rfl, rfl, fun _ => rfl, fun _ _ => rfl, rfl⟩

private lemma rowEquality (S : SourceMarkovProcess Ω ℕ) (μ : Measure ℕ)
    (hK : ∀ z y, S.transition z y = galtonWatsonTransitionMeasure μ z {y}) (z : ℕ) :
    transitionRowMeasure S.transition z = galtonWatsonTransitionMeasure μ z := by
  apply Measure.ext_of_singleton
  intro y
  rw [source_transitionRowMeasure_singleton, hK]

private lemma prefixLaw (μ : Measure ℕ) (z : ℕ) :
    HasLaw (galtonWatsonNextPopulation z) (galtonWatsonTransitionMeasure μ z) (galtonWatsonOffspringRowLaw μ) :=
  ⟨(prefixMeasurable z).aemeasurable, rfl⟩

private lemma evalLaw (μ : Measure ℕ) [IsProbabilityMeasure μ] (k : ℕ) :
    HasLaw (fun r : Row => r k) μ (galtonWatsonOffspringRowLaw μ) :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) k).hasLaw

/-- The offspring generating function is raised to the current population
power in a single transition, including an empty generation. -/
theorem galtonWatson_pgf_row (μ : Measure ℕ) [IsProbabilityMeasure μ] (ρ : unitInterval) (z : ℕ) :
    (∫ y, (ρ : ℝ)^y ∂galtonWatsonTransitionMeasure μ z) = (∫ y, (ρ : ℝ)^y ∂μ)^z := by
  let g := fun y : ℕ => (ρ : ℝ)^y
  let Q := galtonWatsonOffspringRowLaw μ
  have hi : iIndepFun (fun j (r : Row) => r j) Q :=
    iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)
  let J := Finset.range z
  have hsub := (iIndepFun_iff_finset.mp hi) J
  have hp := hsub.integral_fun_prod_comp (fun j => (measurable_pi_apply (j : ℕ)).aemeasurable)
    (f := fun _ => g) (fun _ => (measurable_of_countable g).aestronglyMeasurable)
  rw [← (prefixLaw μ z).integral_comp (f := g) (measurable_of_countable g).aestronglyMeasurable]
  change (∫ r, (ρ : ℝ) ^ (∑ k ∈ Finset.range z, r k) ∂Q) = _
  have he (r : Row) : (ρ : ℝ) ^ (∑ k ∈ Finset.range z, r k) = ∏ j : J, g (r j) := by
    rw [Finset.prod_pow_eq_pow_sum, Finset.sum_coe_sort]
  calc
    _ = ∫ r, ∏ j : J, g (r j) ∂Q := integral_congr_ae (Filter.Eventually.of_forall he)
    _ = ∏ j : J, ∫ r : Row, g (r j) ∂Q := hp
    _ = ∏ _j : J, (∫ y, g y ∂μ) := Finset.prod_congr rfl fun j _ =>
      (evalLaw μ j).integral_comp (measurable_of_countable g).aestronglyMeasurable
    _ = _ := by simp [J,g]

/-- Every fixed point in [0,1] of the offspring generating function gives
the bounded martingale ρ raised to the current population size. -/
theorem galtonWatson_fixed_point_martingale (S : SourceMarkovProcess Ω ℕ)
    (μ : Measure ℕ) [IsProbabilityMeasure μ] (hK : ∀ z y, S.transition z y = galtonWatsonTransitionMeasure μ z {y})
    (ρ : unitInterval) (hρ : (∫ y, (ρ : ℝ)^y ∂μ) = ρ) :
    Martingale (fun n ω => (ρ : ℝ)^(S.trajectory ω n)) (sourceMarkovProcessFiltration S) S.measure := by
  let := S.probability
  let g := fun y : ℕ => (ρ : ℝ)^y
  have hf (n : ℕ) : Integrable g (sourceMarkovMarginalLaw S n) := by
    rw [sourceMarkovMarginalLaw_eq_actual]
    exact (integrable_const (1 : ℝ)).mono' (measurable_of_countable g).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => (Real.norm_of_nonneg (pow_nonneg ρ.2.1 z)).le.trans
        (pow_le_one₀ ρ.2.1 ρ.2.2))
  apply (markovGenerator_full_source_theorem S g hf).2.2.2.2.1
  intro z
  change (∫ y, (ρ : ℝ)^y ∂transitionRowMeasure S.transition z) = _
  rw [rowEquality S μ hK, galtonWatson_pgf_row, hρ]

private lemma rowMoment (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ : Integrable (Nat.cast : ℕ → ℝ) μ) (z : ℕ) :
    Integrable (Nat.cast : ℕ → ℝ) (galtonWatsonTransitionMeasure μ z) ∧
      (∫ y, (y : ℝ) ∂galtonWatsonTransitionMeasure μ z) = z * galtonWatsonOffspringMean μ := by
  let Q := galtonWatsonOffspringRowLaw μ
  have hc (k : ℕ) : Integrable (fun r : Row => (r k : ℝ)) Q := (evalLaw μ k).integrable_comp hμ
  have he (r : Row) : (galtonWatsonNextPopulation z r : ℝ) = ∑ k ∈ Finset.range z, (r k : ℝ) := by
    simp [galtonWatsonNextPopulation]
  constructor
  · apply (integrable_map_measure (measurable_of_countable (Nat.cast : ℕ → ℝ)).aestronglyMeasurable
      (prefixMeasurable z).aemeasurable).mpr
    exact (integrable_finsetSum _ (fun k _ => hc k)).congr (Filter.Eventually.of_forall fun r => (he r).symm)
  · rw [← (prefixLaw μ z).integral_comp (measurable_of_countable (Nat.cast : ℕ → ℝ)).aestronglyMeasurable]
    change (∫ r, (galtonWatsonNextPopulation z r : ℝ) ∂Q) = _
    simp_rw [he]
    rw [integral_finsetSum _ (fun k _ => hc k)]
    have hcmean (k : ℕ) : (∫ r : Row, (r k : ℝ) ∂Q) = galtonWatsonOffspringMean μ :=
      (evalLaw μ k).integral_comp hμ.aestronglyMeasurable
    simp [hcmean]

private lemma populationIntegrable (S : SourceMarkovProcess Ω ℕ) (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ : Integrable (Nat.cast : ℕ → ℝ) μ)
    (hK : ∀ z y, S.transition z y = galtonWatsonTransitionMeasure μ z {y})
    (h0 : Integrable (fun ω => (S.trajectory ω 0 : ℝ)) S.measure) (n : ℕ) :
    Integrable (fun ω => (S.trajectory ω n : ℝ)) S.measure := by
  let := S.probability
  induction n with
  | zero => exact h0
  | succ n ih =>
    let H := generalPathPrefix S.trajectory n
    have hH : Measurable H := measurable_pi_iff.mpr fun i => sourceMarkovProcess_coordinate_measurable S i.val
    let F := fun q : (Fin (n+1) → ℕ) × ℕ => (q.2 : ℝ)
    have hF : Measurable F := (measurable_of_countable _)
    have hr (a : Fin (n+1) → ℕ) :
        sourceHistoryTransitionKernel S n a = galtonWatsonTransitionMeasure μ (a (Fin.last n)) :=
      rowEquality S μ hK _
    have hprod : Integrable F (S.measure.map H ⊗ₘ sourceHistoryTransitionKernel S n) := by
      apply (Measure.integrable_compProd_iff hF.aestronglyMeasurable).mpr
      constructor
      · exact Filter.Eventually.of_forall fun a => by rw [hr]; exact (rowMoment μ hμ _).1
      · have he (a : Fin (n+1) → ℕ) : (∫ y, ‖F (a,y)‖ ∂sourceHistoryTransitionKernel S n a) =
            (a (Fin.last n) : ℝ) * galtonWatsonOffspringMean μ := by
          simp only [F, Real.norm_of_nonneg (Nat.cast_nonneg _), hr, (rowMoment μ hμ _).2]
        simp_rw [he]
        apply (integrable_map_measure (measurable_of_countable _).aestronglyMeasurable hH.aemeasurable).mpr
        exact ih.mul_const _
    rw [← sourceMarkovProcess_history_next_law S n] at hprod
    exact hprod.comp_measurable (hH.prodMk (sourceMarkovProcess_coordinate_measurable S (n+1)))

private lemma nextMean (S : SourceMarkovProcess Ω ℕ) (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ : Integrable (Nat.cast : ℕ → ℝ) μ)
    (hK : ∀ z y, S.transition z y = galtonWatsonTransitionMeasure μ z {y})
    (h0 : Integrable (fun ω => (S.trajectory ω 0 : ℝ)) S.measure) (n : ℕ) :
    S.measure[(fun ω => (S.trajectory ω (n+1) : ℝ)) | sourceMarkovProcessFiltration S n] =ᵐ[S.measure]
      fun ω => (S.trajectory ω n : ℝ) * galtonWatsonOffspringMean μ := by
  have h := sourceMarkovProcess_condExp_integrable_next S n (Nat.cast : ℕ → ℝ)
    (populationIntegrable S μ hμ hK h0 (n+1))
  have he (z : ℕ) : sourceMarkovTransitionAverage S (Nat.cast : ℕ → ℝ) z = z * galtonWatsonOffspringMean μ := by
    rw [sourceMarkovTransitionAverage, rowEquality S μ hK, (rowMoment μ hμ z).2]
  simpa only [he] using h

/-- With an integrable independent initial count and positive finite offspring
mean, the population normalized by the mean to the power n is a martingale. -/
theorem galtonWatson_normalized_chain_martingale (S : SourceMarkovProcess Ω ℕ)
    (μ : Measure ℕ) [IsProbabilityMeasure μ] (hμ : Integrable (Nat.cast : ℕ → ℝ) μ)
    (hK : ∀ z y, S.transition z y = galtonWatsonTransitionMeasure μ z {y})
    (h0 : Integrable (fun ω => (S.trajectory ω 0 : ℝ)) S.measure) (hm : 0 < galtonWatsonOffspringMean μ) :
    Martingale (fun n ω => (S.trajectory ω n : ℝ) / galtonWatsonOffspringMean μ ^ n)
      (sourceMarkovProcessFiltration S) S.measure := by
  let := S.probability
  let m := galtonWatsonOffspringMean μ
  let Z := fun n ω => (S.trajectory ω n : ℝ)
  have hg (n : ℕ) : Measurable[sourceMarkovProcessFiltration S n] (Z n) :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (sourceMarkovProcess_coordinate_adapted S n)
  apply martingale_nat (fun n => ((hg n).div_const _).stronglyMeasurable)
    (fun n => (populationIntegrable S μ hμ hK h0 n).div_const _)
  intro n
  have he : (fun ω => Z (n+1) ω / m^(n+1)) = (m^(n+1))⁻¹ • Z (n+1) := by
    ext ω
    simp [div_eq_mul_inv, mul_comm]
  change (fun ω => Z n ω / m^n) =ᵐ[S.measure]
    S.measure[(fun ω => Z (n+1) ω / m^(n+1)) | sourceMarkovProcessFiltration S n]
  rw [he]
  have hc := condExp_smul (μ := S.measure) (m^(n+1))⁻¹ (Z (n+1)) (sourceMarkovProcessFiltration S n)
  filter_upwards [hc, nextMean S μ hμ hK h0 n] with ω hs ht
  rw [hs]
  change Z n ω / m^n = (m^(n+1))⁻¹ * _
  rw [ht, pow_succ]
  change Z n ω / m^n = (m^n * m)⁻¹ * (Z n ω * m)
  field_simp [show m ≠ 0 from hm.ne']

/-- The raw noncritical population fails to be a martingale as soon as
the initial population has a positive chance of being nonempty. -/
theorem galtonWatson_noncritical_population_not_martingale (S : SourceMarkovProcess Ω ℕ)
    (μ : Measure ℕ) [IsProbabilityMeasure μ] (hμ : Integrable (Nat.cast : ℕ → ℝ) μ)
    (hK : ∀ z y, S.transition z y = galtonWatsonTransitionMeasure μ z {y})
    (h0 : Integrable (fun ω => (S.trajectory ω 0 : ℝ)) S.measure)
    (hne : galtonWatsonOffspringMean μ ≠ 1) (hstart : ¬ ∀ᵐ ω ∂S.measure, S.trajectory ω 0 = 0) :
    ¬ Martingale (fun n ω => (S.trajectory ω n : ℝ)) (sourceMarkovProcessFiltration S) S.measure := by
  intro hmart
  apply hstart
  have he := (nextMean S μ hμ hK h0 0).symm.trans (hmart.condExp_ae_eq (Nat.zero_le 1))
  filter_upwards [he] with ω h
  change (S.trajectory ω 0 : ℝ) * galtonWatsonOffspringMean μ = (S.trajectory ω 0 : ℝ) at h
  by_contra hn
  exact hne ((mul_eq_left₀ (Nat.cast_ne_zero.mpr hn)).mp h)

/-- The nonemptiness condition is needed for the distinction from the
normalized martingale: an empty initial generation stays empty forever. -/
theorem branchingPopulation_empty_start (v : ℕ → Row) (h : v 0 0 = 0) (n : ℕ) :
    branchingPopulation v n = 0 := by
  induction n with
  | zero => exact h
  | succ n ih => simp [branchingPopulation, ih, galtonWatsonNextPopulation]

/-- Every probability law on initial counts can be realized independently of
all offspring rows; on this space the primitive chain has the literal recursion. -/
theorem galtonWatson_iid_chain_realization (ν μ : Measure ℕ) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    ∃ S : SourceMarkovProcess (ℕ → Row) ℕ, S.initialLaw = (fun z => ν {z}) ∧
      S.trajectory = branchingPopulation ∧ S.transition = (fun z y => galtonWatsonTransitionMeasure μ z {y}) ∧
      iIndepFun (fun (j : ℕ) (v : ℕ → Row) => v j) S.measure ∧
      (∀ j : ℕ, HasLaw (fun v : ℕ → Row => v (j+1)) (galtonWatsonOffspringRowLaw μ) S.measure) := by
  let m := fun j : ℕ => if j = 0 then ν.map (fun z (_ : ℕ) => z) else galtonWatsonOffspringRowLaw μ
  have mprob (j : ℕ) : IsProbabilityMeasure (m j) := by
    by_cases hj : j = 0
    · simp only [m, hj, ↓reduceIte]
      exact Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable |>.2 inferInstance
    · simpa [m,hj] using galtonWatson_rowLaw_probability μ
  let P := Measure.infinitePi m
  let V := fun (j : ℕ) (v : ℕ → Row) => v j
  have hi : iIndepFun V P := iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)
  have hu (j : ℕ) : HasLaw (V (j+1)) (galtonWatsonOffspringRowLaw μ) P := by
    simpa [m,V] using (measurePreserving_eval_infinitePi m (j+1)).hasLaw
  have hinit : P.map (fun v : ℕ → Row => v 0 0) = ν := by
    change P.map ((fun r : Row => r 0) ∘ (fun v : ℕ → Row => v 0)) = ν
    rw [← Measure.map_map (measurable_pi_apply _) (measurable_pi_apply _), Measure.infinitePi_map_eval]
    simp only [m, ↓reduceIte, Measure.map_map (measurable_pi_apply 0) (measurable_of_countable _)]
    exact Measure.map_id
  obtain ⟨S, hP, ht, h0, _, hK⟩ :=
    galtonWatson_original_markov_chain P μ V (fun j => measurable_pi_apply j) hi hu
  refine ⟨S, funext fun z => ?_, ht, hK, hP.symm ▸ hi, hP.symm ▸ hu⟩
  rw [← S.initial_atom, hP]
  simp only [h0]
  exact ((Measure.map_apply ((measurable_pi_apply 0).comp (measurable_pi_apply 0))
    (measurableSet_singleton z)).symm.trans (congrArg (fun m' : Measure ℕ => m' {z}) hinit))

end ProSto.Markov
