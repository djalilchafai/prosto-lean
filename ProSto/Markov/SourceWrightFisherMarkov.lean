import ProSto.Markov.SourceMarkovProcessLawTransfer
import ProSto.Markov.PositiveEdgeEmpiricalFrequencies
import ProSto.Markov.MarkovGeneratorFullSourceTheorem
import Mathlib.Probability.Distributions.Binomial
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Probability.Independence.InfinitePi

/-! Wright–Fisher resampling from fresh uniform coordinates,
`ch-markov.tex` lines 541–544 and `ch-martingales.tex` lines 250–259. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
noncomputable section
namespace ProSto.Markov

variable {N : ℕ} [NeZero N]
local notation "State" => Fin (N+1)
local notation "Row" => (Fin N → unitInterval)

def wrightFisherFrequency (x : State) : unitInterval :=
  ⟨(x.val : ℝ) / N, by positivity,
    (div_le_one (Nat.cast_pos.mpr <| NeZero.pos N)).mpr (by exact_mod_cast (show x.val ≤ N by omega))⟩

/-- Count the uniforms at or below the current frequency. -/
def wrightFisherUpdate (x : State) (u : Row) : State :=
  ⟨(Finset.univ.filter (fun i => u i ≤ wrightFisherFrequency x)).card,
    by have h := Finset.card_filter_le (s := (Finset.univ : Finset (Fin N)))
           (p := fun i => u i ≤ wrightFisherFrequency x)
       simpa using Nat.lt_succ_of_le h⟩

private lemma measurable_update (x : State) : Measurable (wrightFisherUpdate x) := by
  have h : Measurable (fun u : Row => (wrightFisherUpdate x u).val) := by
    simp only [wrightFisherUpdate, Finset.card_filter]
    apply Finset.measurable_fun_sum
    intro i _
    exact Measurable.ite (measurableSet_le (measurable_pi_apply i) measurable_const)
      measurable_const measurable_const
  apply measurable_to_countable'
  intro y
  exact (show (wrightFisherUpdate x) ⁻¹' {y} = (fun u => (wrightFisherUpdate x u).val) ⁻¹' {y.val}
    from Set.ext fun _ => Fin.val_inj.symm) ▸ (h (measurableSet_singleton y.val))

def wrightFisherRow (x : State) : Measure State :=
  (Measure.pi (fun _ : Fin N => (volume : Measure unitInterval))).map (wrightFisherUpdate x)

private instance rowProbability (x : State) : IsProbabilityMeasure (wrightFisherRow x) :=
  ⟨by simp [wrightFisherRow, Measure.map_apply (measurable_update x)]⟩

private lemma threshold_measurable (p : unitInterval) : Measurable (fun u : unitInterval => u ≤ p) := by
  apply measurable_to_prop
  rw [Set.preimage_singleton_true]
  exact measurableSet_Iic (a := p)

private lemma threshold_law (p : unitInterval) :
    (volume : Measure unitInterval).map (fun u => u ≤ p) = Ber(True, False, p) := by
  apply Measure.ext_of_singleton
  intro b
  rw [Measure.map_apply (threshold_measurable p) (measurableSet_singleton _)]
  by_cases hb : b
  · rw [eq_true hb, Set.preimage_singleton_true]
    change volume (Iic p) = _
    rw [unitInterval.volume_Iic, bernoulliMeasure_apply_of_mem_of_notMem p
      (measurableSet_singleton _) (by simp) (by simp)]
    exact @ENNReal.ofReal_coe_nnreal (unitInterval.toNNReal p)
  · rw [eq_false hb]
    have he : (fun u : unitInterval => u ≤ p) ⁻¹' {False} = Ioi p := by
      ext; simp
    rw [he, unitInterval.volume_Ioi, bernoulliMeasure_apply_of_notMem_of_mem p
      (measurableSet_singleton _) (by simp) (by simp)]
    exact @ENNReal.ofReal_coe_nnreal (unitInterval.toNNReal (unitInterval.symm p))

/-- Counting the independent threshold trials gives the binomial law,
including the two absorbing boundary frequencies. -/
theorem wrightFisherRow_binomial (x : State) :
    (wrightFisherRow x).map Fin.val = Bin(N, wrightFisherFrequency x) := by
  classical
  let p := wrightFisherFrequency x
  let T := fun (u : Row) (i : Fin N) => u i ≤ p
  let A := fun (b : Fin N → Prop) => {i | b i}
  let μ := Measure.pi (fun _ : Fin N => (volume : Measure unitInterval))
  have hT : Measurable T := measurable_pi_iff.mpr fun i => (threshold_measurable p).comp (measurable_pi_apply i)
  have hA : Measurable A := MeasurableEquiv.setOfPred.measurable
  have hbits : μ.map T = Measure.infinitePi (fun _ : Fin N => Ber(True, False, p)) := by
    unfold μ T
    rw [← Measure.infinitePi_eq_pi, Measure.infinitePi_map_pi (f := fun _ : Fin N => fun u : unitInterval => u ≤ p)
      _ (fun _ => threshold_measurable p), threshold_law]
  have hset : (μ.map T).map A = setBer((univ : Set (Fin N)), p) := by
    rw [hbits, setBernoulli_eq_map]
    simp [A]
  have he (u : Row) : (A (T u)).ncard = (wrightFisherUpdate x u).val := by
    change (A (T u)).ncard = (Finset.univ.filter (fun i => u i ≤ wrightFisherFrequency x)).card
    rw [← Set.ncard_coe_finset]
    congr 1
    ext i
    simp [A,T,p]
  have heq : (wrightFisherRow x).map Fin.val = (setBer((univ : Set (Fin N)), p)).map Set.ncard := by
    rw [← hset, Measure.map_map (measurable_of_countable Set.ncard) hA,
      Measure.map_map ((measurable_of_countable Set.ncard).comp hA) hT, wrightFisherRow,
      Measure.map_map (measurable_of_countable Fin.val) (measurable_update x)]
    exact congrArg (fun g => μ.map g) (funext fun u => (he u).symm)
  rw [heq]
  apply Measure.ext_of_singleton
  intro y
  rw [map_ncard_setBernoulli_singleton (Set.finite_univ) p, binomial_singleton]
  simp [p]

/-- The initial count at index zero and the uniform rows at positive indices
have different state spaces. This indexing lets independence include the
initial state without imposing any restriction on its distribution. -/
def WrightFisherDriver (N : ℕ) : ℕ → Type
  | 0 => Fin (N+1)
  | _+1 => Fin N → unitInterval

instance (N j : ℕ) : MeasurableSpace (WrightFisherDriver N j) :=
  match j with
  | 0 => inferInstanceAs (MeasurableSpace (Fin (N+1)))
  | _+1 => inferInstanceAs (MeasurableSpace (Fin N → unitInterval))

private def driverDefault (N : ℕ) (j : ℕ) : WrightFisherDriver N j :=
  match j with
  | 0 => (0 : Fin (N+1))
  | _+1 => fun _ => 0

def wrightFisherPath (v : (j : ℕ) → WrightFisherDriver N j) : ℕ → State
  | 0 => v 0
  | j+1 => wrightFisherUpdate (wrightFisherPath v j) (v (j+1))

private lemma pathMeasurable {Ω : Type*} [MeasurableSpace Ω]
    (V : (j : ℕ) → Ω → WrightFisherDriver N j) (hm : ∀ j, Measurable (V j)) (k : ℕ) :
    Measurable (fun ω => wrightFisherPath (fun j => V j ω) k) := by
  induction k with
  | zero => exact hm 0
  | succ k ih =>
    have h : Measurable (fun z : State × Row => wrightFisherUpdate z.1 z.2) :=
      measurable_from_prod_countable_right measurable_update
    have he : (fun ω => wrightFisherPath (fun j => V j ω) (k+1)) =
        fun ω => wrightFisherUpdate (wrightFisherPath (fun j => V j ω) k) (V (k+1) ω) := by
      funext ω; rw [wrightFisherPath]
    rw [he]
    have hp : Measurable (fun ω => (wrightFisherPath (fun j => V j ω) k, V (k+1) ω)) :=
      ih.prodMk (hm (k+1))
    exact Measurable.comp (g := fun z : State × Row => wrightFisherUpdate z.1 z.2)
      (f := fun ω => (wrightFisherPath (fun j => V j ω) k, V (k+1) ω)) h hp

private lemma pathCongr (v w : (j : ℕ) → WrightFisherDriver N j) (k : ℕ)
    (h : ∀ j ≤ k, v j = w j) : wrightFisherPath v k = wrightFisherPath w k := by
  induction k with
  | zero => exact h 0 le_rfl
  | succ k ih => rw [wrightFisherPath, wrightFisherPath, ih (fun j hj => h j (by omega)), h (k+1) le_rfl]

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma history_next_indep (μ : Measure Ω) (V : (j : ℕ) → Ω → WrightFisherDriver N j)
    (hm : ∀ j, Measurable (V j)) (hi : iIndepFun V μ) (n : ℕ) :
    IndepFun (fun ω (i : Fin (n+1)) => wrightFisherPath (fun j => V j ω) i.val) (V (n+1)) μ := by
  let J : Finset ℕ := {n+1}
  let v (j : ℕ) (u : (i : Finset.range (n+1)) → WrightFisherDriver N i) : WrightFisherDriver N j :=
    if h : j ∈ Finset.range (n+1) then u ⟨j,h⟩ else driverDefault N j
  have hv (j : ℕ) : Measurable (v j) := by
    by_cases h : j ∈ Finset.range (n+1)
    · simpa only [v, h, ↓reduceDIte] using (measurable_pi_apply (X := fun i : Finset.range (n+1) => WrightFisherDriver N i) (⟨j,h⟩ : Finset.range (n+1)))
    · simp only [v, h, ↓reduceDIte]; exact measurable_const
  let f := fun u (i : Fin (n+1)) => wrightFisherPath (fun j => v j u) i.val
  let t : J := ⟨n+1, Finset.mem_singleton_self _⟩
  have hind := hi.indepFun_finset (Finset.range (n+1)) J (by simp [J]) hm
  have hf : Measurable f := measurable_pi_iff.mpr (fun i => pathMeasurable v hv i.val)
  have h := hind.comp hf (measurable_pi_apply t)
  have he (ω : Ω) (i : Fin (n+1)) :
      wrightFisherPath (fun j => v j (fun l => V l ω)) i.val =
      wrightFisherPath (fun j => V j ω) i.val :=
    pathCongr _ _ _ (fun j hj => by simp only [v, Finset.mem_range.mpr (by omega : j < n+1), ↓reduceDIte])
  simpa only [Function.comp_def, f, he] using h

private lemma historyProbability (μ : Measure Ω) (V : (j : ℕ) → Ω → WrightFisherDriver N j)
    (hm : ∀ j, Measurable (V j)) (hi : iIndepFun V μ)
    (hu : ∀ j : ℕ, HasLaw (V (j+1)) (Measure.pi (fun _ : Fin N => (volume : Measure unitInterval))) μ)
    (n : ℕ) (a : Fin (n+1) → State) (y : State) :
    let X := fun k ω => wrightFisherPath (fun j => V j ω) k
    μ {ω | (∀ i : Fin (n+1), X i.val ω = a i) ∧ X (n+1) ω = y} =
      μ {ω | ∀ i : Fin (n+1), X i.val ω = a i} * wrightFisherRow (a (Fin.last n)) {y} := by
  let X := fun k ω => wrightFisherPath (fun j => V j ω) k
  let x := a (Fin.last n)
  let B := wrightFisherUpdate x ⁻¹' {y}
  have hB : MeasurableSet B := measurable_update x (measurableSet_singleton y)
  have h := (history_next_indep μ V hm hi n).measure_inter_preimage_eq_mul {a} B
    (measurableSet_singleton a) hB
  have hnext : μ (V (n+1) ⁻¹' B) = wrightFisherRow x {y} := by
    have hU : HasLaw (V (n+1) : Ω → Row) (Measure.pi (fun _ : Fin N => (volume : Measure unitInterval))) μ := hu n
    calc
      _ = (μ.map (V (n+1) : Ω → Row)) B := (Measure.map_apply (hm (n+1)) hB).symm
      _ = (Measure.pi (fun _ : Fin N => (volume : Measure unitInterval))) B :=
        congrArg (fun ν : Measure Row => ν B) hU.map_eq
      _ = _ := (Measure.map_apply (measurable_update x) (measurableSet_singleton y)).symm
  rw [hnext] at h
  convert h using 2
  · ext ω
    change ((_ ∧ X (n+1) ω = y) ↔ (fun i : Fin (n+1) => X i.val ω) = a ∧ wrightFisherUpdate x (V (n+1) ω) = y)
    rw [funext_iff]
    exact and_congr_right fun ha => by
      have he : X n ω = x := ha (Fin.last n)
      change wrightFisherUpdate (X n ω) _ = y ↔ _
      rw [he]
  · congr 1
    ext ω
    exact funext_iff.symm

/-- The resampling recursion on its original probability space has homogeneous
Markov rows, for every initial law independent of the new uniform rows. -/
theorem wrightFisher_original_chain (μ : Measure Ω) [IsProbabilityMeasure μ]
    (V : (j : ℕ) → Ω → WrightFisherDriver N j) (hm : ∀ j, Measurable (V j))
    (hi : iIndepFun V μ)
    (hu : ∀ j : ℕ, HasLaw (V (j+1)) (Measure.pi (fun _ : Fin N => (volume : Measure unitInterval))) μ) :
    ∃ S : SourceMarkovProcess Ω State, S.measure = μ ∧
      S.trajectory = (fun ω => wrightFisherPath (fun j => V j ω)) ∧
      (∀ ω, S.trajectory ω 0 = V 0 ω) ∧
      (∀ n ω, S.trajectory ω (n+1) = wrightFisherUpdate (S.trajectory ω n) (V (n+1) ω)) ∧
      S.transition = (fun x y => wrightFisherRow x {y}) := by
  let X := fun k ω => wrightFisherPath (fun j => V j ω) k
  let ν := μ.map (X 0)
  have hν : IsProbabilityMeasure ν := ⟨by simp [ν]⟩
  let S := sourceMarkovProcess_of_markov_condition X (pathMeasurable V hm) μ inferInstance
    (fun x => ν {x}) (probabilityMeasure_atom_sum _ hν) (fun x y => wrightFisherRow x {y})
    (fun x => probabilityMeasure_atom_sum _ (rowProbability x))
    (fun x => (Measure.map_apply (pathMeasurable V hm 0) (measurableSet_singleton x)).symm)
    (fun n a y hpos => by
      rw [historyProbability μ V hm hi hu n a y, mul_comm, ENNReal.mul_div_cancel_right hpos (measure_ne_top _ _)])
  exact ⟨S,rfl,rfl,fun _ => rfl,fun _ _ => rfl,rfl⟩

/-- The original count process is a martingale for its natural filtration
because the mean of each binomial transition is the previous count. -/
theorem wrightFisher_chain_martingale (S : SourceMarkovProcess Ω State)
    (hK : ∀ x y, S.transition x y = wrightFisherRow x {y}) :
    Martingale (fun n ω => ((S.trajectory ω n).val : ℝ)) (sourceMarkovProcessFiltration S) S.measure := by
  let := S.probability
  let f := fun z : State => (z.val : ℝ)
  have hrow (x : State) : transitionRowMeasure S.transition x = wrightFisherRow x := by
    apply Measure.ext_of_singleton
    intro y
    rw [source_transitionRowMeasure_singleton, hK]
  have hf (n : ℕ) : Integrable f (sourceMarkovMarginalLaw S n) := by
    rw [sourceMarkovMarginalLaw_eq_actual]
    exact (integrable_const (N : ℝ)).mono' (measurable_of_countable f).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => by
        change ‖(x.val : ℝ)‖ ≤ (N : ℝ)
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast (show x.val ≤ N by omega)))
  apply (markovGenerator_full_source_theorem S f hf).2.2.2.2.1
  intro x
  change (∫ y, f y ∂transitionRowMeasure S.transition x) = _
  rw [hrow]
  have hlaw : HasLaw f Bin(ℝ, N, wrightFisherFrequency x) (wrightFisherRow x) := by
    refine ⟨(measurable_of_countable f).aemeasurable, ?_⟩
    rw [← wrightFisherRow_binomial x, Measure.map_map (measurable_of_countable (Nat.cast : ℕ → ℝ))
      (measurable_of_countable Fin.val)]
    rfl
  rw [integral_of_hasLaw_binomial hlaw]
  exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne N))

/-- Independent coordinates give a realization for every initial count law.
On this same space the process satisfies the resampling recursion, has the
binomial transition rows, and is a martingale. -/
theorem wrightFisher_iid_realization (ν : Measure State) [IsProbabilityMeasure ν] :
    ∃ S : SourceMarkovProcess ((j : ℕ) → WrightFisherDriver N j) State,
      S.initialLaw = (fun x => ν {x}) ∧
      S.trajectory = wrightFisherPath ∧
      S.transition = (fun x y => wrightFisherRow x {y}) ∧
      (∀ x, (transitionRowMeasure S.transition x).map Fin.val = Bin(N, wrightFisherFrequency x)) ∧
      Martingale (fun n ω => ((S.trajectory ω n).val : ℝ)) (sourceMarkovProcessFiltration S) S.measure := by
  let m : (j : ℕ) → Measure (WrightFisherDriver N j)
    | 0 => ν
    | _+1 => Measure.pi (fun _ : Fin N => (volume : Measure unitInterval))
  have (j : ℕ) : IsProbabilityMeasure (m j) := by
    cases j with
    | zero => exact inferInstanceAs (IsProbabilityMeasure ν)
    | succ j => exact inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin N => (volume : Measure unitInterval))))
  let P := Measure.infinitePi m
  let V (j : ℕ) (ω : (k : ℕ) → WrightFisherDriver N k) := ω j
  have hm (j : ℕ) : Measurable (V j) := measurable_pi_apply j
  have hi : iIndepFun V P := iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)
  have hu (n : ℕ) : HasLaw (V (n+1)) (m (n+1)) P := (measurePreserving_eval_infinitePi m (n+1)).hasLaw
  obtain ⟨S, hP, ht, h0, _, hK⟩ := wrightFisher_original_chain P V hm hi hu
  refine ⟨S, funext fun x => ?_, ht, hK, fun x => ?_, wrightFisher_chain_martingale S (fun x y => by rw [hK])⟩
  · rw [← S.initial_atom, hP]
    simp only [h0]
    exact ((Measure.map_apply (hm 0) (measurableSet_singleton x)).symm.trans
      (congrArg (fun ρ : Measure State => ρ {x}) (Measure.infinitePi_map_eval m 0)))
  · have he : transitionRowMeasure S.transition x = wrightFisherRow x := by
      apply Measure.ext_of_singleton
      intro y
      rw [source_transitionRowMeasure_singleton, hK]
    rw [he, wrightFisherRow_binomial]

end ProSto.Markov
