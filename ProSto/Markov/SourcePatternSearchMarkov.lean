import ProSto.Markov.SourceMarkovProcessLawTransfer
import ProSto.Markov.PositiveEdgeEmpiricalFrequencies
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! The pattern-111 search process, `ch-markov.tex` lines 553–555.
Its recurrence and the martingale Uₙ−n appear in `ch-martingales.tex`
lines 752–769. A Boolean trial with index n denotes the (n+1)st toss. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
noncomputable section
namespace ProSto.Markov

/-- The value after k consecutive ones. -/
def patternLevel (p : unitInterval) : ℕ → ℝ
  | 0 => 0
  | k+1 => (patternLevel p k + 1) / p

abbrev PatternSearchState (p : unitInterval) := Set.range (patternLevel p)

instance (p : unitInterval) : Countable (PatternSearchState p) := Set.countable_range _

private def zeroState (p : unitInterval) : PatternSearchState p := ⟨0,0,rfl⟩

private def winState {p : unitInterval} (x : PatternSearchState p) : PatternSearchState p :=
  ⟨(x.val+1)/p, by obtain ⟨k,hk⟩ := x.property; exact ⟨k+1, by simp [patternLevel, hk]⟩⟩

def patternSearchUpdate {p : unitInterval} (x : PatternSearchState p) (b : Bool) : PatternSearchState p :=
  if b then winState x else zeroState p

def patternSearchPath (p : unitInterval) (b : ℕ → Bool) : ℕ → PatternSearchState p
  | 0 => zeroState p
  | n+1 => patternSearchUpdate (patternSearchPath p b n) (b n)

/-- The primitive row is the real-valued success update with probability
p and a reset to zero with probability 1−p. -/
def patternSearchRow {p : unitInterval} (x : PatternSearchState p) : Measure (PatternSearchState p) :=
  Ber(winState x, zeroState p, p)

theorem patternSearch_recurrence (p : unitInterval) (b : ℕ → Bool) (n : ℕ) :
    (patternSearchPath p b (n+1)).val =
      ((patternSearchPath p b n).val + 1) * (if b n then 1 else 0) / p := by
  cases h : b n <;> simp [patternSearchPath, patternSearchUpdate, h, zeroState, winState]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- The time-n information consists exactly of the first n coin tosses. -/
def patternTossFiltration (X : ℕ → Ω → Bool) (hm : ∀ j, Measurable (X j)) : Filtration ℕ mΩ where
  seq n := ⨆ j ∈ Set.Iio n, MeasurableSpace.comap (X j) inferInstance
  mono' _ _ hnk := iSup_le fun j => iSup_le fun hj =>
    le_iSup_of_le j (le_iSup_of_le (Set.mem_Iio.mpr ((Set.mem_Iio.mp hj).trans_le hnk)) le_rfl)
  le' _ := iSup_le fun j => iSup_le fun _ => (hm j).comap_le

private lemma tossMeasurable (X : ℕ → Ω → Bool) (hm : ∀ j, Measurable (X j)) (n : ℕ) :
    Measurable[patternTossFiltration X hm (n+1)] (X n) :=
  measurable_iff_comap_le.mpr (le_iSup_of_le n (le_iSup_of_le (Set.mem_Iio.mpr (Nat.lt_succ_self _)) le_rfl))

private lemma pathAdapted (p : unitInterval) (X : ℕ → Ω → Bool)
    (hm : ∀ j, Measurable (X j)) (n : ℕ) :
    Measurable[patternTossFiltration X hm n] (fun ω => patternSearchPath p (fun j => X j ω) n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hprev := ih.mono ((patternTossFiltration X hm).mono (Nat.le_succ n)) le_rfl
    exact (measurable_of_countable (fun z : PatternSearchState p × Bool => patternSearchUpdate z.1 z.2)).comp
      (hprev.prodMk (tossMeasurable X hm n))

private lemma nextTossIndep (P : Measure Ω) (X : ℕ → Ω → Bool)
    (hm : ∀ j, Measurable (X j)) (hi : iIndepFun X P) (n : ℕ) :
    Indep (MeasurableSpace.comap (X n) inferInstance) (patternTossFiltration X hm n) P := by
  have hd : Disjoint ({n} : Set ℕ) (Set.Iio n) := by simp
  change Indep (MeasurableSpace.comap (X n) _) (⨆ j ∈ Set.Iio n, MeasurableSpace.comap (X j) _) P
  simpa only [iSup_singleton] using (indep_iSup_of_disjoint (fun j => (hm j).comap_le) hi hd)

private lemma historyProbability (p : unitInterval) (P : Measure Ω) (X : ℕ → Ω → Bool)
    (hm : ∀ j, Measurable (X j)) (hi : iIndepFun X P) (hl : ∀ j, HasLaw (X j) Ber(true,false,p) P)
    (n : ℕ) (a : Fin (n+1) → PatternSearchState p) (y : PatternSearchState p) :
    let U := fun t ω => patternSearchPath p (fun j => X j ω) t
    P {ω | (∀ i : Fin (n+1), U i.val ω = a i) ∧ U (n+1) ω = y} =
      P {ω | ∀ i : Fin (n+1), U i.val ω = a i} * patternSearchRow (a (Fin.last n)) {y} := by
  let U := fun t ω => patternSearchPath p (fun j => X j ω) t
  let H := {ω | ∀ i : Fin (n+1), U i.val ω = a i}
  let x := a (Fin.last n)
  let E := patternSearchUpdate x ⁻¹' {y}
  have hH : MeasurableSet[patternTossFiltration X hm n] H :=
    by
      simp only [H, Set.ofPred_forall]
      exact MeasurableSet.iInter (fun i : Fin (n+1) => ((pathAdapted p X hm i.val).mono
        ((patternTossFiltration X hm).mono (show i.val ≤ n by omega)) le_rfl) (measurableSet_singleton (a i)))
  have hE : MeasurableSet[MeasurableSpace.comap (X n) inferInstance] (X n ⁻¹' E) :=
    (comap_measurable (X n)) (Set.to_countable E).measurableSet
  have h := ((nextTossIndep P X hm hi n).symm.indepSet_of_measurableSet hH hE).measure_inter_eq_mul
  have hlaw : P (X n ⁻¹' E) = patternSearchRow x {y} := by
    rw [← Measure.map_apply (hm n) (Set.to_countable E).measurableSet, (hl n).map_eq]
    change Ber(true,false,p) (patternSearchUpdate x ⁻¹' {y}) = _
    rw [← Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _), map_bernoulliMeasure]
    rfl
  rw [hlaw] at h
  change P {ω | (∀ i : Fin (n+1), U i.val ω = a i) ∧ U (n+1) ω = y} = P H * patternSearchRow x {y}
  rw [← h]
  congr 1
  ext ω
  change (_ ∧ patternSearchUpdate (U n ω) (X n ω) = y) ↔ (_ ∧ patternSearchUpdate x (X n ω) = y)
  exact and_congr_right fun ha => by rw [show U n ω = x from ha (Fin.last n)]

/-- The original U process, valued in its countable set of real fortunes,
is a primitive homogeneous Markov chain. -/
theorem patternSearch_original_chain (p : unitInterval) (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Bool) (hm : ∀ j, Measurable (X j)) (hi : iIndepFun X P)
    (hl : ∀ j, HasLaw (X j) Ber(true,false,p) P) :
    ∃ S : SourceMarkovProcess Ω (PatternSearchState p), S.measure = P ∧
      S.trajectory = (fun ω => patternSearchPath p (fun j => X j ω)) ∧
      (∀ ω, (S.trajectory ω 0).val = 0) ∧
      (∀ n ω, (S.trajectory ω (n+1)).val = ((S.trajectory ω n).val+1) *
        (if X n ω then 1 else 0) / p) ∧
      S.transition = (fun x y => patternSearchRow x {y}) := by
  let U := fun t ω => patternSearchPath p (fun j => X j ω) t
  have hU (n : ℕ) : Measurable (U n) := (pathAdapted p X hm n).mono ((patternTossFiltration X hm).le n) le_rfl
  let ν := P.map (U 0)
  have hν : IsProbabilityMeasure ν := ⟨by simp [ν]⟩
  let S := sourceMarkovProcess_of_markov_condition U hU P inferInstance
    (fun x => ν {x}) (probabilityMeasure_atom_sum _ hν) (fun x y => patternSearchRow x {y})
    (fun x => probabilityMeasure_atom_sum _ (inferInstanceAs (IsProbabilityMeasure (Ber(winState x,zeroState p,p)))))
    (fun x => (Measure.map_apply (hU 0) (measurableSet_singleton x)).symm)
    (fun n a y hpos => by
      rw [historyProbability p P X hm hi hl n a y, mul_comm, ENNReal.mul_div_cancel_right hpos (measure_ne_top _ _)])
  exact ⟨S, rfl, rfl, fun _ => rfl, fun n ω => patternSearch_recurrence p _ n, rfl⟩

private lemma pathBounds (p : unitInterval) (b : ℕ → Bool) (n : ℕ) :
    0 ≤ (patternSearchPath p b n).val ∧ (patternSearchPath p b n).val ≤ patternLevel p n := by
  induction n with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ n ih =>
    cases h : b n
    · simp only [patternSearchPath, patternSearchUpdate, h, Bool.false_eq_true, ↓reduceIte,
        zeroState, patternLevel, le_refl, true_and]
      exact div_nonneg (by linarith [ih.1,ih.2]) p.2.1
    · simp only [patternSearchPath, patternSearchUpdate, h, ↓reduceIte, winState, patternLevel]
      exact ⟨div_nonneg (by linarith [ih.1]) p.2.1,
        div_le_div_of_nonneg_right (add_le_add_left ih.2 _) p.2.1⟩

private lemma pathIntegrable (p : unitInterval) (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Bool) (hm : ∀ j, Measurable (X j)) (t : ℕ) :
    Integrable (fun ω => (patternSearchPath p (fun j => X j ω) t).val) P := by
  have hU := measurable_subtype_coe.comp (pathAdapted p X hm t)
  exact (integrable_const (patternLevel p t)).mono'
    ((hU.mono ((patternTossFiltration X hm).le t) le_rfl).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω => (Real.norm_of_nonneg (pathBounds p _ t).1).le.trans (pathBounds p _ t).2)

/-- The conditional drift of the raw fortune on the original toss filtration
is exactly one, including the deterministic all-heads case p = 1. -/
theorem patternSearch_conditional_drift (p : unitInterval) (hp : 0 < (p : ℝ)) (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → Bool) (hm : ∀ j, Measurable (X j)) (hi : iIndepFun X P)
    (hl : ∀ j, HasLaw (X j) Ber(true,false,p) P) (n : ℕ) :
    let U := fun t ω => (patternSearchPath p (fun j => X j ω) t).val
    P[U (n+1) | patternTossFiltration X hm n] =ᵐ[P] fun ω => U n ω + 1 := by
  let U := fun t ω => (patternSearchPath p (fun j => X j ω) t).val
  let ℱ := patternTossFiltration X hm
  let f : Ω → ℝ := fun ω => (U n ω+1)/p
  let b : Bool → ℝ := fun v => if v then 1 else 0
  let g := b ∘ X n
  have hU (t : ℕ) : Measurable[ℱ t] (U t) := measurable_subtype_coe.comp (pathAdapted p X hm t)
  have hint (t : ℕ) : Integrable (U t) P := pathIntegrable p P X hm t
  have he : U (n+1) = f * g := by
    funext ω
    change (patternSearchPath p (fun j => X j ω) (n+1)).val = ((U n ω+1)/p) * b (X n ω)
    rw [patternSearch_recurrence]
    dsimp [U,b]
    ring
  have hgint : Integrable g P := (hl n).integrable_comp (integrable_bernoulliMeasure _ _ _ _)
  have hf : StronglyMeasurable[ℱ n] f := (((hU n).add_const 1).div_const _).stronglyMeasurable
  have hg : StronglyMeasurable[MeasurableSpace.comap (X n) inferInstance] g :=
    ((measurable_of_countable b).comp (comap_measurable (X n))).stronglyMeasurable
  have hmcoin : (∫ ω, g ω ∂P) = (p : ℝ) := by
    rw [(hl n).integral_comp (measurable_of_countable b).aestronglyMeasurable, integral_bernoulliMeasure]
    simp [b]
  have hc := condExp_indep_eq (hm n).comap_le (ℱ.le n) hg (nextTossIndep P X hm hi n)
  have hprod := condExp_mul_of_stronglyMeasurable_left hf (he ▸ hint (n+1)) hgint
  change P[U (n+1) | ℱ n] =ᵐ[P] fun ω => U n ω+1
  rw [he]
  filter_upwards [hprod, hc] with ω h1 h2
  rw [h1, Pi.mul_apply, h2, hmcoin]
  exact div_mul_cancel₀ _ hp.ne'

/-- The instrument in the pattern-search example is the centered process
Uₙ−n, a martingale for the filtration generated by the first n tosses. -/
theorem patternSearch_centered_martingale (p : unitInterval) (hp : 0 < (p : ℝ)) (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → Bool) (hm : ∀ j, Measurable (X j)) (hi : iIndepFun X P)
    (hl : ∀ j, HasLaw (X j) Ber(true,false,p) P) :
    let U := fun t ω => (patternSearchPath p (fun j => X j ω) t).val
    Martingale (fun n ω => U n ω - n) (patternTossFiltration X hm) P := by
  let U := fun t ω => (patternSearchPath p (fun j => X j ω) t).val
  let ℱ := patternTossFiltration X hm
  have hU (t : ℕ) : Measurable[ℱ t] (U t) := measurable_subtype_coe.comp (pathAdapted p X hm t)
  have hint (t : ℕ) : Integrable (U t) P := pathIntegrable p P X hm t
  apply martingale_nat (fun n => ((hU n).sub_const (n : ℝ)).stronglyMeasurable)
    (fun n => (hint n).sub (integrable_const (n : ℝ)))
  intro n
  have hc := condExp_sub (hint (n+1)) (integrable_const (μ := P) ((n+1 : ℕ) : ℝ)) (ℱ n)
  rw [condExp_const (ℱ.le n)] at hc
  filter_upwards [hc, patternSearch_conditional_drift p hp P X hm hi hl n] with ω h1 h2
  change U n ω - n = P[(U (n+1) - fun _ => ((n+1 : ℕ) : ℝ)) | ℱ n] ω
  rw [h1, Pi.sub_apply]
  change _ = P[U (n+1) | ℱ n] ω - ((n+1 : ℕ) : ℝ)
  rw [show P[U (n+1) | ℱ n] ω = U n ω + 1 from h2]
  push_cast
  ring

/-- The uncentered Markov fortune itself fails the martingale identity. -/
theorem patternSearch_raw_not_martingale (p : unitInterval) (hp : 0 < (p : ℝ)) (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → Bool) (hm : ∀ j, Measurable (X j)) (hi : iIndepFun X P)
    (hl : ∀ j, HasLaw (X j) Ber(true,false,p) P) :
    ¬ Martingale (fun t ω => (patternSearchPath p (fun j => X j ω) t).val) (patternTossFiltration X hm) P := by
  intro hmart
  have h := (patternSearch_conditional_drift p hp P X hm hi hl 0).symm.trans
    (hmart.condExp_ae_eq (Nat.zero_le 1))
  obtain ⟨ω, he⟩ := h.exists
  linarith

/-- The iid Bernoulli product space exhibits the Markov fortune and centered
martingale simultaneously for every 0 < p ≤ 1. -/
theorem patternSearch_iid_realization (p : unitInterval) (hp : 0 < (p : ℝ)) :
    let X := fun (j : ℕ) (b : ℕ → Bool) => b j
    let ℱ := patternTossFiltration X (fun j => measurable_pi_apply j)
    ∃ S : SourceMarkovProcess (ℕ → Bool) (PatternSearchState p),
      S.measure = Measure.infinitePi (fun _ : ℕ => Ber(true,false,p)) ∧
      S.trajectory = patternSearchPath p ∧ S.transition = (fun x y => patternSearchRow x {y}) ∧
      Martingale (fun n b => (S.trajectory b n).val - n) ℱ S.measure ∧
      ¬ Martingale (fun n b => (S.trajectory b n).val) ℱ S.measure := by
  let P := Measure.infinitePi (fun _ : ℕ => Ber(true,false,p))
  let X := fun (j : ℕ) (b : ℕ → Bool) => b j
  have hm (j : ℕ) : Measurable (X j) := measurable_pi_apply j
  have hi : iIndepFun X P := iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)
  have hl (j : ℕ) : HasLaw (X j) Ber(true,false,p) P :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => Ber(true,false,p)) j).hasLaw
  obtain ⟨S, hP, ht, _, _, hK⟩ := patternSearch_original_chain p P X hm hi hl
  refine ⟨S, hP, ht, hK, ?_, ?_⟩
  · rw [hP, ht]
    exact patternSearch_centered_martingale p hp P X hm hi hl
  · rw [hP, ht]
    exact patternSearch_raw_not_martingale p hp P X hm hi hl

end ProSto.Markov
