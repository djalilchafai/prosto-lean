import ProSto.Markov.SourceMarkovProcessLawTransfer
import ProSto.Markov.PositiveEdgeEmpiricalFrequencies
import ProSto.Markov.MarkovGeneratorFullSourceTheorem
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi

/-! Pólya's reinforced two-color urn, `ch-markov.tex` lines 545–548 and
`ch-martingales.tex` lines 260–272. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
noncomputable section
namespace ProSto.Markov

local notation "Counts" => ℕ × ℕ

/-- White-ball frequency. The value at the unreachable empty urn is zero. -/
def polyaWhiteFraction (x : Counts) : unitInterval :=
  ⟨(x.1 : ℝ) / (x.1 + x.2), by positivity, by
    rcases eq_or_lt_of_le (Nat.zero_le (x.1 + x.2)) with h | h
    · have ha : x.1 = 0 := by omega
      simp [ha]
    · apply (div_le_one (by exact_mod_cast h)).mpr
      exact le_add_of_nonneg_right (Nat.cast_nonneg _)⟩

def polyaUpdate (x : Counts) (u : unitInterval) : Counts :=
  if u ≤ polyaWhiteFraction x then (x.1+1,x.2) else (x.1,x.2+1)

def polyaUrnPath (u : ℕ → unitInterval) : ℕ → Counts
  | 0 => (1,1)
  | n+1 => polyaUpdate (polyaUrnPath u n) (u n)

def polyaUrnRow (x : Counts) : Measure Counts :=
  Ber((x.1+1,x.2), (x.1,x.2+1), polyaWhiteFraction x)

/-- Exactly one ball is added at each draw. -/
theorem polya_total_count (u : ℕ → unitInterval) (n : ℕ) :
    (polyaUrnPath u n).1 + (polyaUrnPath u n).2 = n+2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [polyaUrnPath, polyaUpdate]
    split <;> simp_all <;> omega

/-- Starting with one ball of each color identifies the martingale
denominator at time n with n+2. -/
theorem polya_white_fraction_at_time (u : ℕ → unitInterval) (n : ℕ) :
    (polyaWhiteFraction (polyaUrnPath u n) : ℝ) = (polyaUrnPath u n).1 / ((n : ℝ)+2) := by
  have h : ((polyaUrnPath u n).1 : ℝ) + (polyaUrnPath u n).2 = n+2 := by
    exact_mod_cast polya_total_count u n
  exact congrArg (fun d : ℝ => ((polyaUrnPath u n).1 : ℝ)/d) h

private lemma updateMeasurable (x : Counts) : Measurable (polyaUpdate x) :=
  .ite measurableSet_Iic measurable_const measurable_const

/-- A uniform draw reinforces white with the current frequency, and black
with the complementary frequency. -/
theorem polya_update_law (x : Counts) :
    HasLaw (polyaUpdate x) (polyaUrnRow x) volume := by
  classical
  let p := polyaWhiteFraction x
  let W := (x.1+1,x.2)
  let B := (x.1,x.2+1)
  let coin := (Iic p).indicator (fun _ : unitInterval => (1 : ℕ))
  let f := fun j : ℕ => if j = 1 then W else B
  have hp : volume.real (Iic p) = (p : ℝ) := by simp [measureReal_def, p.2.1]
  have hc := (hasLaw_indicator_bernoulliMeasure (P := volume) (1 : ℕ)
    (measurableSet_Iic (a := p)).nullMeasurableSet)
  have hcoin : (volume : Measure unitInterval).map coin = Ber(1, 0, p) := by
    rw [hc.map_eq]
    congr 1
    exact Subtype.ext hp
  have he : polyaUpdate x = f ∘ coin := by
    funext u
    by_cases h : u ≤ p <;> simp [polyaUpdate, f, coin, Set.indicator, h, p, W, B] at *
  refine ⟨(updateMeasurable x).aemeasurable, ?_⟩
  rw [he, ← Measure.map_map (measurable_of_countable f) (measurable_const.indicator measurableSet_Iic),
    hcoin, map_bernoulliMeasure]
  simp [f, W, B, p, polyaUrnRow]

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma pathMeasurable (U : ℕ → Ω → unitInterval) (hm : ∀ j, Measurable (U j)) (k : ℕ) :
    Measurable (fun ω => polyaUrnPath (fun j => U j ω) k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have hf : Measurable (fun z : Counts × unitInterval => polyaUpdate z.1 z.2) :=
      measurable_from_prod_countable_right updateMeasurable
    have he : (fun ω => polyaUrnPath (fun j => U j ω) (k+1)) =
        fun ω => polyaUpdate (polyaUrnPath (fun j => U j ω) k) (U k ω) := by
      funext ω; rw [polyaUrnPath]
    rw [he]
    have hp : Measurable (fun ω => (polyaUrnPath (fun j => U j ω) k, U k ω)) := ih.prodMk (hm k)
    exact Measurable.comp (g := fun z : Counts × unitInterval => polyaUpdate z.1 z.2)
      (f := fun ω => (polyaUrnPath (fun j => U j ω) k, U k ω)) hf hp

private lemma pathCongr (v w : ℕ → unitInterval) (k : ℕ) (h : ∀ j < k, v j = w j) :
    polyaUrnPath v k = polyaUrnPath w k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [polyaUrnPath, polyaUrnPath, ih (fun j hj => h j (by omega)), h k (by omega)]

private lemma historyIndep (μ : Measure Ω) (U : ℕ → Ω → unitInterval)
    (hm : ∀ j, Measurable (U j)) (hi : iIndepFun U μ) (n : ℕ) :
    IndepFun (fun ω (i : Fin (n+1)) => polyaUrnPath (fun j => U j ω) i.val) (U n) μ := by
  let v (j : ℕ) (u : Finset.range n → unitInterval) := if h : j ∈ Finset.range n then u ⟨j,h⟩ else 0
  have hv (j : ℕ) : Measurable (v j) := by
    by_cases h : j ∈ Finset.range n
    · simpa only [v, h, ↓reduceDIte] using
        (measurable_pi_apply (X := fun _ : Finset.range n => unitInterval) (⟨j,h⟩ : Finset.range n))
    · simp only [v, h, ↓reduceDIte]; exact measurable_const
  let f := fun u (i : Fin (n+1)) => polyaUrnPath (fun j => v j u) i.val
  let t : ({n} : Finset ℕ) := ⟨n, Finset.mem_singleton_self _⟩
  have hind := hi.indepFun_finset (Finset.range n) {n} (by simp) hm
  have hf : Measurable f := measurable_pi_iff.mpr (fun i => pathMeasurable v hv i.val)
  have h := hind.comp hf (measurable_pi_apply t)
  have he (ω : Ω) (i : Fin (n+1)) :
      polyaUrnPath (fun j => v j (fun l => U l ω)) i.val = polyaUrnPath (fun j => U j ω) i.val :=
    pathCongr _ _ _ (fun j hj => by simp only [v, Finset.mem_range.mpr (by omega : j < n), ↓reduceDIte])
  simpa only [Function.comp_def, f, he] using h

private lemma historyProbability (μ : Measure Ω) (U : ℕ → Ω → unitInterval)
    (hm : ∀ j, Measurable (U j)) (hi : iIndepFun U μ) (hu : ∀ j, HasLaw (U j) volume μ)
    (n : ℕ) (a : Fin (n+1) → Counts) (y : Counts) :
    let X := fun k ω => polyaUrnPath (fun j => U j ω) k
    μ {ω | (∀ i : Fin (n+1), X i.val ω = a i) ∧ X (n+1) ω = y} =
      μ {ω | ∀ i : Fin (n+1), X i.val ω = a i} * polyaUrnRow (a (Fin.last n)) {y} := by
  let X := fun k ω => polyaUrnPath (fun j => U j ω) k
  let x := a (Fin.last n)
  let B := polyaUpdate x ⁻¹' {y}
  have hB : MeasurableSet B := updateMeasurable x (measurableSet_singleton y)
  have h := (historyIndep μ U hm hi n).measure_inter_preimage_eq_mul {a} B (measurableSet_singleton a) hB
  have hnext : μ (U n ⁻¹' B) = polyaUrnRow x {y} := by
    rw [← Measure.map_apply (hm n) hB, (hu n).map_eq, ← (polya_update_law x).map_eq,
      Measure.map_apply (updateMeasurable x) (measurableSet_singleton y)]
  rw [hnext] at h
  convert h using 2
  · ext ω
    change (_ ∧ X (n+1) ω = y) ↔ (fun i : Fin (n+1) => X i.val ω) = a ∧ polyaUpdate x (U n ω) = y
    rw [funext_iff]
    exact and_congr_right fun ha => by
      have he : X n ω = x := ha (Fin.last n)
      change polyaUpdate (X n ω) _ = y ↔ _
      rw [he]
  · congr 1
    ext ω
    exact funext_iff.symm

/-- The actual pair of counts on the original space forms a homogeneous
Markov chain on ℕ × ℕ with the two-color reinforcement rows. -/
theorem polya_original_count_chain (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U : ℕ → Ω → unitInterval) (hm : ∀ j, Measurable (U j)) (hi : iIndepFun U μ)
    (hu : ∀ j, HasLaw (U j) volume μ) :
    ∃ S : SourceMarkovProcess Ω Counts, S.measure = μ ∧
      S.trajectory = (fun ω => polyaUrnPath (fun j => U j ω)) ∧
      (∀ ω, S.trajectory ω 0 = (1,1)) ∧
      (∀ n ω, S.trajectory ω (n+1) = polyaUpdate (S.trajectory ω n) (U n ω)) ∧
      S.transition = (fun x y => polyaUrnRow x {y}) := by
  let X := fun k ω => polyaUrnPath (fun j => U j ω) k
  let ν := μ.map (X 0)
  have hν : IsProbabilityMeasure ν := ⟨by simp [ν]⟩
  let S := sourceMarkovProcess_of_markov_condition X (pathMeasurable U hm) μ inferInstance
    (fun x => ν {x}) (probabilityMeasure_atom_sum _ hν) (fun x y => polyaUrnRow x {y})
    (fun x => probabilityMeasure_atom_sum _ (inferInstanceAs (IsProbabilityMeasure
      (Ber((x.1+1,x.2),(x.1,x.2+1),polyaWhiteFraction x)))))
    (fun x => (Measure.map_apply (pathMeasurable U hm 0) (measurableSet_singleton x)).symm)
    (fun n a y hpos => by
      rw [historyProbability μ U hm hi hu n a y, mul_comm, ENNReal.mul_div_cancel_right hpos (measure_ne_top _ _)])
  exact ⟨S, rfl, rfl, fun _ => rfl, fun _ _ => rfl, rfl⟩

private lemma whiteFraction_harmonic (x : Counts) :
    (∫ z, (polyaWhiteFraction z : ℝ) ∂polyaUrnRow x) = (polyaWhiteFraction x : ℝ) := by
  rw [polyaUrnRow, integral_bernoulliMeasure]
  rcases x with ⟨a,b⟩
  by_cases hab : a + b = 0
  · have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    norm_num [ha, hb, polyaWhiteFraction]
  · have hpos : 0 < (a : ℝ) + b := by exact_mod_cast (Nat.zero_lt_of_ne_zero hab)
    simp only [polyaWhiteFraction, smul_eq_mul, Nat.cast_add, Nat.cast_one]
    field_simp
    ring

/-- The bounded martingale in the source is the white fraction evaluated
on the two-dimensional count chain. -/
theorem polya_white_fraction_martingale (S : SourceMarkovProcess Ω Counts)
    (hK : ∀ x y, S.transition x y = polyaUrnRow x {y}) :
    Martingale (fun n ω => (polyaWhiteFraction (S.trajectory ω n) : ℝ))
      (sourceMarkovProcessFiltration S) S.measure := by
  let := S.probability
  let f := fun x : Counts => (polyaWhiteFraction x : ℝ)
  have hf (n : ℕ) : Integrable f (sourceMarkovMarginalLaw S n) := by
    rw [sourceMarkovMarginalLaw_eq_actual]
    exact (integrable_const (1 : ℝ)).mono' (measurable_of_countable f).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => by
        rw [Real.norm_of_nonneg (polyaWhiteFraction x).2.1]
        exact (polyaWhiteFraction x).2.2))
  apply (markovGenerator_full_source_theorem S f hf).2.2.2.2.1
  intro x
  have he : transitionRowMeasure S.transition x = polyaUrnRow x := by
    apply Measure.ext_of_singleton
    intro y
    rw [source_transitionRowMeasure_singleton, hK]
  change (∫ z, f z ∂transitionRowMeasure S.transition x) = _
  rw [he]
  exact whiteFraction_harmonic x

/-- If both count coordinates were martingales, their deterministic sum
n+2 would be a martingale, contradicting its expectations at times 0 and 1. -/
theorem polya_counts_not_both_martingales (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U : ℕ → Ω → unitInterval) (ℱ : Filtration ℕ ‹MeasurableSpace Ω›) :
    let X := fun n ω => polyaUrnPath (fun j => U j ω) n
    ¬ (Martingale (fun n ω => ((X n ω).1 : ℝ)) ℱ μ ∧
       Martingale (fun n ω => ((X n ω).2 : ℝ)) ℱ μ) := by
  dsimp only
  rintro ⟨hA,hB⟩
  have h := (hA.add hB).setIntegral_eq (i := 0) (j := 1) (by decide) (s := Set.univ) MeasurableSet.univ
  have he (n : ℕ) (ω : Ω) :
      ((polyaUrnPath (fun j => U j ω) n).1 : ℝ) + (polyaUrnPath (fun j => U j ω) n).2 = n+2 := by
    exact_mod_cast polya_total_count (fun j => U j ω) n
  simp only [Pi.add_apply, Measure.restrict_univ, he] at h
  norm_num at h

/-- The canonical iid uniform sequence realizes the Markov count process
and its scalar fraction martingale together on one probability space. -/
theorem polya_iid_urn_realization :
    ∃ S : SourceMarkovProcess (ℕ → unitInterval) Counts,
      S.measure = Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval)) ∧
      S.trajectory = polyaUrnPath ∧ S.transition = (fun x y => polyaUrnRow x {y}) ∧
      Martingale (fun n ω => ((S.trajectory ω n).1 : ℝ) / (n+2))
        (sourceMarkovProcessFiltration S) S.measure := by
  let μ := Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval))
  let U := fun (j : ℕ) (ω : ℕ → unitInterval) => ω j
  have hm (j : ℕ) : Measurable (U j) := measurable_pi_apply j
  have hi : iIndepFun U μ := iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)
  have hu (j : ℕ) : HasLaw (U j) volume μ :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => (volume : Measure unitInterval)) j).hasLaw
  obtain ⟨S, hμ, ht, _, _, hK⟩ := polya_original_count_chain μ U hm hi hu
  refine ⟨S, hμ, ht, hK, ?_⟩
  have hmart := polya_white_fraction_martingale S (fun x y => by rw [hK])
  have he (n : ℕ) (ω : ℕ → unitInterval) :
      (polyaWhiteFraction (S.trajectory ω n) : ℝ) = ((S.trajectory ω n).1 : ℝ) / (n+2) := by
    rw [ht]
    exact polya_white_fraction_at_time ω n
  simpa only [he] using hmart

end ProSto.Markov
