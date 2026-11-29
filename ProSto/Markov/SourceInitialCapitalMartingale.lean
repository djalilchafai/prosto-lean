import ProSto.Basics.UniformFairBitsModels
import ProSto.Markov.SourceInhomogeneousMarkovHistory
import ProSto.Martingales.SimpleWalkIncrementFiltration
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Martingale.Basic

/-! The random recursion in French Markov lines 1553–1557. Coordinate zero
of the independent input is the random initial capital. -/

open MeasureTheory ProbabilityTheory ProSto.Martingales
noncomputable section
namespace ProSto.Markov

def initialCapitalRecursion {Ω : Type*} (Z : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => Z 0
  | n+1 => fun ω => Z 0 ω * Z (n+1) ω + initialCapitalRecursion Z n ω

private theorem recursion_measurable {Ω : Type*} [MeasurableSpace Ω]
    (Z : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (Z n)) (n : ℕ) :
    Measurable (initialCapitalRecursion Z n) := by
  induction n with
  | zero => exact hm 0
  | succ n ih => exact ((hm 0).mul (hm (n+1))).add ih

/-- The recursion is a martingale in its own raw natural filtration, for
integrable independent initial capital and centered integrable innovations.
Identical distributions of the innovations are unnecessary. -/
theorem initial_capital_recursion_martingale {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (Z n)) (hi : iIndepFun Z P)
    (hI : ∀ n, Integrable (Z n) P) (hz : ∀ n, ∫ ω, Z (n+1) ω ∂P = 0) :
    let X := initialCapitalRecursion Z
    let F := Filtration.natural X (fun n => (recursion_measurable Z hm n).stronglyMeasurable)
    (X 0 = Z 0) ∧ (∀ n ω, X (n+1) ω = Z (n+1) ω * X 0 ω + X n ω) ∧
      Martingale X F P := by
  intro X F
  let G := simpleWalkIncrementFiltration Z hm
  have input {j k : ℕ} (hjk : j < k) : Measurable[G k] (Z j) := by
    have hh : Measurable[G k] (simpleWalkIncrementHistory Z k) := by
      change Measurable[simpleWalkPastSigma _] _
      rw [simpleWalkPastSigma_eq_comap]
      exact comap_measurable _
    exact (measurable_pi_apply (⟨j,hjk⟩ : Fin k)).comp hh
  have hist (n : ℕ) : Measurable[G (n+1)] (X n) := by
    induction n with
    | zero => exact input (by omega : 0 < 1)
    | succ n ih => exact ((input (by omega : 0 < n+1+1)).mul
        (input (by omega : n+1 < n+1+1))).add (ih.mono (G.mono (by omega)) le_rfl)
  have leG (n : ℕ) : F n ≤ G (n+1) := by
    apply iSup₂_le
    intro j hj
    exact ((hist j).mono (G.mono (by omega)) le_rfl).comap_le
  have inde (n : ℕ) : Indep (MeasurableSpace.comap (Z (n+1)) inferInstance) (F n) P := by
    have h := simpleWalkIncrement_independent_past P Z hm hi (n+1)
    rw [← BorelSpace.measurable_eq] at h
    exact indep_of_indep_of_le h le_rfl (leG n)
  have prodInt (n : ℕ) : Integrable (Z 0 * Z (n+1)) P :=
    (hi.indepFun (show 0 ≠ n+1 by omega)).integrable_mul (hI 0) (hI (n+1))
  have intX (n : ℕ) : Integrable (X n) P := by
    induction n with
    | zero => exact hI 0
    | succ n ih => exact (prodInt n).add ih
  have adapt : StronglyAdapted F X := Filtration.stronglyAdapted_natural _
  refine ⟨rfl,fun n ω => by simp [X,initialCapitalRecursion,mul_comm],?_⟩
  apply martingale_of_condExp_sub_eq_zero_nat adapt intX
  intro n
  have hinc : X (n+1)-X n = Z 0 * Z (n+1) := by
    funext ω
    change _ + X n ω - X n ω = _
    exact add_sub_cancel_right _ _
  rw [hinc]
  have h0 : StronglyMeasurable[F n] (Z 0) := (adapt 0).mono (F.mono (Nat.zero_le n))
  have hp := condExp_mul_of_stronglyMeasurable_left h0 (prodInt n) (hI (n+1))
  have hc := condExp_indep_eq (hm (n+1)).comap_le (F.le n)
    (comap_measurable (Z (n+1))).stronglyMeasurable (inde n)
  filter_upwards [hp,hc] with ω hpω hcω
  simpa [hcω,hz] using hpω

open Set ProSto.Basics
open scoped ENNReal

private def coinInput (j : ℕ) (b : Fin 2) : ℝ :=
  if j = 0 then (if b = 0 then 1 else 2) else (if b = 0 then -1 else 1)

private def coinStream (j : ℕ) (ω : FairBitSequence) : ℝ := coinInput j (ω j)

private theorem coin_measurable (n : ℕ) : Measurable (coinStream n) :=
  (measurable_of_countable (coinInput n)).comp (measurable_pi_apply n)

private theorem coin_prefix_pos (b : ℕ → Fin 2) :
    0 < fairBitSequenceLaw ((↑(Finset.range 3) : Set ℕ).pi (fun j => {b j})) := by
  rw [fairBitSequenceLaw,Measure.infinitePi_pi _ (fun j _ => measurableSet_singleton _)]
  apply pos_iff_ne_zero.mpr
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  generalize b j = v
  fin_cases v <;> norm_num [fairBitLaw,Measure.add_apply,Measure.dirac_apply]

private theorem coin_not_markov : ¬ IsMarkovOnHistories fairBitSequenceLaw
    (initialCapitalRecursion coinStream) := by
  let X := initialCapitalRecursion coinStream
  let P := fairBitSequenceLaw
  let w (c : ℝ) (j : ℕ) := if j = 0 then c else 0
  let H (c : ℝ) := sequenceHistoryEvent X (w c) 1
  let A := {ω | X 2 ω = 1}
  have hhist (c : ℝ) (ω : FairBitSequence) : ω ∈ H c ↔ X 0 ω = c ∧ X 1 ω = 0 := by
    change (∀ k ≤ 1, X k ω = w c k) ↔ _
    constructor
    · intro h
      exact ⟨h 0 (by decide),h 1 (by decide)⟩
    · rintro ⟨h0,h1⟩ k hk
      interval_cases k <;> assumption
  have hmH (c : ℝ) : MeasurableSet (H c) := by
    have he : H c = {ω | X 0 ω = c} ∩ {ω | X 1 ω = 0} :=
      Set.ext (hhist c)
    rw [he]
    exact ((recursion_measurable _ coin_measurable 0) (measurableSet_singleton c)).inter
      ((recursion_measurable _ coin_measurable 1) (measurableSet_singleton 0))
  let b (a : Fin 2) (j : ℕ) : Fin 2 := if j=0 then a else if j=1 then 0 else 1
  let C (a : Fin 2) := (↑(Finset.range 3) : Set ℕ).pi (fun j => {b a j})
  have hc (a : Fin 2) (ω : FairBitSequence) (hh : ω ∈ C a) :
      ω 0 = a ∧ ω 1 = 0 ∧ ω 2 = 1 := ⟨hh 0 (by decide),hh 1 (by decide),hh 2 (by decide)⟩
  have hgood : C 0 ⊆ H 1 ∩ A := by
    intro ω hh
    obtain ⟨h0,h1,h2⟩ := hc _ _ hh
    refine ⟨(hhist _ _).mpr ?_,?_⟩
    · norm_num [X,initialCapitalRecursion,coinStream,coinInput,h0,h1]
    · change X 2 ω = 1
      norm_num [X,initialCapitalRecursion,coinStream,coinInput,h0,h1,h2]
  have hbad : C 1 ⊆ H 2 := by
    intro ω hh
    obtain ⟨h0,h1,_⟩ := hc _ _ hh
    apply (hhist _ _).mpr
    norm_num [X,initialCapitalRecursion,coinStream,coinInput,h0,h1]
  have hempty : H 2 ∩ A = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro ω ⟨hh,ha⟩
    obtain ⟨hx0,hx1⟩ := (hhist _ _).mp hh
    change X 0 ω * coinStream 2 ω + X 1 ω = 1 at ha
    rw [hx0,hx1] at ha
    by_cases h : ω 2 = 0 <;> norm_num [coinStream,coinInput,h] at ha
  have posgood : 0 < P (H 1 ∩ A) := (coin_prefix_pos (b 0)).trans_le (measure_mono hgood)
  have posH1 : 0 < P (H 1) := posgood.trans_le (measure_mono inter_subset_left)
  have posH2 : 0 < P (H 2) := (coin_prefix_pos (b 1)).trans_le (measure_mono hbad)
  intro h
  have eqv : P[A | H 1] = P[A | H 2] := (h 1 (w 1) posH1 1).trans (h 1 (w 2) posH2 1).symm
  rw [cond_apply (hmH 1),cond_apply (hmH 2),hempty,measure_empty,mul_zero] at eqv
  exact (mul_ne_zero (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)) posgood.ne') eqv

/-- An explicit i.i.d. fair-sign innovation stream with independent initial
capital in {1,2} gives a martingale failing even the time-inhomogeneous Markov
property. At the same present value zero, the two possible histories have
different probabilities of being one at the next time. -/
theorem initial_capital_martingale_not_markov :
    ∃ (Z : ℕ → FairBitSequence → ℝ) (hm : ∀ j, Measurable (Z j)) (ν : Measure ℝ),
      iIndepFun Z fairBitSequenceLaw ∧ (∀ j, Integrable (Z j) fairBitSequenceLaw) ∧
      (∀ j, HasLaw (Z (j+1)) ν fairBitSequenceLaw ∧ ∫ ω, Z (j+1) ω ∂fairBitSequenceLaw = 0) ∧
      Martingale (initialCapitalRecursion Z) (Filtration.natural (initialCapitalRecursion Z)
        (fun n => (recursion_measurable Z hm n).stronglyMeasurable)) fairBitSequenceLaw ∧
      ¬ IsMarkovOnHistories fairBitSequenceLaw (initialCapitalRecursion Z) := by
  let g := coinInput 1
  have mg : Measurable g := measurable_of_countable _
  have hi := fairBitSequenceLaw_independent.comp coinInput (fun j => measurable_of_countable _)
  have hI (j : ℕ) : Integrable (coinStream j) fairBitSequenceLaw := by
    apply Integrable.of_bound (coin_measurable j).aestronglyMeasurable 2
    filter_upwards with ω
    simp only [coinStream,coinInput]
    split_ifs <;> norm_num
  have hz (j : ℕ) : ∫ ω, coinStream (j+1) ω ∂fairBitSequenceLaw = 0 := by
    change ∫ ω, (g ∘ (fun ω : FairBitSequence => ω (j+1))) ω ∂fairBitSequenceLaw = 0
    rw [(fairBitSequenceLaw_coordinate _).integral_comp mg.aestronglyMeasurable]
    have hdir (a : Fin 2) : Integrable g ((1/2 : ℝ≥0∞) • Measure.dirac a) :=
      (integrable_dirac (by simp)).smul_measure (by norm_num)
    rw [fairBitLaw,integral_add_measure (hdir _) (hdir _)]
    norm_num [integral_smul_measure,g,coinInput]
  refine ⟨coinStream,coin_measurable,fairBitLaw.map g,hi,hI,fun j => ⟨?_,hz j⟩,
    (initial_capital_recursion_martingale fairBitSequenceLaw coinStream coin_measurable hi hI hz).2.2,
    coin_not_markov⟩
  exact (hasLaw_map mg.aemeasurable).comp (fairBitSequenceLaw_coordinate _)

end ProSto.Markov
