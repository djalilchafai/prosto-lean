import ProSto.Markov.SourceDiscreteJumpGeneratorRows
import ProSto.Poisson.CtmcActualRunHistoryWeights
import ProSto.Markov.SourceFiniteWordLaw
import ProSto.Markov.SourceTrajectoryLawFromPrefixes
import Mathlib.Probability.Kernel.Representation

/-! The jump sampling algorithm and its path law, Markov lines 1152–1153. -/

open MeasureTheory ProbabilityTheory ProSto.Poisson Set
open scoped ENNReal ProbabilityTheory
noncomputable section
namespace ProSto.Markov

variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

omit [DecidableEq E] in
/-- Measurable state-indexed samplers draw the two independent coordinates from fresh
uniforms. The absorbing branch returns the current state and no finite duration. -/
theorem discrete_jump_simulation_row_samplers (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1) :
    ∃ (f : E → ↑unitInterval → ℕ) (g : E → ↑unitInterval → E),
      Measurable (Function.uncurry f) ∧ Measurable (Function.uncurry g) ∧
      ∀ x, (K x x = 1 → ∀ u, f x u = 0 ∧ g x u = x) ∧
        (K x x < 1 → let p := sourceCtmcExitSuccess K hK x
          (volume : Measure ↑unitInterval).map (f x) = (geometricMeasure p).map Nat.succ ∧
          (volume : Measure ↑unitInterval).map (g x) = sourceCtmcDiscreteExitMeasure K x ∧
          ((volume : Measure ↑unitInterval).prod volume).map (Prod.map (f x) (g x)) =
            ((geometricMeasure p).map Nat.succ).prod (sourceCtmcDiscreteExitMeasure K x)) := by
  classical
  have per (x : E) : ∃ (f : ↑unitInterval → ℕ) (g : ↑unitInterval → E), Measurable f ∧ Measurable g ∧
      (K x x = 1 → ∀ u, f u = 0 ∧ g u = x) ∧
      (K x x < 1 → (volume : Measure ↑unitInterval).map f =
        (geometricMeasure (sourceCtmcExitSuccess K hK x)).map Nat.succ ∧
        (volume : Measure ↑unitInterval).map g = sourceCtmcDiscreteExitMeasure K x) := by
    by_cases hx : K x x < 1
    · let : Nonempty E := ⟨x⟩
      let := sourceCtmcDiscreteExitMeasure_probability K hK x hx
      obtain ⟨f,hf,hl⟩ := ((geometricMeasure (sourceCtmcExitSuccess K hK x)).map Nat.succ).exists_measurable_map_eq
      obtain ⟨g,hg,hg'⟩ := (sourceCtmcDiscreteExitMeasure K x).exists_measurable_map_eq
      exact ⟨f,g,hf,hg,fun he => (hx.ne he).elim,fun _ => ⟨hl,hg'⟩⟩
    · exact ⟨fun _ => 0, fun _ => x, measurable_const, measurable_const,
        fun _ _ => ⟨rfl,rfl⟩, fun h => (hx h).elim⟩
  choose f g hf hg hstop hl using per
  refine ⟨f,g,measurable_from_prod_countable_right hf,measurable_from_prod_countable_right hg,fun x => ⟨hstop x,?_⟩⟩
  intro hx
  obtain ⟨hd,hy⟩ := hl x hx
  exact ⟨hd,hy,by rw [← Measure.map_prod_map _ _ (hf x) (hg x), hd, hy]⟩

/-- The duration and destination can be generated from two independent uniforms. -/
theorem discrete_jump_simulation_uniform_pair (S : SourceMarkovProcess Ω E) (n : ℕ) (x : E)
    (hp : S.measure (discreteJumpEndpoint S n x) ≠ 0) (hx : S.transition x x < 1) :
    ∃ (f : ↑unitInterval → ℕ) (g : ↑unitInterval → E) (p : unitInterval),
      (p : ℝ) = -greenGeneratorEntry S.transition x x ∧ Measurable f ∧ Measurable g ∧
      (volume : Measure ↑unitInterval).map f = (geometricMeasure p).map Nat.succ ∧
      (volume : Measure ↑unitInterval).map g = discreteGeneratorDestinationLaw S.transition x ∧
      ((volume : Measure ↑unitInterval).prod volume).map (Prod.map f g) =
        S.measure[|discreteJumpEndpoint S n x].map (fun ω => (discreteJumpHolding S n ω, discreteJumpDestination S n ω)) := by
  let : Nonempty E := ⟨x⟩
  obtain ⟨p,he,_,hpair⟩ := discrete_jump_generator_pair_law S n x hp hx
  let := S.probability
  let := cond_isProbabilityMeasure hp
  have hDest : IsProbabilityMeasure (discreteGeneratorDestinationLaw S.transition x) := by
    have : IsProbabilityMeasure (((geometricMeasure p).map Nat.succ).prod
      (discreteGeneratorDestinationLaw S.transition x)) := hpair.isProbabilityMeasure_iff.mp inferInstance
    constructor
    have hu := this.measure_univ
    simpa only [← univ_prod_univ, Measure.prod_prod, measure_univ (μ := (geometricMeasure p).map Nat.succ), one_mul] using hu
  let := hDest
  obtain ⟨f,hf,hfl⟩ := ((geometricMeasure p).map Nat.succ).exists_measurable_map_eq
  obtain ⟨g,hg,hgl⟩ := (discreteGeneratorDestinationLaw S.transition x).exists_measurable_map_eq
  exact ⟨f,g,p,he,hf,hg,hfl,hgl,by rw [← Measure.map_prod_map _ _ hf hg, hfl, hgl, hpair.map_eq]⟩

/-- Each finite completed run has independent geometric and destination factors; the
absorbing branch assigns zero probability to every finite exit. The count is the
number of self-transitions before the jump, so the holding duration is count+1. -/
def discreteCompletedRunMass (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1)
    (x y : E) (count : ℕ) : ℝ≥0∞ :=
  if K x x < 1 then geometricMeasure (sourceCtmcExitSuccess K hK x) {count} *
    sourceCtmcDiscreteExitRow K x y else 0

private theorem completed_mass (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1)
    (x y : E) (hy : y ≠ x) (c : ℕ) :
    discreteCompletedRunMass K hK x y c = K x x ^ c * K x y := by
  unfold discreteCompletedRunMass
  split_ifs with hx
  · simpa only [ite_eq_right hy] using sourceCtmc_geometric_exit_atom_factor K hK x hx c y
  · have hdiag : K x x = 1 := le_antisymm (hK x ▸ ENNReal.le_tsum x) (le_of_not_gt hx)
    have hzero := (closedSet_iff_no_exit_edge K hK {x}).mp ((absorbingState_iff_diagonal_one K hK x).2 hdiag)
      x (mem_singleton x) y hy
    simp [hzero]

/-- Sampling the two laws at every completed jump gives the original probability of
any prescribed finite run history, including histories of probability zero. -/
theorem discrete_jump_simulation_run_history (S : SourceMarkovProcess Ω E) (x : ℕ → E)
    (m : ℕ → ℕ) (r : ℕ) (hx : ∀ j < r, x (j+1) ≠ x j) :
    S.measure (S.trajectory ⁻¹' sourceCtmcRunAtom x m r) = S.initialLaw (x 0) *
      ∏ j ∈ Finset.range r, discreteCompletedRunMass S.transition S.transition_row_sum (x j) (x (j+1)) (m j) := by
  rw [sourceCtmcRunAtom_mass S x m r hx]
  congr 1
  exact Finset.prod_congr rfl fun j hj => (completed_mass _ _ _ _ (hx j (Finset.mem_range.mp hj)) _).symm

omit [DecidableEq E] in
/-- The unfinished final run survives c self-steps exactly when its positive geometric
holding time exceeds c. This also covers a zero diagonal entry. -/
theorem discrete_jump_simulation_survival (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1)
    (x : E) (hx : K x x < 1) (c : ℕ) :
    let p := sourceCtmcExitSuccess K hK x
    ((geometricMeasure p).map Nat.succ) (Ioi c) = K x x ^ c := by
  let p := sourceCtmcExitSuccess K hK x
  have hp := sourceCtmcExitSuccess_ne_zero K hK x hx
  change ((geometricMeasure p).map Nat.succ) (Ioi c) = _
  have hpre : Nat.succ ⁻¹' Ioi c = Ici c := by ext k; exact Nat.lt_succ_iff
  rw [Measure.map_apply (measurable_of_countable Nat.succ) measurableSet_Ioi, hpre]
  clear hpre
  have hmass (n : ℕ) : geometricMeasure p {n} = K x x ^ n * (1-K x x) := by
    have hr : ENNReal.ofReal (1 - (p : ℝ)) = K x x := by
      change ENNReal.ofReal (1-(1-(K x x).toReal)) = _
      rw [sub_sub_cancel, ENNReal.ofReal_toReal (ne_of_lt (hx.trans ENNReal.one_lt_top))]
    rw [geometricMeasure_singleton hp, ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr p.prop.2) _),
      ENNReal.ofReal_pow (sub_nonneg.mpr p.prop.2), hr, sourceCtmcExitSuccess_ofReal]
  induction c with
  | zero => simp [show Ici (0 : ℕ) = univ by ext; simp]
  | succ n ih =>
    have hc : {n} ∪ Ici (n+1) = Ici n := by ext k; simp only [mem_union,mem_singleton_iff,mem_Ici]; omega
    have hd : Disjoint ({n} : Set ℕ) (Ici (n+1)) := by simp
    apply (ENNReal.add_right_inj (measure_ne_top (geometricMeasure p) {n})).mp
    rw [← measure_union hd measurableSet_Ici, hc, ih, hmass, pow_succ, ← mul_add, tsub_add_cancel_of_le hx.le, mul_one]

/-- Scan a proposed observation word, keeping the probability of its completed runs and
the length in self-transitions of its final, still unfinished run. -/
def discreteWordRuns (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1) (w : ℕ → E) : ℕ → ℝ≥0∞ × ℕ
  | 0 => (1,0)
  | n+1 =>
    let (a,c) := discreteWordRuns K hK w n
    if w (n+1) = w n then (a,c+1) else (a * discreteCompletedRunMass K hK (w n) (w (n+1)) c,0)

private theorem word_runs_product (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1) (w : ℕ → E) (n : ℕ) :
    let r := discreteWordRuns K hK w n
    r.1 * K (w n) (w n) ^ r.2 = ∏ j ∈ Finset.range n, K (w j) (w (j+1)) := by
  induction n with
  | zero => simp [discreteWordRuns]
  | succ n ih =>
    dsimp only at ih ⊢
    rw [Finset.prod_range_succ, ← ih]
    by_cases hw : w (n+1) = w n
    · simp [discreteWordRuns,hw,pow_succ,mul_assoc]
    · simp [discreteWordRuns,hw,completed_mass K hK _ _ hw,mul_assoc]

/-- The probability assigned to every observation word by the jump algorithm is the
initial mass times its completed-run probabilities times the final run's survival
probability. These are the ordinary finite trajectory cylinders, also when a word
ends in an absorbing state or in the middle of a holding interval. -/
theorem discrete_jump_simulation_word_law (S : SourceMarkovProcess Ω E) (w : ℕ → E) (n : ℕ) :
    let r := discreteWordRuns S.transition S.transition_row_sum w n
    S.measure {ω | ∀ i : Fin (n+1), S.trajectory ω i = w i} =
      S.initialLaw (w 0) * (r.1 * S.transition (w n) (w n) ^ r.2) := by
  dsimp only
  rw [sourceMarkovProcess_prefix_probability S n (fun i => w i), word_runs_product]
  exact congrArg (S.initialLaw (w 0) * ·) (Fin.prod_univ_eq_prod_range (fun j => S.transition (w j) (w (j+1))) n)

/-- Every realization whose observed words have the run-sampling probabilities has the
original chain's entire trajectory law on the product measurable space. -/
theorem discrete_jump_simulation_law_unique {Ω' : Type*} [MeasurableSpace Ω']
    (S : SourceMarkovProcess Ω E) (Q : Measure Ω') [IsProbabilityMeasure Q] (Y : ℕ → Ω' → E)
    (hY : ∀ t, Measurable (Y t))
    (hwords : ∀ (w : ℕ → E) (n : ℕ),
      let r := discreteWordRuns S.transition S.transition_row_sum w n
      Q {ω | ∀ i : Fin (n+1), Y i ω = w i} =
        S.initialLaw (w 0) * (r.1 * S.transition (w n) (w n) ^ r.2)) :
    Q.map (fun ω t => Y t ω) = S.measure.map S.trajectory := by
  let := S.probability
  apply (trajectoryLaw_eq_iff_prefix_laws Q S.measure Y (fun t ω => S.trajectory ω t) hY
    (sourceMarkovProcess_coordinate_measurable S)).mpr
  intro n
  apply (finiteWordLaw_eq_iff Q S.measure Y (fun t ω => S.trajectory ω t) hY
    (sourceMarkovProcess_coordinate_measurable S) n).mpr
  intro a
  let w (j : ℕ) := if h : j < n+1 then a ⟨j,h⟩ else a 0
  have hw (i : Fin (n+1)) : w i = a i := dite_eq_left i.isLt
  simpa only [hw] using (hwords w n).trans (discrete_jump_simulation_word_law S w n).symm

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E] in
/-- At every observation time, exactly the current run contains that time, and its jump
state recovers the observed value, including on an infinite last holding interval. -/
theorem discrete_jump_simulation_decode (w : ℕ → E) (t : ℕ) :
    ∃ u : ℕ, let r := sourceCtmcChangeCount w t
      discretePathJumpTime w r = ↑u ∧ u ≤ t ∧ (t : WithTop ℕ) < discretePathJumpTime w (r+1) ∧ w t = w u := by
  let r := sourceCtmcChangeCount w t
  have hle : discretePathJumpTime w r ≤ ↑t := (sourceCtmcEmbeddedIndex_le_iff w r t).mpr le_rfl
  have hnext : (t : WithTop ℕ) < discretePathJumpTime w (r+1) :=
    lt_of_not_ge (fun h => (Nat.not_succ_le_self r) ((sourceCtmcEmbeddedIndex_le_iff w (r+1) t).mp h))
  cases hu : discretePathJumpTime w r with
  | top => exact (WithTop.coe_lt_top t).not_ge (hu ▸ hle) |>.elim
  | coe u =>
    have hut := WithTop.coe_le_coe.mp (hu ▸ hle)
    exact ⟨u,hu,hut,hnext,discrete_jump_times_constant w r u t hu hut hnext⟩

end ProSto.Markov
