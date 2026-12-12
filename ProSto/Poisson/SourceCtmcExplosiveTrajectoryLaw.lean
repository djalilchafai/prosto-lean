import ProSto.Poisson.CtmcActualMarkedLawUniqueness
import ProSto.Poisson.CtmcActualWholePathReconstruction
import ProSto.Poisson.SourceCtmcConstruction

open MeasureTheory ProbabilityTheory Set Filter Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false
noncomputable section
namespace ProSto.Poisson
open ProSto.Markov

/-! ch-poisson.tex 1872–1879: «Par le théorème carac-L, le générateur
`Q = D_λ(P-I)` caractérise la loi des trajectoires de `(X_t)_{t∈[0,T_∞)}`»,
WITHOUT the non-explosion assumption (which the source only adds afterwards).

Model `SourceCtmcRawConstruction`: the original construction (embedded chain
with kernel `P`, positive rates, independent clock array independent of the
chain) with no non-explosion field. The accepted carac-L chain of results
used non-explosion only to identify the continuous jump times with the
embedded clock; here everything is redone with the embedded clock
`S_n = T_{J_n}` directly: the holding durations on each run atom are the fixed
clock-block sums (`sourceCtmc_embedded_run_duration`), whence the
Gamma/geometric mixture, the exponential prefix law, the generator prefix law,
the live marked-prefix law and the whole marked law
(`sourceCtmcRaw_marked_law_only_generator`). Then the path on `[0,T_∞)` is a
measurable function of the marks: `T_∞ = sup_n S_n` almost surely (after
absorption, the constant clock row diverges a.s.), and `X_t` is reconstructed
from the marks at every `t < T_∞`. -/
variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E]
  [MeasurableSpace E] [MeasurableSingletonClass E]

/-- Holding durations read from the embedded clock (no continuous infimum, no
non-explosion): `S_{j+1} - S_j` with `S_j = T_{J_j}`. -/
def sourceCtmcEmbeddedDurationVector (S : SourceMarkovProcess Ω E)
    (A : E × ℕ → Ω → ℝ) (r : ℕ) (ω : Ω) (j : Fin r) : ℝ :=
  (sourceCtmcActualEmbeddedTime S A (j.val+1) ω - sourceCtmcActualEmbeddedTime S A j.val ω).toReal

theorem sourceCtmcEmbeddedDurationVector_measurable (S : SourceMarkovProcess Ω E)
    (A : E × ℕ → Ω → ℝ) (hA : ∀ q, Measurable (A q)) (r : ℕ) :
    Measurable (sourceCtmcEmbeddedDurationVector S A r) := by
  apply measurable_pi_iff.mpr
  intro j
  exact ((sourceCtmcActualEmbeddedTime_measurable S A hA (j.val+1)).sub
    (sourceCtmcActualEmbeddedTime_measurable S A hA j.val)).ennreal_toReal

/-- Pathwise: on a run atom the embedded durations are the fixed run sums. -/
theorem sourceCtmc_embedded_run_duration {E : Type*} (z : ℕ → E) (a : E × ℕ → ℝ)
    (hp : ∀ k, 0 < a (z k, k)) (x : ℕ → E) (m : ℕ → ℕ) (r : ℕ)
    (hz : z ∈ sourceCtmcRunAtom x m r) (j : ℕ) (hj : j < r) :
    (sourceCtmcEmbeddedClock z (fun k => a (z k, k)) (j+1) -
      sourceCtmcEmbeddedClock z (fun k => a (z k, k)) j).toReal =
      ∑ i : Fin (m j+1), a (x j, sourceCtmcRunBoundary m j + i.val) := by
  set w : ℕ → ℝ := fun k => a (z k, k)
  set b := sourceCtmcRunBoundary m j
  have h0 := hz j hj.le
  have h1 := hz (j+1) (by omega)
  rw [sourceCtmcRunBoundary_succ] at h1
  unfold sourceCtmcEmbeddedClock
  rw [h0.1, h1.1]
  change (ENNReal.ofReal (sourcePoissonArrival w (b + (m j + 1))) -
    ENNReal.ofReal (sourcePoissonArrival w b)).toReal = _
  have hnn := sourceCtmcArrival_nonneg w hp b
  rw [← ENNReal.ofReal_sub _ hnn]
  have hsplit : sourcePoissonArrival w (b + (m j + 1)) - sourcePoissonArrival w b =
      ∑ i ∈ Finset.range (m j + 1), w (b + i) := by
    unfold sourcePoissonArrival
    rw [Finset.sum_range_add]; ring
  rw [hsplit, ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => (hp _).le),
    ← Fin.sum_univ_eq_sum_range (fun i => w (b + i)) (m j + 1)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hconst : z (b + i.val) = z b := by
    refine sourceCtmcEmbeddedIndex_constant_before_next z j b (b + i.val) h0.1 (by omega) ?_
    rw [h1.1]
    have hlt : b + i.val < sourceCtmcRunBoundary m j + (m j + 1) := by have := i.isLt; omega
    exact_mod_cast hlt
  simp only [w]
  rw [hconst, h0.2]

theorem sourceCtmc_embedded_run_clock_restricted_law (S : SourceMarkovProcess Ω E)
    (A : E × ℕ → Ω → ℝ) (hA : ∀ q, Measurable (A q)) (rate : E → ℝ)
    (hr : ∀ x, 0 < rate x)
    (hlaw : ∀ q, HasLaw (A q) (expMeasure (rate q.1)) S.measure) (hi : iIndepFun A S.measure)
    (hZA : IndepFun S.trajectory (fun ω q => A q ω) S.measure)
    (x : ℕ → E) (m : ℕ → ℕ) (r : ℕ) :
    (S.measure.restrict (S.trajectory ⁻¹' sourceCtmcRunAtom x m r)).map
        (sourceCtmcEmbeddedDurationVector S A r) =
      S.measure (S.trajectory ⁻¹' sourceCtmcRunAtom x m r) •
        Measure.pi (fun j : Fin r => gammaMeasure ((m j.val : ℝ)+1) (rate (x j.val))) := by
  let := S.probability
  have hC := sourceCtmcRunAtom_measurable S x m r
  have hp := sourceCtmc_waits_positive_ae S.measure (fun k ω => S.trajectory ω k) A rate hr hlaw
  have hp' := Filter.Eventually.filter_mono (Measure.absolutelyContinuous_restrict
    (μ := S.measure) (s := S.trajectory ⁻¹' sourceCtmcRunAtom x m r)).ae_le hp
  have he : sourceCtmcEmbeddedDurationVector S A r
      =ᵐ[S.measure.restrict (S.trajectory ⁻¹' sourceCtmcRunAtom x m r)]
      sourceCtmcFixedRunSums A x m r := by
    filter_upwards [hp', ae_restrict_mem hC] with ω hg hω
    funext j
    exact sourceCtmc_embedded_run_duration (S.trajectory ω) (fun q => A q ω) hg x m r hω j.val j.isLt
  rw [Measure.map_congr he]
  exact sourceCtmc_fixed_run_clock_restricted_law S A hA rate hr hlaw hi hZA x m r

/-- Raw joint-prefix law before normalizing or summing the count vectors. -/
theorem sourceCtmc_embedded_finite_run_mixture (S : SourceMarkovProcess Ω E)
    (A : E × ℕ → Ω → ℝ) (hA : ∀ q, Measurable (A q)) (rate : E → ℝ)
    (hr : ∀ x,0 < rate x)
    (hlaw : ∀ q,HasLaw (A q) (expMeasure (rate q.1)) S.measure) (hi : iIndepFun A S.measure)
    (hZA : IndepFun S.trajectory (fun ω q => A q ω) S.measure)
    (x : ℕ → E) (r : ℕ) (hxy : ∀ j,j < r → x (j+1) ≠ x j) :
    (S.measure.restrict (S.trajectory ⁻¹' sourceCtmcFiniteJumpStateEvent x r)).map
      (sourceCtmcEmbeddedDurationVector S A r) =
      Measure.sum (fun m : Fin r → ℕ =>
        (S.initialLaw (x 0) * ∏ j ∈ Finset.range r,
          (S.transition (x j) (x j) ^ sourceCtmcExtendRunCounts m j * S.transition (x j) (x (j+1)))) •
        Measure.pi (fun j : Fin r => gammaMeasure ((m j : ℝ)+1) (rate (x j.val)))) := by
  have hV := (sourceCtmcEmbeddedDurationVector_measurable S A hA r).aemeasurable (μ := S.measure)
  have hu : S.trajectory ⁻¹' sourceCtmcFiniteJumpStateEvent x r =
      ⋃ m : Fin r → ℕ, S.trajectory ⁻¹' sourceCtmcRunAtom x (sourceCtmcExtendRunCounts m) r := by
    rw [sourceCtmc_finite_state_eq_union_counts,Set.preimage_iUnion]
  have hd : Pairwise (Function.onFun Disjoint
      (fun m : Fin r → ℕ => S.trajectory ⁻¹' sourceCtmcRunAtom x (sourceCtmcExtendRunCounts m) r)) := by
    intro m l hml
    change Disjoint (S.trajectory ⁻¹' sourceCtmcRunAtom x (sourceCtmcExtendRunCounts m) r)
      (S.trajectory ⁻¹' sourceCtmcRunAtom x (sourceCtmcExtendRunCounts l) r)
    rw [Set.disjoint_left]
    intro ω hm hl
    exact (Set.disjoint_left.mp (sourceCtmc_run_count_atoms_disjoint x r hml)) hm hl
  have hrestr := Measure.restrict_iUnion (μ := S.measure) hd
    (fun m => sourceCtmcRunAtom_measurable S x (sourceCtmcExtendRunCounts m) r)
  rw [hu,hrestr]
  have hsumV : AEMeasurable (sourceCtmcEmbeddedDurationVector S A r)
      (Measure.sum (fun m : Fin r → ℕ => S.measure.restrict
        (S.trajectory ⁻¹' sourceCtmcRunAtom x (sourceCtmcExtendRunCounts m) r))) := by
    rw [← hrestr]
    exact hV.restrict
  rw [Measure.map_sum hsumV]
  congr 1
  funext m
  rw [sourceCtmc_embedded_run_clock_restricted_law S A hA rate hr hlaw hi hZA x
    (sourceCtmcExtendRunCounts m) r,sourceCtmcRunAtom_mass S x (sourceCtmcExtendRunCounts m) r hxy]
  have hm : ∀ j : Fin r, sourceCtmcExtendRunCounts m j.val = m j := fun j => by
    simp [sourceCtmcExtendRunCounts, j.isLt]
  simp only [hm]

theorem sourceCtmc_embedded_finite_run_exponential_law (S : SourceMarkovProcess Ω E)
    (A : E × ℕ → Ω → ℝ) (hA : ∀ q, Measurable (A q)) (rate : E → ℝ)
    (hr : ∀ x,0 < rate x)
    (hlaw : ∀ q,HasLaw (A q) (expMeasure (rate q.1)) S.measure) (hi : iIndepFun A S.measure)
    (hZA : IndepFun S.trajectory (fun ω q => A q ω) S.measure)
    (x : ℕ → E) (r : ℕ) (hxy : ∀ j,j < r → x (j+1) ≠ x j)
    (hnonabs : ∀ j,j < r → S.transition (x j) (x j) < 1) :
    (S.measure.restrict (S.trajectory ⁻¹' sourceCtmcFiniteJumpStateEvent x r)).map
      (sourceCtmcEmbeddedDurationVector S A r) =
      (S.initialLaw (x 0) * ∏ j : Fin r, sourceCtmcDiscreteExitRow S.transition (x j.val) (x (j.val+1))) •
        Measure.pi (fun j : Fin r => expMeasure (-sourceCtmcGenerator rate S.transition (x j.val) (x j.val))) := by
  rw [sourceCtmc_embedded_finite_run_mixture S A hA rate hr hlaw hi hZA x r hxy]
  let p : Fin r → unitInterval := fun j => sourceCtmcExitSuccess S.transition S.transition_row_sum (x j.val)
  let c := S.initialLaw (x 0) * ∏ j : Fin r, sourceCtmcDiscreteExitRow S.transition (x j.val) (x (j.val+1))
  have hfactor (m : Fin r → ℕ) :
      S.initialLaw (x 0) * ∏ j ∈ Finset.range r,
        (S.transition (x j) (x j) ^ sourceCtmcExtendRunCounts m j * S.transition (x j) (x (j+1))) =
      c * ∏ j : Fin r, ENNReal.ofReal ((1-(p j : ℝ))^(m j)*(p j : ℝ)) := by
    rw [← Fin.prod_univ_eq_prod_range]
    have hprod : (∏ j : Fin r, S.transition (x j.val) (x j.val) ^ sourceCtmcExtendRunCounts m j.val *
        S.transition (x j.val) (x (j.val+1))) =
        ∏ j : Fin r, ENNReal.ofReal ((1-(p j : ℝ))^(m j)*(p j : ℝ)) *
          sourceCtmcDiscreteExitRow S.transition (x j.val) (x (j.val+1)) := by
      apply Finset.prod_congr rfl
      intro j _
      have hg := sourceCtmc_geometric_exit_atom_factor S.transition S.transition_row_sum (x j.val)
        (hnonabs j.val j.isLt) (m j) (x (j.val+1))
      rw [geometricMeasure_singleton (sourceCtmcExitSuccess_ne_zero S.transition S.transition_row_sum
        (x j.val) (hnonabs j.val j.isLt)),ite_eq_right (hxy j.val j.isLt)] at hg
      simpa [p,sourceCtmcExtendRunCounts,j.isLt] using hg.symm
    rw [hprod,Finset.prod_mul_distrib]
    dsimp only [c]
    ac_rfl
  simp_rw [hfactor,mul_smul]
  rw [sourceCtmc_sum_smul]
  have hm := sourceCtmc_finite_geometric_gamma_mixture r p (fun j => rate (x j.val))
    (fun j => sourceCtmcExitSuccess_ne_zero S.transition S.transition_row_sum (x j.val) (hnonabs j.val j.isLt))
    (fun j => hr (x j.val))
  rw [hm]
  rw [← mul_smul]
  apply congrArg (fun M : Measure (Fin r → ℝ) => c • M)
  refine congrArg Measure.pi (funext fun j => ?_)
  rw [sourceCtmcGenerator_exit_rate rate S.transition S.transition_row_sum]

/-- The complete finite actual jump-state/holding-duration prefix measure
is a function of the original initial law and the generator alone. -/
theorem sourceCtmc_embedded_generator_prefix_law (S : SourceMarkovProcess Ω E)
    (A : E × ℕ → Ω → ℝ) (hA : ∀ q,Measurable (A q)) (rate : E → ℝ) (hr : ∀ x,0 < rate x)
    (hlaw : ∀ q,HasLaw (A q) (expMeasure (rate q.1)) S.measure) (hi : iIndepFun A S.measure)
    (hZA : IndepFun S.trajectory (fun ω q => A q ω) S.measure)
    (x : ℕ → E) (r : ℕ) :
    (S.measure.restrict (S.trajectory ⁻¹' sourceCtmcFiniteJumpStateEvent x r)).map
      (sourceCtmcEmbeddedDurationVector S A r) =
      sourceCtmcGeneratorPrefixLaw S.initialLaw (sourceCtmcGenerator rate S.transition) x r := by
  by_cases hxy : ∀ j,j < r → x (j+1) ≠ x j
  · by_cases hn : ∀ j,j < r → S.transition (x j) (x j) < 1
    · rw [sourceCtmc_embedded_finite_run_exponential_law S A hA rate hr hlaw hi hZA x r hxy hn]
      unfold sourceCtmcGeneratorPrefixLaw
      rw [ite_eq_left hxy]
      congr 1
      apply congrArg (fun c : ℝ≥0∞ => S.initialLaw (x 0) * c)
      apply Finset.prod_congr rfl
      intro j _
      have he := sourceCtmcGenerator_exit_destination rate hr S.transition S.transition_row_sum (x j.val)
        (hn j.val j.isLt) (x (j.val+1)) (hxy j.val j.isLt)
      simpa only [sourceCtmcDiscreteExitMeasure_singleton] using he
    · push_neg at hn
      obtain ⟨j,hjr,hnot⟩ := hn
      have hle : S.transition (x j) (x j) ≤ 1 := by rw [← S.transition_row_sum (x j)]; exact ENNReal.le_tsum (x j)
      have hdiag : S.transition (x j) (x j) = 1 := le_antisymm hle hnot
      have hoff := sourceCtmc_transition_offdiag_zero_of_diag_one S.transition S.transition_row_sum
        (x j) hdiag (x (j+1)) (hxy j hjr)
      have hQ : sourceCtmcGenerator rate S.transition (x j) (x j) = 0 :=
        (sourceCtmcGenerator_diagonal_zero_iff rate hr S.transition S.transition_row_sum (x j)).mpr hdiag
      have hprod : (∏ i : Fin r, ENNReal.ofReal
          (-sourceCtmcGenerator rate S.transition (x i.val) (x (i.val+1)) /
            sourceCtmcGenerator rate S.transition (x i.val) (x i.val))) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ (⟨j,hjr⟩ : Fin r))
        simp [hQ]
      have hraw := sourceCtmc_embedded_finite_run_mixture S A hA rate hr hlaw hi hZA x r hxy
      have hzero (m : Fin r → ℕ) :
          (S.initialLaw (x 0) * ∏ k ∈ Finset.range r,
            (S.transition (x k) (x k) ^ sourceCtmcExtendRunCounts m k * S.transition (x k) (x (k+1)))) = 0 := by
        have hp : (∏ k ∈ Finset.range r,
            (S.transition (x k) (x k) ^ sourceCtmcExtendRunCounts m k * S.transition (x k) (x (k+1)))) = 0 := by
          apply Finset.prod_eq_zero (Finset.mem_range.mpr hjr)
          rw [hoff,mul_zero]
        rw [hp,mul_zero]
      simp_rw [hzero,zero_smul] at hraw
      simpa [sourceCtmcGeneratorPrefixLaw,hxy,hprod] using hraw
  · push Not at hxy
    obtain ⟨j,hjr,he⟩ := hxy
    have hfalse : ¬ ∀ j,j < r → x (j+1) ≠ x j := by
      intro h
      exact h j hjr he
    rw [sourceCtmcFiniteJumpStateEvent_empty_of_repeat x r j hjr he]
    simp [sourceCtmcGeneratorPrefixLaw,hfalse]


/-- Absolute finite embedded clocks are the cumulative embedded durations. -/
theorem sourceCtmc_embedded_cumulative_durations (S : SourceMarkovProcess Ω E)
    (A : E × ℕ → Ω → ℝ) (ω : Ω) (r : ℕ)
    (hp : ∀ k,0 < sourceCtmcWait (fun k ω => S.trajectory ω k) A k ω)
    (hf : sourceCtmcEmbeddedIndex (S.trajectory ω) r ≠ ⊤) (j : Fin (r+1)) :
    sourceCtmcCumulativeDurations r (sourceCtmcEmbeddedDurationVector S A r ω) j =
      (sourceCtmcActualEmbeddedTime S A j.val ω).toReal := by
  have hmono : Monotone (fun n => sourceCtmcActualEmbeddedTime S A n ω) :=
    fun i k hik => sourceCtmcEmbeddedClock_monotone (S.trajectory ω) _ hp hik
  have hfinite (k : ℕ) (hk : k ≤ r) : sourceCtmcActualEmbeddedTime S A k ω ≠ ∞ := by
    apply (sourceCtmcClockAt_ne_top_iff _ _).mpr
    intro ht
    have hle := sourceCtmcEmbeddedIndex_monotone (S.trajectory ω) hk
    rw [ht] at hle
    exact hf (top_le_iff.mp hle)
  have hsum : ∀ k, k ≤ r → (∑ i ∈ Finset.range k,
      (sourceCtmcActualEmbeddedTime S A (i+1) ω - sourceCtmcActualEmbeddedTime S A i ω).toReal) =
      (sourceCtmcActualEmbeddedTime S A k ω).toReal := by
    intro k
    induction k with
    | zero => simp [sourceCtmcActualEmbeddedTime]
    | succ k ih =>
      intro hk
      rw [Finset.sum_range_succ, ih (by omega),
        ENNReal.toReal_sub_of_le (hmono (show k ≤ k+1 by omega)) (hfinite (k+1) hk)]
      ring
  rw [← hsum j.val (by omega)]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [sourceCtmcCumulativeDurations, sourceCtmcEmbeddedDurationVector,
    dite_eq_left (show k < r by have := Finset.mem_range.mp hk; omega)]

theorem sourceCtmc_embedded_marked_prefix_on_states (S : SourceMarkovProcess Ω E)
    (A : E × ℕ → Ω → ℝ) (hA : ∀ q,Measurable (A q)) (rate : E → ℝ) (hr : ∀ x,0 < rate x)
    (hlaw : ∀ q,HasLaw (A q) (expMeasure (rate q.1)) S.measure) (hi : iIndepFun A S.measure)
    (hZA : IndepFun S.trajectory (fun ω q => A q ω) S.measure)
    (x : ℕ → E) (r : ℕ) :
    (S.measure.restrict (S.trajectory ⁻¹' sourceCtmcFiniteJumpStateEvent x r)).map
      (sourceCtmcKilledPrefix r ∘ sourceCtmcActualMarkedPath S A) =
      (sourceCtmcGeneratorPrefixLaw S.initialLaw (sourceCtmcGenerator rate S.transition) x r).map
        (sourceCtmcPrefixFromDurations x r) := by
  let := S.probability
  let C := S.trajectory ⁻¹' sourceCtmcFiniteJumpStateEvent x r
  have hC : MeasurableSet C := sourceCtmcFiniteJumpStateEvent_measurable S x r
  have hp := sourceCtmc_waits_positive_ae S.measure (fun k ω => S.trajectory ω k) A rate hr hlaw
  have hg := Filter.Eventually.filter_mono
    (Measure.absolutelyContinuous_restrict (μ := S.measure) (s := C)).ae_le hp
  have he : sourceCtmcKilledPrefix r ∘ sourceCtmcActualMarkedPath S A =ᵐ[S.measure.restrict C]
      sourceCtmcPrefixFromDurations x r ∘ sourceCtmcEmbeddedDurationVector S A r := by
    filter_upwards [hg,ae_restrict_mem hC] with ω hgood hω
    have hf : sourceCtmcEmbeddedIndex (S.trajectory ω) r ≠ ⊤ := by
      obtain ⟨u,hu,_⟩ := hω r le_rfl
      rw [hu]
      exact WithTop.coe_ne_top
    funext j
    obtain ⟨u,hu,hx⟩ := hω j.val (by omega)
    have hfin : sourceCtmcEmbeddedIndex (S.trajectory ω) j.val ≠ ⊤ := by
      rw [hu]; exact WithTop.coe_ne_top
    change sourceCtmcActualMark S A j.val ω = sourceCtmcPrefixFromDurations x r
      (sourceCtmcEmbeddedDurationVector S A r ω) j
    unfold sourceCtmcActualMark sourceCtmcPrefixFromDurations
    rw [ite_eq_right hfin]
    apply congrArg Sum.inl
    apply Prod.ext
    · unfold sourceCtmcEmbeddedState
      rw [hu]
      change S.trajectory ω u = x j.val
      exact hx
    · exact (sourceCtmc_embedded_cumulative_durations S A ω r hgood hf j).symm
  have hV := (sourceCtmcEmbeddedDurationVector_measurable S A hA r).aemeasurable (μ := S.measure)
  rw [Measure.map_congr he]
  rw [← AEMeasurable.map_map_of_aemeasurable
    (sourceCtmcPrefixFromDurations_measurable x r).aemeasurable hV.restrict]
  rw [sourceCtmc_embedded_generator_prefix_law S A hA rate hr hlaw hi hZA x r]

/-- The original construction of ch-poisson.tex 1415–1421 with no
non-explosion assumption: an embedded chain with kernel `P`, positive rates,
and an independent clock array, independent of the chain. -/
structure SourceCtmcRawConstruction (Ω E : Type*) [MeasurableSpace Ω] [Countable E]
    [MeasurableSpace E] [MeasurableSingletonClass E] where
  chain : SourceMarkovProcess Ω E
  waits : E × ℕ → Ω → ℝ
  measurable_waits : ∀ q, Measurable (waits q)
  rate : E → ℝ
  rate_pos : ∀ x, 0 < rate x
  wait_law : ∀ q, HasLaw (waits q) (expMeasure (rate q.1)) chain.measure
  independent_waits : iIndepFun waits chain.measure
  independent_chain_waits : IndepFun chain.trajectory (fun ω q => waits q ω) chain.measure

namespace SourceCtmcRawConstruction

/-- `Q = D_λ(P - I)`. -/
def generator (C : SourceCtmcRawConstruction Ω E) : E → E → ℝ :=
  sourceCtmcGenerator C.rate C.chain.transition

/-- `X_t = Z_{N_t}` (meaningful for `t < T_∞`). -/
def path (C : SourceCtmcRawConstruction Ω E) : Ω → ℝ≥0 → E := sourceCtmcActualPath C.chain C.waits

/-- The marked jump sequence `(X_{S_n}, S_n)`, cemetery after the last jump. -/
def marks (C : SourceCtmcRawConstruction Ω E) : Ω → ℕ → (E × ℝ) ⊕ Unit :=
  sourceCtmcActualMarkedPath C.chain C.waits

/-- The explosion time `T_∞`. -/
def explosionTime (C : SourceCtmcRawConstruction Ω E) (ω : Ω) : ℝ≥0∞ :=
  nonExplosionTotalTime (sourceCtmcHolding (fun k ω => C.chain.trajectory ω k) C.waits) ω

theorem marks_measurable (C : SourceCtmcRawConstruction Ω E) : Measurable C.marks :=
  sourceCtmcActualMarkedPath_measurable C.chain C.waits C.measurable_waits

theorem live_marked_prefix_formula (C : SourceCtmcRawConstruction Ω E) (d : E) (r : ℕ) :
    ((C.chain.measure.map C.marks).restrict (sourceCtmcKilledAlive r)).map (sourceCtmcKilledPrefix r) =
      Measure.sum (fun v : Fin (r+1) → E =>
        (sourceCtmcGeneratorPrefixLaw C.chain.initialLaw C.generator (sourceCtmcExtendRunStates d v) r).map
          (sourceCtmcPrefixFromDurations (sourceCtmcExtendRunStates d v) r)) := by
  rw [Measure.restrict_map C.marks_measurable (sourceCtmcKilledAlive_measurable r),
    Measure.map_map (sourceCtmcKilledPrefix_measurable r) C.marks_measurable]
  have he : C.marks ⁻¹' sourceCtmcKilledAlive r =
      {ω | sourceCtmcEmbeddedIndex (C.chain.trajectory ω) r ≠ ⊤} := by
    ext ω
    exact sourceCtmcActualMark_alive_iff C.chain C.waits r ω
  rw [he]
  have hu : {ω | sourceCtmcEmbeddedIndex (C.chain.trajectory ω) r ≠ ⊤} =
      ⋃ v : Fin (r+1) → E, C.chain.trajectory ⁻¹'
        sourceCtmcFiniteJumpStateEvent (sourceCtmcExtendRunStates d v) r := by
    change C.chain.trajectory ⁻¹' {z | sourceCtmcEmbeddedIndex z r ≠ ⊤} = _
    rw [sourceCtmc_live_eq_union_state_prefix d r,Set.preimage_iUnion]
  have hd : Pairwise (Function.onFun Disjoint (fun v : Fin (r+1) → E => C.chain.trajectory ⁻¹'
      sourceCtmcFiniteJumpStateEvent (sourceCtmcExtendRunStates d v) r)) := by
    intro v w hvw
    rw [Function.onFun,Set.disjoint_left]
    exact fun _ hv hw => Set.disjoint_left.mp (sourceCtmc_state_prefix_atoms_disjoint d r hvw) hv hw
  rw [hu,Measure.restrict_iUnion hd (fun v => sourceCtmcFiniteJumpStateEvent_measurable C.chain _ r),
    Measure.map_sum ((sourceCtmcKilledPrefix_measurable r).comp C.marks_measurable).aemeasurable]
  congr 1
  funext v
  exact sourceCtmc_embedded_marked_prefix_on_states C.chain C.waits C.measurable_waits C.rate C.rate_pos
    C.wait_law C.independent_waits C.independent_chain_waits _ r

theorem mark_law_initial_alive (C : SourceCtmcRawConstruction Ω E) :
    ∀ᵐ z ∂C.chain.measure.map C.marks, z ∈ sourceCtmcKilledAlive 0 := by
  apply (ae_map_iff C.marks_measurable.aemeasurable (sourceCtmcKilledAlive_measurable 0)).mpr
  apply Filter.Eventually.of_forall
  intro ω
  apply (sourceCtmcActualMark_alive_iff C.chain C.waits 0 ω).mpr
  simp

end SourceCtmcRawConstruction

variable {Ω' : Type*} [MeasurableSpace Ω']

/-- The law of the marked jump sequence of a possibly explosive chain depends only
on the initial law and the generator. -/
theorem sourceCtmcRaw_marked_law_only_generator
    (C : SourceCtmcRawConstruction Ω E) (D : SourceCtmcRawConstruction Ω' E)
    (hν : C.chain.initialLaw = D.chain.initialLaw) (hQ : C.generator = D.generator) :
    C.chain.measure.map C.marks = D.chain.measure.map D.marks := by
  let := C.chain.probability
  let := D.chain.probability
  have hne : Nonempty E := by
    by_contra h
    let : IsEmpty E := not_nonempty_iff.mp h
    have hs := C.chain.initialLaw_sum
    simp at hs
  obtain ⟨d⟩ := hne
  apply sourceCtmc_killed_whole_law_unique _ _ C.mark_law_initial_alive D.mark_law_initial_alive
  intro r
  rw [C.live_marked_prefix_formula d r, D.live_marked_prefix_formula d r, hν, hQ]

/-! ### The path on `[0,T_∞)` is a function of the marked jump sequence -/

theorem sourceCtmcMark_time_raw (S : SourceMarkovProcess Ω E) (A : E × ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    sourceCtmcMarkTime (sourceCtmcActualMarkedPath S A ω n) = sourceCtmcActualEmbeddedTime S A n ω := by
  change sourceCtmcMarkTime (sourceCtmcActualMark S A n ω) = _
  cases hU : sourceCtmcEmbeddedIndex (S.trajectory ω) n with
  | top =>
    simp [sourceCtmcActualMark,sourceCtmcMarkTime,hU,sourceCtmcActualEmbeddedTime,
      sourceCtmcEmbeddedClock,sourceCtmcClockAt]
  | coe u =>
    have hf : sourceCtmcActualEmbeddedTime S A n ω ≠ ∞ := by
      apply (sourceCtmcClockAt_ne_top_iff _ _).mpr
      rw [hU]
      exact WithTop.coe_ne_top
    have hn : sourceCtmcEmbeddedIndex (S.trajectory ω) n ≠ ⊤ := by rw [hU]; exact WithTop.coe_ne_top
    unfold sourceCtmcActualMark
    rw [ite_eq_right hn]
    exact ENNReal.ofReal_toReal hf

theorem sourceCtmcMark_state_raw (S : SourceMarkovProcess Ω E) (A : E × ℕ → Ω → ℝ) (d : E)
    (n u : ℕ) (ω : Ω) (hU : sourceCtmcEmbeddedIndex (S.trajectory ω) n = (u : WithTop ℕ)) :
    sourceCtmcMarkState d (sourceCtmcActualMarkedPath S A ω n) = S.trajectory ω u := by
  have hn : sourceCtmcEmbeddedIndex (S.trajectory ω) n ≠ ⊤ := by rw [hU]; exact WithTop.coe_ne_top
  change sourceCtmcMarkState d (sourceCtmcActualMark S A n ω) = _
  unfold sourceCtmcActualMark
  rw [ite_eq_right hn]
  change sourceCtmcEmbeddedState S n ω = _
  unfold sourceCtmcEmbeddedState
  rw [hU]
  rfl

theorem sourceCtmcCount_threshold_of_lt (w : ℕ → ℝ) (hp : ∀ k,0 < w k) (t : ℝ≥0) (K : ℕ)
    (hK : (t : ℝ) < sourcePoissonArrival w K) (u : ℕ) :
    sourcePoissonArrival w u ≤ (t : ℝ) ↔ u ≤ sourcePoissonCount w t := by
  have hb := (sourcePoissonCount_eq_iff_bracket_of_lt w hp t t.prop K hK _).mp rfl
  have hm := (sourcePoissonArrival_strictMono w hp).monotone
  constructor
  · intro h
    by_contra hn
    have hle : sourcePoissonCount w t+1 ≤ u := by omega
    exact (hb.2.trans_le ((hm hle).trans h)).false
  · exact fun h => (hm h).trans hb.1

theorem sourceCtmcEmbeddedClock_threshold_of_lt (z : ℕ → E) (w : ℕ → ℝ)
    (hp : ∀ k,0 < w k) (t : ℝ≥0) (K : ℕ) (hK : (t : ℝ) < sourcePoissonArrival w K) (n : ℕ) :
    sourceCtmcEmbeddedClock z w n ≤ (t : ℝ≥0∞) ↔ n ≤ sourceCtmcChangeCount z (sourcePoissonCount w t) := by
  rw [← sourceCtmcEmbeddedIndex_le_iff]
  cases hU : sourceCtmcEmbeddedIndex z n with
  | top => simp [sourceCtmcEmbeddedClock,hU,sourceCtmcClockAt]
  | coe u =>
    change sourceCtmcClockAt w (sourceCtmcEmbeddedIndex z n) ≤ (t : ℝ≥0∞) ↔
      (u : WithTop ℕ) ≤ (sourcePoissonCount w t : WithTop ℕ)
    rw [hU]
    have hleft : sourceCtmcClockAt w (u : WithTop ℕ) ≤ (t : ℝ≥0∞) ↔
        sourcePoissonArrival w u ≤ (t : ℝ) :=
      (Iff.of_eq (congrArg (fun s : ℝ≥0∞ => s ≤ (t : ℝ≥0∞))
        (sourceCtmcClockAt_eq_arrivalNN w hp u))).trans ENNReal.coe_le_coe
    exact hleft.trans ((sourceCtmcCount_threshold_of_lt w hp t K hK u).trans WithTop.coe_le_coe.symm)

theorem sourceCtmcClockPath_constant_before_next_of_lt (z : ℕ → E) (w : ℕ → ℝ)
    (hp : ∀ k,0 < w k) (n u : ℕ) (hU : sourceCtmcEmbeddedIndex z n = (u : WithTop ℕ)) (t : ℝ≥0)
    (K : ℕ) (hK : (t : ℝ) < sourcePoissonArrival w K)
    (hstart : sourcePoissonArrival w u ≤ (t : ℝ))
    (hbefore : (t : ℝ≥0∞) < sourceCtmcEmbeddedClock z w (n+1)) :
    sourceCtmcClockPath z w t = z u := by
  have hlo := (sourceCtmcCount_threshold_of_lt w hp t K hK u).mp hstart
  have hhi : (sourcePoissonCount w t : WithTop ℕ) < sourceCtmcEmbeddedIndex z (n+1) := by
    cases hv : sourceCtmcEmbeddedIndex z (n+1) with
    | top => exact WithTop.coe_lt_top _
    | coe v =>
      refine WithTop.coe_lt_coe.mpr (show sourcePoissonCount w t < v from ?_)
      by_contra hn
      have ht := (sourceCtmcCount_threshold_of_lt w hp t K hK v).mpr
        (show v ≤ sourcePoissonCount w t by omega)
      have hbad : sourceCtmcEmbeddedClock z w (n+1) ≤ (t : ℝ≥0∞) := by
        change sourceCtmcClockAt w (sourceCtmcEmbeddedIndex z (n+1)) ≤ _
        rw [hv]
        exact (ENNReal.ofReal_le_ofReal ht).trans_eq ENNReal.ofReal_coe_nnreal
      exact hbefore.not_ge hbad
  exact sourceCtmcEmbeddedIndex_constant_before_next z n u _ hU hlo hhi

/-- Pathwise reconstruction of `X_t` from the marks, at every `t` below some
arrival time (in particular for `t < T_∞`). -/
theorem sourceCtmc_raw_reconstruction (S : SourceMarkovProcess Ω E) (A : E × ℕ → Ω → ℝ)
    (d : E) (ω : Ω) (hp : ∀ k,0 < sourceCtmcWait (fun k ω => S.trajectory ω k) A k ω)
    (t : ℝ≥0) (K : ℕ)
    (hK : (t : ℝ) < sourcePoissonArrival (fun j => sourceCtmcWait (fun k ω => S.trajectory ω k) A j ω) K) :
    sourceCtmcReconstructPath d (sourceCtmcActualMarkedPath S A ω) t = sourceCtmcActualPath S A ω t := by
  let z := S.trajectory ω
  let w : ℕ → ℝ := fun k => sourceCtmcWait (fun k ω => S.trajectory ω k) A k ω
  let R := sourceCtmcChangeCount z (sourcePoissonCount w t)
  have hthreshold (n : ℕ) : sourceCtmcMarkTime (sourceCtmcActualMarkedPath S A ω n) ≤ (t : ℝ≥0∞) ↔ n ≤ R := by
    rw [sourceCtmcMark_time_raw]
    exact sourceCtmcEmbeddedClock_threshold_of_lt z w hp t K hK n
  have hafter : (t : ℝ≥0∞) < sourceCtmcMarkTime (sourceCtmcActualMarkedPath S A ω (R+1)) := by
    apply lt_of_not_ge
    intro h
    have := (hthreshold (R+1)).mp h
    omega
  have hE : ∃ k,(t : ℝ≥0∞) < sourceCtmcMarkTime (sourceCtmcActualMarkedPath S A ω k) := ⟨R+1,hafter⟩
  have hcut : sourceCtmcMarkCut t (sourceCtmcActualMarkedPath S A ω) = R+1 := by
    unfold sourceCtmcMarkCut
    apply (Nat.find_eq_iff _).mpr
    constructor
    · intro _
      exact hafter
    · intro j hj hpred
      exact (not_lt_of_ge ((hthreshold j).mpr (by omega))) (hpred hE)
  have hcur : sourceCtmcEmbeddedIndex z R ≤ (sourcePoissonCount w t : WithTop ℕ) :=
    (sourceCtmcEmbeddedIndex_le_iff z R _).mpr le_rfl
  obtain ⟨u,hU⟩ : ∃ u : ℕ,sourceCtmcEmbeddedIndex z R = (u : WithTop ℕ) := by
    cases hu : sourceCtmcEmbeddedIndex z R with
    | top => simp [hu] at hcur
    | coe u => exact ⟨u,rfl⟩
  have huN : u ≤ sourcePoissonCount w t := by rw [hU] at hcur; exact WithTop.coe_le_coe.mp hcur
  have hstart := (sourceCtmcCount_threshold_of_lt w hp t K hK u).mpr huN
  have hnext : (t : ℝ≥0∞) < sourceCtmcEmbeddedClock z w (R+1) := by
    rw [sourceCtmcMark_time_raw] at hafter
    exact hafter
  have hstate := sourceCtmcClockPath_constant_before_next_of_lt z w hp R u hU t K hK hstart hnext
  unfold sourceCtmcReconstructPath
  rw [hcut,Nat.pred_succ,sourceCtmcMark_state_raw S A d R u ω hU]
  exact hstate.symm

/-- Supremum of the mark times (`T_∞` read from the marks). -/
def sourceCtmcMarkSup (z : ℕ → (E × ℝ) ⊕ Unit) : ℝ≥0∞ := ⨆ n, sourceCtmcMarkTime (z n)

theorem sourceCtmcMarkSup_measurable : Measurable (sourceCtmcMarkSup (E := E)) :=
  Measurable.iSup fun n => sourceCtmcMarkTime_measurable.comp (measurable_pi_apply n)

/-- The path killed at `T_∞` read from the marks (cemetery `inr ()` after `T_∞`). -/
def sourceCtmcKilledReconstruct (d : E) (z : ℕ → (E × ℝ) ⊕ Unit) (t : ℝ≥0) : E ⊕ Unit :=
  if (t : ℝ≥0∞) < sourceCtmcMarkSup z then Sum.inl (sourceCtmcReconstructPath d z t) else Sum.inr ()

theorem sourceCtmcKilledReconstruct_measurable (d : E) :
    Measurable (sourceCtmcKilledReconstruct (E := E) d) := by
  apply measurable_pi_iff.mpr
  intro t
  exact Measurable.ite (measurableSet_lt measurable_const sourceCtmcMarkSup_measurable)
    (measurable_inl.comp ((measurable_pi_apply t).comp (sourceCtmcReconstructPath_measurable d)))
    measurable_const

namespace SourceCtmcRawConstruction

/-- The trajectory `(X_t)_{t ∈ [0,T_∞)}`, with cemetery `inr ()` for `t ≥ T_∞`. -/
def killedPath (C : SourceCtmcRawConstruction Ω E) (ω : Ω) (t : ℝ≥0) : E ⊕ Unit :=
  if (t : ℝ≥0∞) < C.explosionTime ω then Sum.inl (C.path ω t) else Sum.inr ()

/-- Almost surely, each constant clock row diverges. -/
theorem rows_diverge_ae (C : SourceCtmcRawConstruction Ω E) :
    ∀ᵐ ω ∂C.chain.measure, ∀ x : E, (∀ i, 0 < C.waits (x, i) ω) ∧
      ∀ b : ℝ, ∃ n, b < sourcePoissonArrival (fun i => C.waits (x, i) ω) n := by
  let := C.chain.probability
  rw [ae_all_iff]
  intro x
  have hinj : Function.Injective (fun i : ℕ => (x, i)) := fun i j h => congrArg Prod.snd h
  filter_upwards [sourcePoisson_clock_good_ae C.chain.measure (fun i => C.waits (x, i)) (C.rate x)
    (C.rate_pos x) (fun i => C.wait_law (x, i)) (C.independent_waits.precomp hinj)] with ω h
  exact h

theorem markSup_eq_explosion (C : SourceCtmcRawConstruction Ω E) (ω : Ω)
    (hp : ∀ k, 0 < sourceCtmcWait (fun k ω => C.chain.trajectory ω k) C.waits k ω)
    (hrow : ∀ x : E, (∀ i, 0 < C.waits (x, i) ω) ∧
      ∀ b : ℝ, ∃ n, b < sourcePoissonArrival (fun i => C.waits (x, i) ω) n) :
    sourceCtmcMarkSup (C.marks ω) = C.explosionTime ω := by
  set z := C.chain.trajectory ω
  set w : ℕ → ℝ := fun k => sourceCtmcWait (fun k ω => C.chain.trajectory ω k) C.waits k ω
  have hT : C.explosionTime ω = ⨆ k, ENNReal.ofReal (sourcePoissonArrival w k) :=
    sourceCtmc_explosion_eq_iSup (fun k ω => C.chain.trajectory ω k) C.waits ω (fun k => (hp k).le)
  have hmono := (sourcePoissonArrival_strictMono w hp).monotone
  unfold sourceCtmcMarkSup
  simp_rw [show ∀ n, sourceCtmcMarkTime (C.marks ω n) = sourceCtmcActualEmbeddedTime C.chain C.waits n ω
    from fun n => sourceCtmcMark_time_raw C.chain C.waits n ω]
  rw [hT]
  by_cases hall : ∀ n, sourceCtmcEmbeddedIndex z n ≠ ⊤
  · apply le_antisymm
    · refine iSup_le fun n => ?_
      obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp (hall n)
      change sourceCtmcClockAt w (sourceCtmcEmbeddedIndex z n) ≤ _
      rw [← hu]
      exact le_iSup (fun k => ENNReal.ofReal (sourcePoissonArrival w k)) u
    · refine iSup_le fun k => ?_
      refine le_trans ?_ (le_iSup _ k)
      exact sourceCtmcEmbeddedClock_lower z w hp k
  · push Not at hall
    obtain ⟨n, hn⟩ := hall
    have htop : sourceCtmcActualEmbeddedTime C.chain C.waits n ω = ∞ := by
      change sourceCtmcClockAt w (sourceCtmcEmbeddedIndex z n) = ∞
      rw [hn]; rfl
    rw [show (⨆ n, sourceCtmcActualEmbeddedTime C.chain C.waits n ω) = ∞ from
      top_le_iff.mp (htop ▸ le_iSup (fun n => sourceCtmcActualEmbeddedTime C.chain C.waits n ω) n)]
    -- the chain is eventually constant: find the last change index
    have hfind : ∃ k, sourceCtmcEmbeddedIndex z k = ⊤ := ⟨n, hn⟩
    let k := Nat.find hfind
    have hk : sourceCtmcEmbeddedIndex z k = ⊤ := Nat.find_spec hfind
    have hk0 : k ≠ 0 := by
      intro h0; rw [h0, sourceCtmcEmbeddedIndex_zero] at hk; exact WithTop.coe_ne_top hk
    obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hjfin : sourceCtmcEmbeddedIndex z j ≠ ⊤ := Nat.find_min hfind (by omega)
    obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp hjfin
    have hconst : ∀ i, z (u + i) = z u := fun i =>
      sourceCtmcEmbeddedIndex_constant_before_next z j u (u + i) hu.symm (by omega)
        (by rw [← hj, hk]; exact WithTop.coe_lt_top _)
    set x := z u
    symm
    apply ENNReal.eq_top_of_forall_nnreal_le
    intro r
    obtain ⟨N, hN⟩ := (hrow x).2 (r + sourcePoissonArrival (fun i => C.waits (x, i) ω) u)
    have hrowmono := (sourcePoissonArrival_strictMono _ (hrow x).1).monotone
    have hNu : u ≤ N := by
      by_contra hlt
      push Not at hlt
      have := hrowmono hlt.le
      have hr0 : (0 : ℝ) ≤ r := r.prop
      linarith
    obtain ⟨M, rfl⟩ : ∃ M, N = u + M := ⟨N - u, by omega⟩
    have hsplit : ∀ v : ℕ → ℝ, sourcePoissonArrival v (u + M) =
        sourcePoissonArrival v u + ∑ i ∈ Finset.range M, v (u + i) := fun v => by
      unfold sourcePoissonArrival; rw [Finset.sum_range_add]
    have hsel : ∀ i, w (u + i) = C.waits (x, u + i) ω := fun i => by
      simp only [w, sourceCtmcWait]
      exact congrArg (fun y => C.waits (y, u + i) ω) (hconst i)
    have hwu := sourceCtmcArrival_nonneg w hp u
    have hgt : (r : ℝ) < sourcePoissonArrival w (u + M) := by
      rw [hsplit w, hsplit (fun i => C.waits (x, i) ω)] at *
      simp_rw [hsel]
      linarith
    calc (r : ℝ≥0∞) = ENNReal.ofReal r := (ENNReal.ofReal_coe_nnreal).symm
      _ ≤ ENNReal.ofReal (sourcePoissonArrival w (u + M)) := ENNReal.ofReal_le_ofReal hgt.le
      _ ≤ ⨆ k, ENNReal.ofReal (sourcePoissonArrival w k) :=
        le_iSup (fun k => ENNReal.ofReal (sourcePoissonArrival w k)) (u + M)

/-- Almost surely the killed path is read from the marked jump sequence. -/
theorem killedPath_ae_eq (C : SourceCtmcRawConstruction Ω E) (d : E) :
    C.killedPath =ᵐ[C.chain.measure] sourceCtmcKilledReconstruct d ∘ C.marks := by
  let := C.chain.probability
  filter_upwards [sourceCtmc_waits_positive_ae C.chain.measure (fun k ω => C.chain.trajectory ω k)
    C.waits C.rate C.rate_pos C.wait_law, C.rows_diverge_ae] with ω hp hrow
  funext t
  have hsup := C.markSup_eq_explosion ω hp hrow
  simp only [killedPath, sourceCtmcKilledReconstruct, Function.comp_apply]
  rw [hsup]
  split_ifs with ht
  · congr 1
    have hT : C.explosionTime ω = ⨆ k, ENNReal.ofReal (sourcePoissonArrival
        (fun j => sourceCtmcWait (fun k ω => C.chain.trajectory ω k) C.waits j ω) k) :=
      sourceCtmc_explosion_eq_iSup (fun k ω => C.chain.trajectory ω k) C.waits ω (fun k => (hp k).le)
    rw [hT, lt_iSup_iff] at ht
    obtain ⟨K, hK⟩ := ht
    rw [← ENNReal.ofReal_coe_nnreal] at hK
    have hK' := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg t.prop).mp hK
    exact (sourceCtmc_raw_reconstruction C.chain C.waits d ω hp t K hK').symm
  · rfl

end SourceCtmcRawConstruction

/-- Forgetting the non-explosion assumption. -/
def SourceCtmcOriginalConstruction.toRaw (C : SourceCtmcOriginalConstruction Ω E) :
    SourceCtmcRawConstruction Ω E :=
  ⟨C.chain, C.waits, C.measurable_waits, C.rate, C.rate_pos, C.wait_law, C.independent_waits,
    C.independent_chain_waits⟩

section Endpoint
variable {Ω' : Type*} [MeasurableSpace Ω']

/-- ch-poisson.tex 1872–1879: a continuous-time Markov chain `(X_t)_{t∈[0,T_∞)}`
built from rates `λ` and a kernel `P` (no non-explosion assumption):
`Q = D_λ(P - I)` (i.e. `Q(x,y) = λ(x)(P(x,y) - 1_{x=y})`), and the law of the
trajectory `(X_t)_{t ∈ [0,T_∞)}` (encoded as the path killed at `T_∞`, with a
cemetery value after `T_∞`), as well as the law of its marked jump sequence
`(X_{S_n}, S_n)_n`, depends only on the initial law `ν` and on `Q`, also across
different probability spaces. -/
theorem source_ctmc_trajectory_law_only_generator
    (C : SourceCtmcRawConstruction Ω E) (D : SourceCtmcRawConstruction Ω' E)
    (hν : C.chain.initialLaw = D.chain.initialLaw) (hQ : C.generator = D.generator) :
    (∀ x y, C.generator x y =
      C.rate x * ((C.chain.transition x y).toReal - if y = x then 1 else 0)) ∧
    C.chain.measure.map C.marks = D.chain.measure.map D.marks ∧
    C.chain.measure.map C.killedPath = D.chain.measure.map D.killedPath := by
  have hne : Nonempty E := by
    by_contra h
    let : IsEmpty E := not_nonempty_iff.mp h
    have hs := C.chain.initialLaw_sum
    simp at hs
  obtain ⟨d⟩ := hne
  have hm := sourceCtmcRaw_marked_law_only_generator C D hν hQ
  refine ⟨fun _ _ => rfl, hm, ?_⟩
  rw [Measure.map_congr (C.killedPath_ae_eq d), Measure.map_congr (D.killedPath_ae_eq d),
    ← Measure.map_map (sourceCtmcKilledReconstruct_measurable d) C.marks_measurable,
    ← Measure.map_map (sourceCtmcKilledReconstruct_measurable d) D.marks_measurable, hm]

/-- Under the standing assumption `T_∞ = ∞` a.s. adopted from line 1878 on, the
killed trajectory is almost surely the whole path `(X_t)_{t ≥ 0}` (no cemetery
value is ever reached). -/
theorem source_ctmc_nonexplosive_killedPath (C : SourceCtmcOriginalConstruction Ω E) :
    C.toRaw.killedPath =ᵐ[C.chain.measure] fun ω t => Sum.inl (C.path ω t) := by
  filter_upwards [C.nonexplosion] with ω h
  funext t
  have ht : (t : ℝ≥0∞) < C.toRaw.explosionTime ω := by
    change (t : ℝ≥0∞) < nonExplosionTotalTime
      (sourceCtmcHolding (fun k ω => C.chain.trajectory ω k) C.waits) ω
    rw [h]; exact ENNReal.coe_lt_top
  simp only [SourceCtmcRawConstruction.killedPath, ite_eq_left ht]
  rfl

end Endpoint

end ProSto.Poisson
