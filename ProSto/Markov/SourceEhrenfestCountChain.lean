import ProSto.Markov.SourceEhrenfestUrnUpdate
import ProSto.Markov.SourceMarkovUnboundedConditionalMean
import ProSto.Markov.SourceMarkovProcessLawTransfer
import ProSto.Markov.PositiveEdgeEmpiricalFrequencies

/-! The number of particles in urn A is itself a homogeneous Markov
chain, `ch-markov.tex` lines 535–537. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProSto.Markov

private instance uniformOfFinset_univ_fin_probability (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin n))) := by
  constructor
  rw [Measure.uniformOfFinset_apply]
  simp
  exact ENNReal.div_self (by simp [NeZero.ne n]) (by simp)

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
local notation "Config" => Finset (Fin d)
local notation "CountState" => Fin (d+1)

/-- Distribution of the labeled configuration after one uniform move. -/
noncomputable def ehrenfestConfigurationRow (A : Config) : Measure Config :=
  (Measure.uniformOfFinset (Finset.univ : Finset (Fin d))).map (ehrenfestMove A)

private theorem configuration_probability (A : Config) : IsProbabilityMeasure (ehrenfestConfigurationRow A) := by
  constructor
  simp [ehrenfestConfigurationRow, Measure.map_apply (measurable_of_countable _)]

private theorem count_law (A : Config) (y : CountState) :
    ehrenfestConfigurationRow A (ehrenfestCount ⁻¹' {y}) = ehrenfestCountEntry (ehrenfestCount A) y := by
  rw [← Measure.map_apply (measurable_of_countable ehrenfestCount) (measurableSet_singleton _),
    ehrenfestConfigurationRow, Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  exact ehrenfest_uniform_particle_count_law A y

private theorem count_rows (x : CountState) : ∑' y, ehrenfestCountEntry x y = 1 := by
  have hx : x.val ≤ (Finset.univ : Finset (Fin d)).card := by simpa using Nat.le_of_lt_succ x.isLt
  obtain ⟨A, _, ha⟩ := Finset.exists_subset_card_eq hx
  have hA : ehrenfestCount A = x := Fin.ext ha
  let M := (ehrenfestConfigurationRow A).map ehrenfestCount
  have := configuration_probability A
  have hprob : IsProbabilityMeasure M := by
    constructor
    simp [M, Measure.map_apply (measurable_of_countable _)]
  have hmass (y : CountState) : M {y} = ehrenfestCountEntry x y := by
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _), count_law, hA]
  simpa only [hmass] using probabilityMeasure_atom_sum M hprob

/-- For each possible observed history, every compatible full
configuration history gives the same row for the next observed count. -/
theorem ehrenfest_count_history_joint (S : SourceMarkovProcess Ω Config)
    (hS : ∀ A B, S.transition A B = ehrenfestConfigurationRow A {B})
    (n : ℕ) (b : Fin (n+1) → CountState) (y : CountState) :
    S.measure {ω | (∀ i : Fin (n+1), ehrenfestCount (S.trajectory ω i.val) = b i) ∧
      ehrenfestCount (S.trajectory ω (n+1)) = y} =
    ehrenfestCountEntry (b (Fin.last n)) y *
      S.measure {ω | ∀ i : Fin (n+1), ehrenfestCount (S.trajectory ω i.val) = b i} := by
  let := S.probability
  let hist := generalPathPrefix S.trajectory n
  let H := {a : Fin (n+1) → Config | ∀ i, ehrenfestCount (a i) = b i}
  let B := (ehrenfestCount : Config → CountState) ⁻¹' {y}
  have hm : Measurable hist := measurable_pi_iff.mpr (fun i => sourceMarkovProcess_coordinate_measurable S i.val)
  have hH : MeasurableSet H := (Set.to_countable _).measurableSet
  have hB : MeasurableSet B := (Set.to_countable _).measurableSet
  have hrow (a : Fin (n+1) → Config) :
      sourceHistoryTransitionKernel S n a = ehrenfestConfigurationRow (a (Fin.last n)) := by
    apply Measure.ext_of_singleton
    intro z
    change transitionRowMeasure S.transition (a (Fin.last n)) {z} = _
    rw [source_transitionRowMeasure_singleton, hS]
  have hconst (a : Fin (n+1) → Config) (ha : a ∈ H) :
      sourceHistoryTransitionKernel S n a B = ehrenfestCountEntry (b (Fin.last n)) y := by
    rw [hrow, count_law, ha (Fin.last n)]
  change S.measure ((fun ω => (hist ω, S.trajectory ω (n+1))) ⁻¹' (H ×ˢ B)) =
    _ * S.measure (hist ⁻¹' H)
  rw [← Measure.map_apply (hm.prodMk (sourceMarkovProcess_coordinate_measurable S (n+1))) (hH.prod hB),
    sourceMarkovProcess_history_next_law, Measure.compProd_apply_prod hH hB,
    setLIntegral_congr_fun hH hconst, setLIntegral_const, Measure.map_apply hm hH]

/-- On the original sample space and for arbitrary initial distribution of
the labeled configuration, the observed particle count is a source chain. -/
theorem ehrenfest_observed_count_chain (S : SourceMarkovProcess Ω Config)
    (hS : ∀ A B, S.transition A B = ehrenfestConfigurationRow A {B}) :
    ∃ R : SourceMarkovProcess Ω CountState, R.measure = S.measure ∧
      R.trajectory = (fun ω n => ehrenfestCount (S.trajectory ω n)) ∧
      R.initialLaw = (fun x => S.measure.map (fun ω => ehrenfestCount (S.trajectory ω 0)) {x}) ∧
      R.transition = ehrenfestCountEntry := by
  let := S.probability
  let X := fun n ω => ehrenfestCount (S.trajectory ω n)
  have hX (n : ℕ) : Measurable (X n) :=
    (measurable_of_countable ehrenfestCount).comp (sourceMarkovProcess_coordinate_measurable S n)
  let ν := S.measure.map (X 0)
  have hν : IsProbabilityMeasure ν := by
    constructor
    simp [ν, Measure.map_apply (hX 0)]
  have hinit (x : CountState) : S.measure {ω | X 0 ω = x} = ν {x} :=
    (Measure.map_apply (hX 0) (measurableSet_singleton x)).symm
  let R := sourceMarkovProcess_of_markov_condition X hX S.measure S.probability (fun x => ν {x})
    (probabilityMeasure_atom_sum ν hν) ehrenfestCountEntry count_rows hinit (fun n b y hpos => by
      rw [ehrenfest_count_history_joint S hS n b y, ENNReal.mul_div_cancel_right hpos (measure_ne_top _ _)])
  exact ⟨R, rfl, rfl, rfl, rfl⟩

/-- Both the particle process and its observed count chain exist for
every prescribed initial law on the configurations. -/
theorem ehrenfest_configuration_and_count_chains (ν : Measure Config) [IsProbabilityMeasure ν] :
    ∃ (S : SourceMarkovProcess (ℕ → Config) Config) (R : SourceMarkovProcess (ℕ → Config) CountState),
      S.initialLaw = (fun A => ν {A}) ∧ S.trajectory = id ∧
      S.transition = (fun A B => ehrenfestConfigurationRow A {B}) ∧ R.measure = S.measure ∧
      R.trajectory = (fun ω n => ehrenfestCount (ω n)) ∧ R.transition = ehrenfestCountEntry := by
  let S := sourceMarkovProcess_from_initial_kernel (fun A => ν {A}) (probabilityMeasure_atom_sum ν inferInstance)
    (fun A B => ehrenfestConfigurationRow A {B}) (fun A => probabilityMeasure_atom_sum _ (configuration_probability A))
  obtain ⟨R, hm, ht, _, hK⟩ := ehrenfest_observed_count_chain S (fun _ _ => rfl)
  exact ⟨S, R, rfl, rfl, rfl, hm, ht, hK⟩

end ProSto.Markov
