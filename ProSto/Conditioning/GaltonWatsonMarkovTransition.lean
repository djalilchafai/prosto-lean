import ProSto.Conditioning.GaltonWatsonHistoryIndependence
import ProSto.Conditioning.GaltonWatsonOffspringMarginals

/-! Markov transition event tests for the Galton--Watson population, derived
from the actual recursive row sum and independence of the next row from the
population history. -/

open MeasureTheory ProbabilityTheory
namespace ProSto.Conditioning

/-- One-step transition law from population size `z`: the law of the sum of
the first `z` coordinates of a fresh iid offspring row. -/
noncomputable def galtonWatsonTransitionMeasure (μ : Measure ℕ) (z : ℕ) : Measure ℕ :=
  Measure.map (fun row : ℕ → ℕ => galtonWatsonNextPopulation z row)
    (galtonWatsonOffspringRowLaw μ)

theorem galtonWatsonTransitionMeasure_probability
    (μ : Measure ℕ) [IsProbabilityMeasure μ] (z : ℕ) :
    IsProbabilityMeasure (galtonWatsonTransitionMeasure μ z) := by
  have hf : Measurable (fun row : ℕ → ℕ => galtonWatsonNextPopulation z row) := by
    have hpair : Measurable (fun row : ℕ → ℕ => (z, row)) :=
      measurable_const.prodMk measurable_id
    exact galtonWatsonNextPopulation_measurable.comp hpair
  letI : IsProbabilityMeasure (galtonWatsonOffspringRowLaw μ) :=
    galtonWatson_rowLaw_probability μ
  exact Measure.isProbabilityMeasure_map_iff hf.aemeasurable |>.2 inferInstance

theorem galtonWatson_markov_transition_event_test
    (μ : Measure ℕ) [IsProbabilityMeasure μ] (n : ℕ)
    (C : Set ℕ) (hC : MeasurableSet C)
    (B : Set GaltonWatsonOffspringArray)
    (hB : MeasurableSet[galtonWatsonHistorySigma n] B) :
    (galtonWatsonOffspringArrayLaw μ)
      (B ∩ {ω | galtonWatsonPopulation (n + 1) ω ∈ C}) =
      ∑' z : ℕ,
        (galtonWatsonOffspringArrayLaw μ)
          (B ∩ {ω | galtonWatsonPopulation n ω = z}) *
          (galtonWatsonTransitionMeasure μ z) C := by
  let P : Measure GaltonWatsonOffspringArray := galtonWatsonOffspringArrayLaw μ
  let row : GaltonWatsonOffspringArray → ℕ → ℕ := fun ω => ω n
  let fiber : ℕ → Set GaltonWatsonOffspringArray :=
    fun z => {ω | galtonWatsonPopulation n ω = z}
  let event : Set GaltonWatsonOffspringArray :=
    {ω | galtonWatsonPopulation (n + 1) ω ∈ C}
  let cell : ℕ → Set GaltonWatsonOffspringArray :=
    fun z => B ∩ fiber z ∩ event
  let fixedRowEvent : ℕ → Set GaltonWatsonOffspringArray :=
    fun z => {ω | galtonWatsonNextPopulation z (row ω) ∈ C}
  letI : MeasurableSpace GaltonWatsonOffspringArray := MeasurableSpace.pi
  letI : IsProbabilityMeasure P := galtonWatson_arrayLaw_probability μ
  letI : IsProbabilityMeasure (galtonWatsonOffspringRowLaw μ) :=
    galtonWatson_rowLaw_probability μ
  have hhist_le : galtonWatsonHistorySigma n ≤
      (MeasurableSpace.pi : MeasurableSpace GaltonWatsonOffspringArray) := by
    unfold galtonWatsonHistorySigma
    apply iSup_le
    intro j
    apply iSup_le
    intro hj
    exact (galtonWatsonPopulation_measurable j).comap_le
  have hrowmeas : Measurable row := by
    exact measurable_pi_apply n
  have hpopHist : Measurable[galtonWatsonHistorySigma n]
      (galtonWatsonPopulation n) := by
    apply measurable_iff_comap_le.mpr
    unfold galtonWatsonHistorySigma
    exact le_iSup_of_le n <| le_iSup_of_le (Set.mem_Iic.mpr le_rfl) le_rfl
  have hfiberHist (z : ℕ) : MeasurableSet[galtonWatsonHistorySigma n] (fiber z) :=
    hpopHist (measurableSet_singleton z)
  have hrowIndep := galtonWatson_currentRow_independent_of_history μ n
  have hrowMarginal : P.map row = galtonWatsonOffspringRowLaw μ := by
    change Measure.map (fun ω : GaltonWatsonOffspringArray => ω n)
      (Measure.infinitePi (fun _ : ℕ => galtonWatsonOffspringRowLaw μ)) = _
    exact Measure.infinitePi_map_eval
      (fun _ : ℕ => galtonWatsonOffspringRowLaw μ) n
  have hfixedMeas (z : ℕ) : Measurable (fun ω : GaltonWatsonOffspringArray =>
      galtonWatsonNextPopulation z (row ω)) := by
    have hrowFn : Measurable (fun r : ℕ → ℕ => galtonWatsonNextPopulation z r) := by
      exact galtonWatsonNextPopulation_measurable.comp
        (measurable_const.prodMk measurable_id)
    exact hrowFn.comp hrowmeas
  have hfixedRowMeas (z : ℕ) :
      MeasurableSet[MeasurableSpace.comap row inferInstance] (fixedRowEvent z) := by
    have hrowFn : Measurable[MeasurableSpace.comap row inferInstance]
        (fun ω : GaltonWatsonOffspringArray =>
          galtonWatsonNextPopulation z (row ω)) := by
      exact (galtonWatsonNextPopulation_measurable.comp
        (measurable_const.prodMk measurable_id)).comp
          (measurable_iff_comap_le.mpr le_rfl)
    change MeasurableSet[MeasurableSpace.comap row inferInstance]
      ((fun ω : GaltonWatsonOffspringArray =>
        galtonWatsonNextPopulation z (row ω)) ⁻¹' C)
    exact hrowFn hC
  have hcellHist (z : ℕ) :
      MeasurableSet[galtonWatsonHistorySigma n] (B ∩ fiber z) :=
    hB.inter (hfiberHist z)
  have hcellMeas (z : ℕ) : MeasurableSet (cell z) := by
    exact (hhist_le _ (hcellHist z)).inter
      ((galtonWatsonPopulation_measurable (n + 1)) hC)
  have hcellDisj : Pairwise (fun i j => Disjoint (cell i) (cell j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro ω hi hj
    exact hij (hi.1.2.symm.trans hj.1.2)
  have hcellUnion : (⋃ z, cell z) = B ∩ event := by
    ext ω
    simp [cell, fiber, event]
  have hcellFactor (z : ℕ) :
      P (cell z) = P (B ∩ fiber z) *
        (galtonWatsonTransitionMeasure μ z) C := by
    have hdecomp : cell z = fixedRowEvent z ∩ (B ∩ fiber z) := by
      ext ω
      constructor
      · intro hω
        rcases hω with ⟨hbf, hNext⟩
        rcases hbf with ⟨hBω, hZ⟩
        refine ⟨?_, ⟨hBω, hZ⟩⟩
        have hrec : galtonWatsonPopulation (n + 1) ω =
            galtonWatsonNextPopulation (galtonWatsonPopulation n ω) (row ω) := rfl
        have hNext' := hNext
        change galtonWatsonPopulation (n + 1) ω ∈ C at hNext'
        rw [hrec, hZ] at hNext'
        simpa [fixedRowEvent, row] using hNext'
      · rintro ⟨hrow, ⟨hBω, hZ⟩⟩
        refine ⟨⟨hBω, hZ⟩, ?_⟩
        have hrec : galtonWatsonPopulation (n + 1) ω =
            galtonWatsonNextPopulation (galtonWatsonPopulation n ω) (row ω) := rfl
        change galtonWatsonPopulation (n + 1) ω ∈ C
        change galtonWatsonNextPopulation z (row ω) ∈ C at hrow
        rw [hrec, hZ]
        exact hrow
    have hIndEvent := (hrowIndep.indepSet_of_measurableSet
      (hfixedRowMeas z) (hcellHist z)).measure_inter_eq_mul
    have hrowEvent : P (fixedRowEvent z) =
        (galtonWatsonTransitionMeasure μ z) C := by
      let f : (ℕ → ℕ) → ℕ := fun r => galtonWatsonNextPopulation z r
      have hf : Measurable f := by
        exact galtonWatsonNextPopulation_measurable.comp
          (measurable_const.prodMk measurable_id)
      calc
        P (fixedRowEvent z) = (P.map row) (f ⁻¹' C) := by
          rw [Measure.map_apply hrowmeas (hf hC)]
          rfl
        _ = (galtonWatsonOffspringRowLaw μ) (f ⁻¹' C) := by rw [hrowMarginal]
        _ = (galtonWatsonTransitionMeasure μ z) C := by
          rw [galtonWatsonTransitionMeasure, Measure.map_apply hf hC]
    rw [hdecomp, hIndEvent, hrowEvent, mul_comm]
  calc
    P (B ∩ event) = P (⋃ z, cell z) := by rw [hcellUnion]
    _ = ∑' z, P (cell z) := measure_iUnion hcellDisj hcellMeas
    _ = ∑' z, P (B ∩ fiber z) * (galtonWatsonTransitionMeasure μ z) C :=
      tsum_congr hcellFactor

end ProSto.Conditioning
