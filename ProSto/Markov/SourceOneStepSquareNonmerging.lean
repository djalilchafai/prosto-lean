import ProSto.Markov.SourceSquaredReturnProductCriterion
import ProSto.Markov.TotalVariationSourceContraction
import ProSto.Markov.SourceMatrixExpectation
import ProSto.Markov.MarkovGeneratorFullSourceTheorem
import ProSto.Markov.IntegerNearestNeighborIrreducibility

/-! An aperiodic chain on the integers with positive holding probabilities
whose laws from the two sides never merge in total variation. -/
open MeasureTheory Filter Set ProSto.Appendices
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov

private def armStep (x : ℤ) := x + x.sign
private def armRow (x : ℤ) : Measure ℤ :=
  (4 : ℝ≥0∞)⁻¹ • (Measure.dirac (x-1) + Measure.dirac (x+1) + Measure.dirac x + Measure.dirac (armStep x))
private def armKernel (x y : ℤ) := armRow x {y}
private instance (x : ℤ) : IsProbabilityMeasure (armRow x) := by
  constructor
  norm_num [armRow]
  calc _ = (4:ℝ≥0∞)⁻¹ * 4 := by ring
       _ = _ := ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
private lemma armRows (x : ℤ) : ∑' y, armKernel x y = 1 := probabilityMeasure_atom_sum (armRow x) inferInstance
private def armTest : ℤ → ℝ
  | .ofNat n => 1 - (1/2 : ℝ)^n
  | .negSucc n => (1/2 : ℝ)^(n+1) - 1

private lemma armTestBound (x : ℤ) : |armTest x| ≤ 1 := by
  have bounds (n : ℕ) : 0 ≤ (1/2:ℝ)^n ∧ (1/2:ℝ)^n ≤ 1 :=
    ⟨by positivity,pow_le_one₀ (by norm_num) (by norm_num)⟩
  cases x with
  | ofNat n => have := bounds n; dsimp [armTest]; apply abs_le.mpr; constructor <;> linarith
  | negSucc n => have := bounds (n+1); dsimp [armTest]; apply abs_le.mpr; constructor <;> linarith

private lemma harmonicFour (x : ℤ) :
    armTest (x-1) + armTest (x+1) + armTest x + armTest (armStep x) = 4*armTest x := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => change ((1/2:ℝ)^1-1) + (1-(1/2)^1) + (1-(1/2)^0) + (1-(1/2)^0) = 4*(1-(1/2)^0); norm_num
    | succ n =>
      have he : armStep (.ofNat (n+1)) = .ofNat (n+2) := by simp [armStep,Int.sign]; omega
      rw [he,show (.ofNat (n+1):ℤ)-1=.ofNat n by change (↑(n+1):ℤ)-1=↑n; omega,show (.ofNat (n+1):ℤ)+1=.ofNat (n+2) by change (↑(n+1):ℤ)+1=↑(n+2); omega]
      simp [armTest,pow_succ]; ring
  | negSucc n =>
    have he : armStep (.negSucc n) = .negSucc (n+1) := by simp [armStep,Int.sign]; omega
    rw [he,show (.negSucc n:ℤ)-1=.negSucc (n+1) by omega]
    cases n with
    | zero => norm_num [armTest]
    | succ n =>
      rw [show (.negSucc (n+1):ℤ)+1=.negSucc n by omega]
      simp [armTest,pow_succ]; ring

private lemma armTestIntegrable (μ : Measure ℤ) [IsFiniteMeasure μ] : Integrable armTest μ :=
  (integrable_const (1:ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable
    (ae_of_all _ fun x => by simpa using armTestBound x)

private lemma armHarmonic (x : ℤ) : ∫ y, armTest y ∂armRow x = armTest x := by
  simp only [armRow,integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofNat,smul_eq_mul,
    integral_add_measure (armTestIntegrable _) (armTestIntegrable _),integral_dirac]
  linarith [harmonicFour x]

private lemma armMean (x : ℤ) (n : ℕ) :
    ∫ y, armTest y ∂sourceKernelLawMeasure armKernel (Measure.dirac x) n = armTest x := by
  let S := finiteSetCanonicalSourceProcess armKernel armRows x
  let := S.probability
  have mf : Measurable armTest := measurable_of_countable _
  have hi (n : ℕ) : Integrable armTest (sourceMarkovMarginalLaw S n) := by
    rw [sourceMarkovMarginalLaw_eq_actual]
    let : IsProbabilityMeasure (S.measure.map (fun ω => S.trajectory ω n)) :=
      (Measure.isProbabilityMeasure_map_iff (sourceMarkovProcess_coordinate_measurable S n).aemeasurable).2 S.probability
    exact armTestIntegrable _
  have hm := (markovGenerator_full_source_theorem S armTest hi).2.2.2.2.1 (fun z => by
    have e : transitionRowMeasure armKernel z = armRow z := Measure.ext_of_singleton fun y =>
      source_transitionRowMeasure_singleton armKernel z y
    change ∫ w, armTest w ∂transitionRowMeasure armKernel z = _
    rw [e]; exact armHarmonic z)
  have hv := hm.setIntegral_eq (Nat.zero_le n) MeasurableSet.univ
  have init := sourceMarkovProcess_initial_point_ae S x rfl
  have base : (∫ ω, armTest (S.trajectory ω 0) ∂S.measure) = armTest x := by
    calc
      _ = ∫ _ω, armTest x ∂S.measure := integral_congr_ae (init.mono fun ω eq => congrArg armTest eq)
      _ = _ := by simp
  have eq (z : ℤ) : S.initialLaw z = Measure.dirac x {z} := by
    change constructCmPointInitialLaw x z = _
    simp [constructCmPointInitialLaw,Pi.single_apply,eq_comm]
  change ∫ y, armTest y ∂sourceKernelLawMeasure S.transition _ n = _
  rw [← sourceMarkov_timeLaw_eq_kernelLawMeasure S _ eq,integral_map
    (sourceMarkovProcess_coordinate_measurable S n).aemeasurable mf.aestronglyMeasurable]
  exact (by simpa using hv.symm : (∫ ω, armTest (S.trajectory ω n) ∂S.measure)=_).trans base

private lemma armNeighbors (x : ℤ) : 0 < armKernel x (x-1) ∧
    0 < armKernel x (x+1) ∧ 0 < armKernel x x := by
  simp only [armKernel,armRow,Measure.smul_apply,smul_eq_mul,Measure.add_apply,
    Measure.dirac_apply_of_mem (mem_singleton _)]
  simp [pos_iff_ne_zero]


theorem one_step_squared_return_nonmerging :
    ∃ (K : ℤ → ℤ → ℝ≥0∞) (_hr : ∀ x, ∑' y, K x y = 1),
      (∀ x y, sourceKernelLeads K x y) ∧
      (∀ x, sourceKernelPeriod (fun a b => (K a b).toReal) x = 1) ∧
      (∑' _n : ℕ, K 0 0 ^ 2) = ⊤ ∧
      (∀ n, 1/2 ≤ sourceTotalVariation (sourceKernelLawMeasure K (Measure.dirac (1:ℤ)) n)
        (sourceKernelLawMeasure K (Measure.dirac (-1:ℤ)) n)) ∧
      ¬ Tendsto (fun n => sourceTotalVariation (sourceKernelLawMeasure K (Measure.dirac (1:ℤ)) n)
        (sourceKernelLawMeasure K (Measure.dirac (-1:ℤ)) n)) atTop (𝓝 0) := by
  let K := armKernel
  let Q := fun a b => (K a b).toReal
  have hfin (x y : ℤ) : K x y ≠ ⊤ := measure_ne_top (armRow x) {y}
  have hr (x : ℤ) : ∑' y, Q x y = 1 := by
    change (∑' y, (K x y).toReal) = 1
    rw [← ENNReal.tsum_toReal_eq (hfin x),armRows,ENNReal.toReal_one]
  have hn (a b : ℤ) : 0 ≤ Q a b := ENNReal.toReal_nonneg
  have hK : realKernelENN Q = K := by funext a b; exact ENNReal.ofReal_toReal (hfin a b)
  have hi := integerNearestNeighbor_irreducible K (fun x => (armNeighbors x).2.1) (fun x => (armNeighbors x).1)
  have ir : RealKernelIrreducible Q := by
    intro a b; obtain ⟨n,hn',pos⟩ := hi a b
    exact ⟨n,hn',(realKernelPower_pos_iff_countableKernelPower_pos Q hn
      (realKernelPower_bounds_and_convolution_summable Q hn hr).2 n a b).2 (hK.symm ▸ pos)⟩
  have lb (n : ℕ) : 1/2 ≤ sourceTotalVariation (sourceKernelLawMeasure K (Measure.dirac (1:ℤ)) n)
      (sourceKernelLawMeasure K (Measure.dirac (-1:ℤ)) n) := by
    let ν := sourceKernelLawMeasure K (Measure.dirac (1:ℤ)) n
    let μ := sourceKernelLawMeasure K (Measure.dirac (-1:ℤ)) n
    let : IsProbabilityMeasure ν := sourceKernelLawMeasure_probability K armRows _ inferInstance n
    let : IsProbabilityMeasure μ := sourceKernelLawMeasure_probability K armRows _ inferInstance n
    have ub : BddAbove (sourceBoundedTestValues ν μ) := by
      rw [sourceBoundedTestValues_eq]; refine ⟨∑' x, |sourceProbabilityMass ν x - sourceProbabilityMass μ x|,?_⟩; rintro t ⟨f,rfl⟩
      exact source_countablePairing_difference_bound _ _ f.val (sourceProbabilityMass_hasSum ν)
        (sourceProbabilityMass_hasSum μ) f.property
    have mem : |(∫ y, armTest y ∂ν) - ∫ y, armTest y ∂μ| ∈ sourceBoundedTestValues ν μ :=
      ⟨⟨armTest,armTestBound⟩,rfl⟩
    change _ ≤ sourceTotalVariation ν μ
    rw [(sourceTotalVariation_duality ν μ).1]
    have le := le_csSup ub mem
    have hν : (∫ y, armTest y ∂ν) = 1/2 := (armMean 1 n).trans (by change 1-(1/2:ℝ)^1=1/2; norm_num)
    have hμ : (∫ y, armTest y ∂μ) = -(1/2) := (armMean (-1) n).trans (by change (1/2:ℝ)^1-1=-(1/2); norm_num)
    rw [hν,hμ] at le
    norm_num at le
    linarith
  exact ⟨K,armRows,hi,sourceKernelPeriod_one_of_self_loop Q hn hr ir (x:=0)
    (ENNReal.toReal_pos (armNeighbors 0).2.2.ne' (hfin 0 0)),
    ENNReal.tsum_const_eq_top_of_ne_zero (pow_ne_zero _ (armNeighbors 0).2.2.ne'),lb,
    fun h => (by norm_num : ¬(1/2 : ℝ) ≤ 0) (le_of_tendsto_of_tendsto' tendsto_const_nhds h lb)⟩

/-- Two-law convergence in the archived qualification with its power corrected. -/
theorem corrected_squared_return_two_law_merging {E : Type*} [Countable E] [MeasurableSpace E]
    [MeasurableSingletonClass E] [DecidableEq E] (K : E → E → ℝ)
    (hn : ∀ x y, 0 ≤ K x y) (hr : ∀ x, ∑' y, K x y = 1)
    (hi : RealKernelIrreducible K) (z : E) (aper : sourceKernelPeriod K z = 1)
    (sq : (∑' n, countableKernelPower (realKernelENN K) n z z ^ 2) = ⊤)
    (ν₁ ν₂ : Measure E) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    Tendsto (fun n => sourceTotalVariation (sourceKernelLawMeasure (realKernelENN K) ν₁ n)
      (sourceKernelLawMeasure (realKernelENN K) ν₂ n)) atTop (𝓝 0) :=
  (square_return_coupling_merge K hn hr hi z aper sq).2.2.1 ν₁ ν₂ inferInstance inferInstance

end ProSto.Markov
