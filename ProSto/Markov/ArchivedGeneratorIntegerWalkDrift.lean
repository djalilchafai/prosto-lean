import ProSto.Markov.SourceGeneratorCenteredIncrementProof
import ProSto.Markov.SourceMarkovActualEdgeSupport
import ProSto.Markov.DirichletSourceExistence
import ProSto.Markov.DirichletSourcePathControl
import ProSto.Markov.SourceIntegerWalkToeplitz

/-! Archived Markov lines 1371–1374. Centering an integer walk subtracts its
deterministic accumulated drift. The spatial generator test is the identity. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {Ω : Type*} [MeasurableSpace Ω]

private theorem integer_walk_increment_law (S : SourceMarkovProcess Ω ℤ) (ν : Measure ℤ)
    (hK : ∀ x y, S.transition x y = ν {y-x}) (n : ℕ) :
    HasLaw (fun ω => S.trajectory ω (n+1) - S.trajectory ω n) ν S.measure := by
  let := S.probability
  let X := fun k ω => S.trajectory ω k
  have hm (k : ℕ) : Measurable (X k) := sourceMarkovProcess_coordinate_measurable S k
  let D := fun ω => X (n+1) ω - X n ω
  have hD : Measurable D := (hm _).sub (hm _)
  refine ⟨hD.aemeasurable,?_⟩
  apply Measure.ext_of_singleton
  intro z
  rw [Measure.map_apply hD (measurableSet_singleton z)]
  let A := fun x : ℤ => {ω | X n ω = x}
  let B := fun x : ℤ => {ω | X n ω = x ∧ X (n+1) ω = x+z}
  have hA (x) : MeasurableSet (A x) := (measurableSet_singleton x).preimage (hm n)
  have hB (x) : MeasurableSet (B x) := (hA x).inter ((measurableSet_singleton (x+z)).preimage (hm _))
  have hd : Pairwise (Function.onFun Disjoint A) := fun i j hn =>
    Set.disjoint_left.mpr fun _ hi hj => hn (hi.symm.trans hj)
  have hd' : Pairwise (Function.onFun Disjoint B) := fun i j hn =>
    (hd hn).mono (fun _ hv => hv.1) (fun _ hv => hv.1)
  have he : D ⁻¹' {z} = ⋃ x, B x := by ext ω; simp [D,B]; omega
  have total : ∑' x, S.measure (A x) = 1 := by
    rw [← measure_iUnion hd hA,show (⋃ x, A x) = univ by ext ω; simp [A],measure_univ]
  have hb (x) : S.measure (B x) = ν {z} * S.measure (A x) := by
    rw [show S.measure (B x) = _ from sourceMarkovProcess_adjacent_joint S n x (x+z),hK]
    simp [A,X]
  rw [he,measure_iUnion hd' hB]
  simp_rw [hb]
  rw [ENNReal.tsum_mul_left,total,mul_one]

/-- Under every integrable increment law, the original zero-start walk
minus nm is a martingale. The identity spatial test has generator m and
its compensated process agrees simultaneously at all times with Xₙ−nm. -/
theorem archived_integer_walk_corrected_drift (S : SourceMarkovProcess Ω ℤ)
    (ν : Measure ℤ) [IsProbabilityMeasure ν] (hν : Integrable ((↑) : ℤ → ℝ) ν)
    (hK : ∀ x y, S.transition x y = ν {y-x}) (h0 : S.initialLaw = constructCmPointInitialLaw 0) :
    let X := fun n ω => S.trajectory ω n
    let m := ∫ z : ℤ, (z : ℝ) ∂ν
    let f := ((↑) : ℤ → ℝ)
    let Pf := sourceMarkovTransitionAverage S f
    let C := fun n ω => (X n ω : ℝ) - m*n
    (∀ x, markovGenerator f Pf x = m) ∧
      Martingale C (sourceMarkovProcessFiltration S) S.measure ∧
      (∀ᵐ ω ∂S.measure, ∀ n, markovGeneratorCompensated X f Pf n ω = C n ω) := by
  let := S.probability
  let X := fun n ω => S.trajectory ω n
  let f := ((↑) : ℤ → ℝ)
  let m := ∫ z, f z ∂ν
  let Pf := sourceMarkovTransitionAverage S f
  let F := sourceMarkovProcessFiltration S
  let C := fun (n : ℕ) ω => f (X n ω) - m*n
  have hstart := sourceMarkovProcess_initial_point_ae S 0 h0
  have hr (x : ℤ) : transitionRowMeasure S.transition x = ν.map (x + ·) := by
    apply Measure.ext_of_singleton
    intro y
    rw [source_transitionRowMeasure_singleton,hK,Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    congr 1
    ext z
    change z = y-x ↔ x+z = y
    omega
  have hp (x : ℤ) : Pf x = f x + m := by
    change (∫ y, f y ∂transitionRowMeasure S.transition x) = _
    rw [hr,integral_map (measurable_of_countable _).aemeasurable (measurable_of_countable f).aestronglyMeasurable]
    simp only [f,Int.cast_add]
    rw [integral_add (integrable_const _) hν,integral_const]
    simp [f,m]
  have hl (x) : markovGenerator f Pf x = m := by
    change Pf x - f x = m
    rw [hp]
    ring
  have hi (n : ℕ) : Integrable (fun ω => f (X n ω)) S.measure := by
    induction n with
    | zero =>
      apply (integrable_const (0:ℝ)).congr
      filter_upwards [hstart] with ω hω
      simp [X,f,hω]
    | succ n ih =>
      have hinc := (integer_walk_increment_law S ν hK n).integrable_comp hν
      apply (ih.add hinc).congr
      filter_upwards with ω
      change (X n ω : ℝ) + ((X (n+1) ω - X n ω : ℤ) : ℝ) = _
      dsimp [f]
      push_cast
      ring
  have hm : Martingale C F S.measure := by
    apply martingale_nat
    · intro n
      exact (((measurable_of_countable f).comp (sourceMarkovProcess_coordinate_adapted S n)).sub measurable_const).stronglyMeasurable
    · exact fun n => (hi n).sub (integrable_const _)
    · intro n
      have hh := sourceMarkovProcess_condExp_integrable_next S n f (hi (n+1))
      have hs := condExp_sub (hi (n+1)) (integrable_const (m*(n+1 : ℕ) : ℝ)) (F n)
      have hconst := condExp_of_stronglyMeasurable (μ := S.measure) (F.le n)
        (stronglyMeasurable_const (b := m*(n+1 : ℕ))) (integrable_const _)
      filter_upwards [hs,hh] with ω hw hω
      change C n ω = S.measure[(fun ω => f (X (n+1) ω)) - (fun _ => m*(n+1 : ℕ)) | F n] ω
      rw [hw]
      change f (X n ω) - m*n = S.measure[fun ω => f (X (n+1) ω) | F n] ω -
        S.measure[fun _ => m*(n+1 : ℕ) | F n] ω
      change S.measure[fun ω => f (X (n+1) ω) | F n] ω = Pf (X n ω) at hω
      rw [hω, congrFun hconst ω,hp]
      push_cast
      ring
  refine ⟨hl,hm,?_⟩
  filter_upwards [hstart] with ω hω
  intro n
  change markovGeneratorCompensated X f Pf n ω = C n ω
  simp [markovGeneratorCompensated,C,hl,X,hω,f,mul_comm]

/-- Counterexample to the archived attribution f(x)=mx. For a fair walk
m=0, its proposed test is zero. At the first step that compensation differs
from the actual centered walk with probability at least 1/2. -/
theorem archived_integer_walk_printed_test_counterexample :
    let p := ENNReal.ofReal (1/2)
    let K := fun x y : ℤ => integerWalkStepKernel p x {y}
    ∃ row : ∀ x, ∑' y, K x y = 1,
      let S := absorptionSourceProcess K row 0
      let m := ∫ y : ℤ, (y : ℝ) ∂integerWalkStepKernel p 0
      let f := fun x : ℤ => (x : ℝ)*m
      let X := fun n ω => S.trajectory ω n
      m = 0 ∧
        p ≤ S.measure {ω | markovGeneratorCompensated X f (sourceMarkovTransitionAverage S f) 1 ω ≠
          (X 1 ω : ℝ) - m*1} := by
  let p := ENNReal.ofReal (1/2)
  let K := fun x y : ℤ => integerWalkStepKernel p x {y}
  have hm := integerWalkStepKernel_isMarkov p (by norm_num [p])
  let row := fun x => probabilityMeasure_atom_sum (integerWalkStepKernel p x) (hm.isProbabilityMeasure x)
  refine ⟨row,?_⟩
  let S := absorptionSourceProcess K row 0
  have hhalf : 1-p = p := by
    rw [show (1:ℝ≥0∞) = ENNReal.ofReal 1 by simp, ← ENNReal.ofReal_sub _ (by norm_num : 0 ≤ (1/2:ℝ))]
    norm_num [p]
  have hmean : (∫ y : ℤ, (y : ℝ) ∂integerWalkStepKernel p 0) = 0 := by
    change (∫ y : ℤ, (y : ℝ) ∂(p • Measure.dirac (0+1) + (1-p) • Measure.dirac (0-1))) = _
    rw [hhalf,integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
    simp [integral_smul_measure,p,smul_eq_mul]
  dsimp only
  refine ⟨hmean,?_⟩
  rw [hmean]
  have h1 : S.measure {ω | S.trajectory ω 1 = 1} = p :=
    (sourceDirichlet_firstStep_atom K row 0 1).trans (by norm_num [K,integerWalkStepKernel_diagonals])
  apply h1.symm.le.trans
  apply measure_mono
  intro ω hω
  change S.trajectory ω 1 = 1 at hω
  change markovGeneratorCompensated (fun n ω => S.trajectory ω n) _ _ 1 ω ≠ _
  simp only [mul_zero,markovGeneratorCompensated,markovGenerator,sourceMarkovTransitionAverage,
    integral_zero,Pi.sub_apply,sub_self,Finset.sum_const_zero,sub_zero,zero_mul]
  change (0 : ℝ) ≠ (S.trajectory ω 1 : ℝ)
  rw [hω]
  norm_num

end ProSto.Markov
