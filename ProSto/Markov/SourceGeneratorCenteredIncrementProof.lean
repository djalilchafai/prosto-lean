import ProSto.Markov.SourceGeneratorMartingaleClauses
import ProSto.Markov.SourceMatrixExpectation

/-! The source proof by centered increments, Markov lines 1347–1360. -/
open MeasureTheory ProbabilityTheory
noncomputable section
namespace ProSto.Markov
variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

/-- Both expectations are finite. In particular the signed kernel difference
has an unconditionally convergent sum over starting and ending states. -/
theorem generator_proof_finite_expectations (S : SourceMarkovProcess Ω E) (f : E → ℝ)
    (h : ∀ n, Integrable f (sourceMarkovMarginalLaw S n)) (n : ℕ) :
    let X := fun k ω => S.trajectory ω k
    let L := fun x => sourceMarkovTransitionAverage S f x - f x
    let u := fun x => (S.initialLaw x).toReal
    let p := fun k x y => (countableKernelPower S.transition k x y).toReal
    Integrable (fun ω => f (X n ω)) S.measure ∧ Integrable (fun ω => L (X n ω)) S.measure ∧
      HasSum (fun z : E × E => u z.1 * p n z.1 z.2 * f z.2) (∫ ω, f (X n ω) ∂S.measure) ∧
      HasSum (fun z : E × E => u z.1 * (p (n+1) z.1 z.2 - p n z.1 z.2) * f z.2)
        (∫ ω, L (X n ω) ∂S.measure) := by
  let := S.probability
  let X := fun k ω => S.trajectory ω k
  let F := sourceMarkovProcessFiltration S
  have hi := (generator_marginal_integrability_iff S f).1 h
  have hc := sourceMarkovProcess_condExp_integrable_next S n f (hi (n+1))
  have hpf := integrable_condExp.congr hc
  have hmean : (∫ ω, sourceMarkovTransitionAverage S f (X n ω) ∂S.measure) =
      ∫ ω, f (X (n+1) ω) ∂S.measure := (integral_congr_ae hc.symm).trans (integral_condExp (F.le n))
  have hs (k : ℕ) := (source_expectation_marginal_and_joint_hasSum S k f (hi k)).2
  refine ⟨hi n,hpf.sub (hi n),hs n,?_⟩
  dsimp only
  rw [integral_sub hpf (hi n),hmean]
  apply ((hs (n+1)).sub (hs n)).congr_fun
  intro z
  ring

/-- Conditioning an integrable next observation on the current state or the
entire past gives the same transition average on the original space. -/
theorem generator_proof_state_and_past_conditional_mean (S : SourceMarkovProcess Ω E) (f : E → ℝ)
    (h : ∀ k, Integrable f (sourceMarkovMarginalLaw S k)) (n : ℕ) :
    let X := fun k ω => S.trajectory ω k
    let F := sourceMarkovProcessFiltration S
    let Y := fun ω => f (X (n+1) ω)
    let g := fun ω => sourceMarkovTransitionAverage S f (X n ω)
    S.measure[Y | F n] =ᵐ[S.measure] g ∧ S.measure[Y | (MeasurableSpace.comap (X n) inferInstance)] =ᵐ[S.measure] g ∧
      (Y - S.measure[Y | (MeasurableSpace.comap (X n) inferInstance)]) =ᵐ[S.measure] (Y - S.measure[Y | F n]) := by
  let := S.probability
  let X := fun k ω => S.trajectory ω k
  let F := sourceMarkovProcessFiltration S
  let Y := fun ω => f (X (n+1) ω)
  let g := fun ω => sourceMarkovTransitionAverage S f (X n ω)
  have hG : (MeasurableSpace.comap (X n) inferInstance) ≤ F n := (sourceMarkovProcess_coordinate_adapted S n).comap_le
  have hp : S.measure[Y | F n] =ᵐ[S.measure] g := sourceMarkovProcess_condExp_integrable_next S n f
    ((generator_marginal_integrability_iff S f).1 h (n+1))
  have hg : StronglyMeasurable[(MeasurableSpace.comap (X n) inferInstance)] g :=
    ((measurable_of_countable (sourceMarkovTransitionAverage S f)).comp (comap_measurable (X n))).stronglyMeasurable
  have hs : S.measure[Y | (MeasurableSpace.comap (X n) inferInstance)] =ᵐ[S.measure] g := calc
    S.measure[Y | (MeasurableSpace.comap (X n) inferInstance)] =ᵐ[S.measure] S.measure[S.measure[Y | F n] | (MeasurableSpace.comap (X n) inferInstance)] :=
      (condExp_condExp_of_le hG (F.le n)).symm
    _ =ᵐ[S.measure] S.measure[g | (MeasurableSpace.comap (X n) inferInstance)] := condExp_congr_ae hp
    _ =ᵐ[S.measure] g := by rw [condExp_of_stronglyMeasurable (hG.trans (F.le n)) hg (integrable_condExp.congr hp)]
  exact ⟨hp,hs,Filter.EventuallyEq.rfl.sub (hs.trans hp.symm)⟩

/-- The compensated process is adapted, equals its raw centered sums,
and is the initial displacement minus the integral of the staircase.
Every increment has zero conditional expectation given the preceding past. -/
theorem generator_proof_centered_sums (S : SourceMarkovProcess Ω E) (f : E → ℝ)
    (h : ∀ k, Integrable f (sourceMarkovMarginalLaw S k)) :
    let X := fun k ω => S.trajectory ω k
    let F := sourceMarkovProcessFiltration S
    let Pf := sourceMarkovTransitionAverage S f
    let M := markovGeneratorCompensated X f Pf
    let Y := fun k ω => f (X k ω)
    let Z := fun k => Y k - S.measure[Y k | F (k-1)]
    StronglyAdapted F M ∧
      (∀ n ω, M n ω = ∑ k ∈ Finset.range n, (Y (k+1) ω - Y k ω - Pf (X k ω) + Y k ω)) ∧
      (∀ n ω, M n ω = ∑ k ∈ Finset.Ico 1 (n+1), (Y k ω - Pf (X (k-1) ω))) ∧
      (∀ᵐ ω ∂S.measure, ∀ n, M n ω = ∑ k ∈ Finset.Ico 1 (n+1), Z k ω) ∧
      (∀ k, S.measure[Z (k+1) | F k] =ᵐ[S.measure] 0) ∧
      (∀ n ω, M n ω = Y n ω - Y 0 ω -
        ∫ t in (0:ℝ)..(n:ℝ), markovGeneratorStaircase X f Pf ω t) := by
  let := S.probability
  let X := fun k ω => S.trajectory ω k
  let F := sourceMarkovProcessFiltration S
  let Pf := sourceMarkovTransitionAverage S f
  let M := markovGeneratorCompensated X f Pf
  let Y := fun k ω => f (X k ω)
  let Z := fun k => Y k - S.measure[Y k | F (k-1)]
  have hs (k : ℕ) := (generator_proof_state_and_past_conditional_mean S f h k).1
  have he (n : ℕ) (ω : Ω) : M n ω = ∑ k ∈ Finset.range n, (Y (k+1) ω - Pf (X k ω)) :=
    congrFun (markovGeneratorCompensated_eq_sum_centered X f Pf n) ω
  have he' (n : ℕ) (ω : Ω) : M n ω = ∑ k ∈ Finset.Ico 1 (n+1), (Y k ω - Pf (X (k-1) ω)) := by
    rw [he,Finset.sum_Ico_eq_sum_range]
    simp [Nat.add_comm]
  have hg := markovGenerator_full_source_theorem S f h
  refine ⟨hg.1.stronglyAdapted,?_,he',?_,?_,?_⟩
  · intro n ω
    change M n ω = ∑ k ∈ Finset.range n, (Y (k+1) ω - Y k ω - Pf (X k ω) + Y k ω)
    rw [he]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · filter_upwards [ae_all_iff.mpr hs] with ω hw
    intro n
    change M n ω = ∑ k ∈ Finset.Ico 1 (n+1), Z k ω
    rw [he']
    apply Finset.sum_congr rfl
    intro k hk
    have hk0 : k ≠ 0 := Nat.ne_of_gt (Finset.mem_Ico.mp hk).1
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    change Y (k+1) ω - Pf (X k ω) = Y (k+1) ω - S.measure[Y (k+1) | F k] ω
    exact congrArg (Y (k+1) ω - ·) (hw k).symm
  · intro k
    have hi : Integrable (Y (k+1)) S.measure := (generator_marginal_integrability_iff S f).1 h (k+1)
    have hc := condExp_sub hi (integrable_condExp (μ := S.measure) (m := F k) (f := Y (k+1))) (F k)
    have hh : S.measure[S.measure[Y (k+1) | F k] | F k] =ᵐ[S.measure] S.measure[Y (k+1) | F k] :=
      condExp_condExp_of_le le_rfl (F.le k)
    filter_upwards [hc,hh] with ω hw hω
    change S.measure[Y (k+1) - S.measure[Y (k+1) | F k] | F k] ω = 0
    rw [hw]
    simp only [Pi.sub_apply,hω,sub_self]
  · intro n ω
    have hh := hg.2.2.2.1 n ω
    change Y n ω = Y 0 ω + M n ω + _ at hh
    linarith

end ProSto.Markov
