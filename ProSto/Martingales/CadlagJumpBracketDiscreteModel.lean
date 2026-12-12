import ProSto.Martingales.CadlagDiscreteFloorEmbedding
import ProSto.Martingales.DoobDecompositionBracket

/-! A genuine bounded discrete source martingale and its two different
clocks. Both clocks are defined from actual increments: squared increments
for the right clock, conditional squared increments for the oblique clock. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Martingales
noncomputable section

 abbrev CadlagJumpSample := Fin 2
 def cadlagJumpParameter : unitInterval := ⟨2/3,by constructor <;> norm_num⟩
 def cadlagJumpProbability : Measure CadlagJumpSample := bernoulliMeasure 0 1 cadlagJumpParameter
 instance : IsProbabilityMeasure cadlagJumpProbability := by unfold cadlagJumpProbability; infer_instance
 def cadlagJumpVariable (ω : CadlagJumpSample) : ℝ := if ω=0 then -1 else 2

 theorem cadlagJumpVariable_integrable (f : CadlagJumpSample → ℝ) : Integrable f cadlagJumpProbability :=
  integrable_bernoulliMeasure 0 1 cadlagJumpParameter f
 theorem cadlagJumpVariable_mean : (∫ ω, cadlagJumpVariable ω ∂cadlagJumpProbability)=0 := by
  unfold cadlagJumpProbability
  rw [integral_bernoulliMeasure]
  norm_num [cadlagJumpVariable,cadlagJumpParameter,smul_eq_mul]
 theorem cadlagJumpVariable_secondMoment : (∫ ω, (cadlagJumpVariable ω)^2 ∂cadlagJumpProbability)=2 := by
  unfold cadlagJumpProbability
  rw [integral_bernoulliMeasure]
  norm_num [cadlagJumpVariable,cadlagJumpParameter,smul_eq_mul]
 theorem cadlagJumpVariable_variance : Var[cadlagJumpVariable;cadlagJumpProbability]=2 := by
  rw [variance_eq_integral (measurable_of_countable _).aemeasurable,cadlagJumpVariable_mean]
  simpa only [sub_zero] using cadlagJumpVariable_secondMoment
 theorem cadlagJumpVariable_bound (ω : CadlagJumpSample) : ‖cadlagJumpVariable ω‖≤2 := by
  fin_cases ω <;> norm_num [cadlagJumpVariable]
 theorem cadlagJumpVariable_square_relation (ω : CadlagJumpSample) : (cadlagJumpVariable ω)^2-2=cadlagJumpVariable ω := by
  fin_cases ω <;> norm_num [cadlagJumpVariable]

 def cadlagJumpDiscreteFiltration : Filtration ℕ (inferInstance : MeasurableSpace CadlagJumpSample) where
  seq n := if n=0 then ⊥ else inferInstance
  mono' := by
    intro n m hnm
    by_cases hn : n=0
    · simp only [hn,ite_eq_left rfl]; exact bot_le
    · have hm : m≠0 := fun hm => hn (Nat.eq_zero_of_le_zero (hm ▸ hnm))
      simp only [ite_eq_right hn,ite_eq_right hm]
      exact le_rfl
  le' := by intro n; split_ifs <;> simp
 def cadlagJumpDiscreteProcess (n : ℕ) : CadlagJumpSample → ℝ := if n=0 then (fun _ => 0) else cadlagJumpVariable

 theorem cadlagJumpDiscreteProcess_adapted : StronglyAdapted cadlagJumpDiscreteFiltration cadlagJumpDiscreteProcess := by
  intro n
  by_cases hn : n=0
  · subst n
    exact stronglyMeasurable_const
  · change StronglyMeasurable[if n=0 then ⊥ else inferInstance] (cadlagJumpDiscreteProcess n)
    rw [ite_eq_right hn]
    exact (measurable_of_countable _).stronglyMeasurable

 theorem cadlagJumpDiscreteProcess_martingale : Martingale cadlagJumpDiscreteProcess cadlagJumpDiscreteFiltration cadlagJumpProbability := by
  refine ⟨cadlagJumpDiscreteProcess_adapted,?_⟩
  intro s t hst
  by_cases hs : s=0
  · subst s
    by_cases ht : t=0
    · subst t
      change cadlagJumpProbability[(fun _ : CadlagJumpSample => (0 : ℝ)) | (⊥ : MeasurableSpace CadlagJumpSample)] =ᵐ[cadlagJumpProbability] (fun _ => 0)
      simp [condExp_bot]
    · change cadlagJumpProbability[cadlagJumpDiscreteProcess t | (⊥ : MeasurableSpace CadlagJumpSample)] =ᵐ[cadlagJumpProbability] cadlagJumpDiscreteProcess 0
      simp only [cadlagJumpDiscreteProcess,ite_eq_right ht,ite_eq_left rfl]
      rw [condExp_bot,cadlagJumpVariable_mean]
      exact EventuallyEq.rfl
  · have ht : t≠0 := fun ht => hs (Nat.eq_zero_of_le_zero (ht ▸ hst))
    change cadlagJumpProbability[cadlagJumpDiscreteProcess t | if s=0 then ⊥ else inferInstance] =ᵐ[cadlagJumpProbability] cadlagJumpDiscreteProcess s
    simp only [cadlagJumpDiscreteProcess,ite_eq_right hs,ite_eq_right ht]
    rw [condExp_of_stronglyMeasurable le_rfl (measurable_of_countable cadlagJumpVariable).stronglyMeasurable
      (cadlagJumpVariable_integrable _)]

 theorem cadlagJumpDiscreteProcess_memLp (n : ℕ) : MemLp (cadlagJumpDiscreteProcess n) 2 cadlagJumpProbability := by
  apply MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable 2
  apply Eventually.of_forall
  intro ω
  by_cases hn : n=0 <;> simp only [cadlagJumpDiscreteProcess,hn,ite_eq_left,ite_false]
  · norm_num
  · exact cadlagJumpVariable_bound ω

 def sourceDiscreteRightBracket {Ω : Type*} (M : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n, (M (k+1) ω-M k ω)^2

 theorem cadlagJumpDiscreteProcess_rightBracket (n : ℕ) (ω : CadlagJumpSample) :
    sourceDiscreteRightBracket cadlagJumpDiscreteProcess n ω=if n=0 then 0 else (cadlagJumpVariable ω)^2 := by
  induction n with
  | zero => simp [sourceDiscreteRightBracket]
  | succ n ih =>
    change (∑ k ∈ Finset.range (n+1), (cadlagJumpDiscreteProcess (k+1) ω-cadlagJumpDiscreteProcess k ω)^2)=_
    rw [Finset.sum_range_succ]
    change sourceDiscreteRightBracket cadlagJumpDiscreteProcess n ω+_=_
    rw [ih]
    cases n with
    | zero => simp [cadlagJumpDiscreteProcess]
    | succ n => simp [cadlagJumpDiscreteProcess]

 theorem cadlagJumpDiscreteProcess_obliqueIncrement_zero :
    obliqueBracketIncrement cadlagJumpDiscreteFiltration cadlagJumpProbability cadlagJumpDiscreteProcess 0=(fun _ => (2 : ℝ)) := by
  unfold obliqueBracketIncrement
  change cadlagJumpProbability[(fun ω => (cadlagJumpVariable ω-0)^2) | (⊥ : MeasurableSpace CadlagJumpSample)]=_
  simp only [sub_zero]
  rw [condExp_bot,cadlagJumpVariable_secondMoment]

 theorem cadlagJumpDiscreteProcess_obliqueIncrement_succ (k : ℕ) :
    obliqueBracketIncrement cadlagJumpDiscreteFiltration cadlagJumpProbability cadlagJumpDiscreteProcess (k+1)=(fun _ => (0 : ℝ)) := by
  simp [obliqueBracketIncrement,cadlagJumpDiscreteProcess]

 theorem cadlagJumpDiscreteProcess_obliqueBracket (n : ℕ) (ω : CadlagJumpSample) :
    obliqueBracket cadlagJumpDiscreteFiltration cadlagJumpProbability cadlagJumpDiscreteProcess n ω=
      if n=0 then 0 else 2 := by
  induction n with
  | zero => simp [obliqueBracket]
  | succ n ih =>
    simp only [obliqueBracket,Finset.sum_apply] at ih ⊢
    rw [Finset.sum_range_succ,ih]
    cases n with
    | zero => simp [cadlagJumpDiscreteProcess_obliqueIncrement_zero]
    | succ n => simp [cadlagJumpDiscreteProcess_obliqueIncrement_succ]

end
end ProSto.Martingales
