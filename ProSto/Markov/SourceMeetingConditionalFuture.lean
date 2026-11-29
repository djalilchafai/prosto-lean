import ProSto.Markov.SourceWeakMarkovComplete
import ProSto.Markov.SourceIndependentCouplingConstruction
import ProSto.Markov.IndependentMeetingTotalVariationBound

/-! Conditional transition powers for the whole observed pair history, and the
two equal conditional test expectations on each first-meeting fiber. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

private lemma historyFutureLaw (S : SourceMarkovProcess Ω E) (k t : ℕ) :
    let hist := generalPathPrefix S.trajectory k
    let row := fun a : Fin (k+1) → E =>
      transitionRowMeasure (countableKernelPower S.transition t) (a (Fin.last k))
    let κ := Kernel.ofFunOfCountable row
    S.measure.map (fun ω => (hist ω, S.trajectory ω (k+t))) = S.measure.map hist ⊗ₘ κ := by
  intro hist row κ
  let := S.probability
  let _ : IsMarkovKernel κ := ⟨fun a => transitionRowMeasure_isProbability _
    (sourceKernelPower_row_sum S.transition S.transition_row_sum t) _⟩
  have mp : Measurable hist := Measurable.of_eval fun i => sourceMarkovProcess_coordinate_measurable S i.val
  have my := sourceMarkovProcess_coordinate_measurable S (k+t)
  apply Measure.ext_of_singleton
  rintro ⟨a,y⟩
  let H := hist ⁻¹' {a}
  let z := a (Fin.last k)
  let T := fun _ : Ω => (k : WithTop ℕ)
  have ht : IsStoppingTime (sourceMarkovProcessFiltration S) T := isStoppingTime_const _ k
  have hH : MeasurableSet[ht.measurableSpace] H := by
    change MeasurableSet[(isStoppingTime_const (sourceMarkovProcessFiltration S) k).measurableSpace] H
    rw [IsStoppingTime.measurableSpace_const]
    exact (measurableSet_singleton a).preimage (comap_measurable hist)
  have eH : generalPathStoppedAtEndpoint S.trajectory T H z = H := by
    ext ω
    simp only [generalPathStoppedAtEndpoint,mem_inter_iff, and_iff_left_iff_imp]
    intro hw
    apply mem_iUnion.mpr
    exact ⟨k,rfl,congrFun (show hist ω = a from hw) (Fin.last k)⟩
  let C := {η : ℕ → E | η t=y}
  have mc : MeasurableSet C := (measurableSet_singleton y).preimage (measurable_pi_apply t)
  have factor := congrArg (fun ν : Measure (ℕ → E) => ν C)
    (sourceMarkov_unnormalized_stopped_image S T ht z H hH)
  rw [eH] at factor
  have ms := measurable_generalPathRandomTimeShift S.trajectory (sourceMarkovProcess_coordinate_measurable S) T ht z
  rw [Measure.map_apply ms mc, Measure.restrict_apply (ms mc), Measure.smul_apply,smul_eq_mul] at factor
  rw [Measure.map_apply (mp.prodMk my) (measurableSet_singleton _),
    ← singleton_prod_singleton, Measure.compProd_apply_prod (measurableSet_singleton a)
      (measurableSet_singleton y), lintegral_singleton,Measure.map_apply mp (measurableSet_singleton a)]
  change _ = transitionRowMeasure (countableKernelPower S.transition t) z {y} * S.measure H
  rw [source_transitionRowMeasure_singleton,mul_comm]
  have e : (fun ω => (hist ω,S.trajectory ω (k+t))) ⁻¹' ({a} ×ˢ {y}) =
      sourceMarkovStoppedShift S T z ⁻¹' C ∩ H := by ext ω; exact and_comm
  rw [e,factor]
  congr 1
  exact canonicalSourceLawFrom_marginal S.transition S.transition_row_sum z t y

private lemma conditionalPower (S : SourceMarkovProcess Ω E) (k t : ℕ) (f : E → ℝ)
    (hi : Integrable (fun ω => f (S.trajectory ω (k+t))) S.measure) :
    S.measure[fun ω => f (S.trajectory ω (k+t)) | sourceMarkovProcessFiltration S k] =ᵐ[S.measure]
      fun ω => ∫ y, f y ∂transitionRowMeasure (countableKernelPower S.transition t) (S.trajectory ω k) := by
  let := S.probability
  let : Nonempty E := (nonempty_of_isProbabilityMeasure S.measure).map fun ω => S.trajectory ω 0
  let hist := generalPathPrefix S.trajectory k
  have mp : Measurable hist := Measurable.of_eval fun i => sourceMarkovProcess_coordinate_measurable S i.val
  have my := sourceMarkovProcess_coordinate_measurable S (k+t)
  let κ := Kernel.ofFunOfCountable (fun a : Fin (k+1) → E =>
    transitionRowMeasure (countableKernelPower S.transition t) (a (Fin.last k)))
  let _ : IsMarkovKernel κ := ⟨fun a => transitionRowMeasure_isProbability _
    (sourceKernelPower_row_sum S.transition S.transition_row_sum t) _⟩
  have hj : S.measure.map (fun ω => (hist ω,S.trajectory ω (k+t))) = S.measure.map hist ⊗ₘ κ :=
    historyFutureLaw S k t
  have hk := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable mp my hj
  have hc := condExp_ae_eq_integral_condDistrib mp my.aemeasurable (measurable_of_countable f).stronglyMeasurable hi
  filter_upwards [hc,ae_of_ae_map mp.aemeasurable hk] with ω hc hk
  rw [hk] at hc
  exact hc

/-- All three source displays use the same natural history of the observed pair. -/
def SourceMeetingConditionalFormula (Z : SourceMarkovProcess Ω (E × E))
    (K : E → E → ℝ≥0∞) (k n : ℕ) (f : E → ℝ) : Prop :=
    let A := {ω | sourcePathFirstHit couplingDiagonal (Z.trajectory ω) = (k : WithTop ℕ)}
    let X := fun ω => f (Z.trajectory ω n).1
    let Y := fun ω => f (Z.trajectory ω n).2
    let g := fun z => ∫ y, f y ∂transitionRowMeasure (countableKernelPower K (n-k)) z
    (∫ ω in A, X ω ∂Z.measure) = (∫ ω in A, Z.measure[X|(sourceMarkovProcessFiltration Z k)] ω ∂Z.measure) ∧
    (Z.measure[X|(sourceMarkovProcessFiltration Z k)] =ᵐ[Z.measure] fun ω => g (Z.trajectory ω k).1) ∧
    (Z.measure[Y|(sourceMarkovProcessFiltration Z k)] =ᵐ[Z.measure] fun ω => g (Z.trajectory ω k).2) ∧
    (∀ ω ∈ A, (Z.trajectory ω k).1 = (Z.trajectory ω k).2) ∧
    (∫ ω in A, X ω ∂Z.measure) = (∫ ω in A, Y ω ∂Z.measure)

private lemma productConditionalFormula (Z : SourceMarkovProcess Ω (E × E))
    (K : E → E → ℝ≥0∞) (rows : ∀ x, ∑' y, K x y = 1) (prod : Z.transition = independentProductKernel K)
    (k n : ℕ) (hkn : k ≤ n) (f : E → ℝ) (hf : ∀ y, |f y| ≤ 1) :
    SourceMeetingConditionalFormula Z K k n f := by
  unfold SourceMeetingConditionalFormula
  intro A X Y g
  let := Z.probability
  have hT := sourceMarkovProcess_firstHit_stopping Z couplingDiagonal
  have hA : MeasurableSet[sourceMarkovProcessFiltration Z k] A := hT.measurableSet_eq k
  have mc := sourceMarkovProcess_coordinate_measurable Z n
  have mf := measurable_of_countable f
  have ix : Integrable X Z.measure := (integrable_const (1:ℝ)).mono' (mf.comp (measurable_fst.comp mc)).aestronglyMeasurable
    (ae_of_all _ fun ω => by simpa using hf (Z.trajectory ω n).1)
  have iy : Integrable Y Z.measure := (integrable_const (1:ℝ)).mono' (mf.comp (measurable_snd.comp mc)).aestronglyMeasurable
    (ae_of_all _ fun ω => by simpa using hf (Z.trajectory ω n).2)
  have cx := conditionalPower Z k (n-k) (f ∘ Prod.fst) (by simpa [Nat.add_sub_of_le hkn] using ix)
  have cy := conditionalPower Z k (n-k) (f ∘ Prod.snd) (by simpa [Nat.add_sub_of_le hkn] using iy)
  rw [Nat.add_sub_of_le hkn] at cx cy
  have marginal (a : E × E) :
      (transitionRowMeasure (countableKernelPower Z.transition (n-k)) a).map Prod.fst =
        transitionRowMeasure (countableKernelPower K (n-k)) a.1 ∧
      (transitionRowMeasure (countableKernelPower Z.transition (n-k)) a).map Prod.snd =
        transitionRowMeasure (countableKernelPower K (n-k)) a.2 := by
    let L := canonicalSourceLawFrom Z.transition Z.transition_row_sum a
    have law : L.measure.map (fun w => w (n-k)) = transitionRowMeasure (countableKernelPower Z.transition (n-k)) a := by
      apply Measure.ext_of_singleton
      intro y
      rw [Measure.map_apply (measurable_pi_apply (n-k) : Measurable (fun w : ℕ → E × E => w (n-k))) (measurableSet_singleton y),source_transitionRowMeasure_singleton]
      exact canonicalSourceLawFrom_marginal _ _ _ _ _
    rw [← law,Measure.map_map measurable_fst (measurable_pi_apply _),Measure.map_map measurable_snd (measurable_pi_apply _)]
    dsimp only [L]
    generalize_proofs hrZ
    simpa only [prod,Function.comp_def] using canonical_independentProduct_coordinate_laws K rows a (n-k)
  have cx' : Z.measure[X|(sourceMarkovProcessFiltration Z k)] =ᵐ[Z.measure] fun ω => g (Z.trajectory ω k).1 := by
    filter_upwards [cx] with ω hw
    refine hw.trans ?_
    change _ = ∫ y, f y ∂transitionRowMeasure (countableKernelPower K (n-k)) _
    rw [← (marginal _).1,integral_map measurable_fst.aemeasurable mf.aestronglyMeasurable]; rfl
  have cy' : Z.measure[Y|(sourceMarkovProcessFiltration Z k)] =ᵐ[Z.measure] fun ω => g (Z.trajectory ω k).2 := by
    filter_upwards [cy] with ω hw
    refine hw.trans ?_
    change _ = ∫ y, f y ∂transitionRowMeasure (countableKernelPower K (n-k)) _
    rw [← (marginal _).2,integral_map measurable_snd.aemeasurable mf.aestronglyMeasurable]; rfl
  have meet (ω) (hω : ω ∈ A) : (Z.trajectory ω k).1 = (Z.trajectory ω k).2 :=
    ((sourcePathFirstHit_eq_coe_iff couplingDiagonal (Z.trajectory ω) k).1 hω).1
  have ex := (setIntegral_condExp (sourceMarkovProcessFiltration Z |>.le k) ix hA).symm
  have ey := setIntegral_condExp (sourceMarkovProcessFiltration Z |>.le k) iy hA
  refine ⟨ex,cx',cy',meet,ex.trans ((integral_congr_ae ?_).trans ey)⟩
  filter_upwards [ae_restrict_of_ae cx', ae_restrict_of_ae cy',
    ae_restrict_mem ((sourceMarkovProcessFiltration Z).le k _ hA)] with ω h₁ h₂ hω
  rw [h₁,h₂,meet ω hω]

theorem source_meeting_conditional_future (S R : SourceMarkovProcess Ω E) (hm : R.measure = S.measure)
    (hk : R.transition = S.transition) (hi : IndepFun S.trajectory R.trajectory S.measure) :
    ∃ Z : SourceMarkovProcess Ω (E × E), Z.measure = S.measure ∧
      Z.trajectory = (fun ω n => (S.trajectory ω n,R.trajectory ω n)) ∧
      ∀ k n, k ≤ n → ∀ f : E → ℝ, (∀ x, |f x| ≤ 1) →
        SourceMeetingConditionalFormula Z S.transition k n f := by
  obtain ⟨Z,hP,hZ,_,_,hprod⟩ := source_original_independent_pair_is_product_chain S R hm hk hi
  have prod : Z.transition = independentProductKernel S.transition := by
    funext a b; exact hprod a.1 a.2 b.1 b.2
  exact ⟨Z,hP,hZ,productConditionalFormula Z S.transition S.transition_row_sum prod⟩

end ProSto.Markov
