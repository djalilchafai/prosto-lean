import ProSto.Markov.SourceGeneralMarkovCoupling
import ProSto.Markov.SourceMarkovProcessLawTransfer

/-! Independent source-chain couplings, on product and original sample spaces. -/
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

variable {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

theorem source_independent_coupling_exists (S : SourceMarkovProcess Ω E)
    (R : SourceMarkovProcess Ω' E) (hk : R.transition = S.transition) :
    IsSourceKernelCoupling (S.measure.prod R.measure) S.transition (independentProductTrajectory S R) ∧
    IndepFun (fun ω : Ω × Ω' => S.trajectory ω.1) (fun ω => R.trajectory ω.2)
      (S.measure.prod R.measure) := by
  classical
  let := S.probability
  let := R.probability
  have hx : (S.measure.prod R.measure).map (S.trajectory ∘ Prod.fst) = S.measure.map S.trajectory := by
    rw [← Measure.map_map S.measurable_trajectory measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  have hy : (S.measure.prod R.measure).map (R.trajectory ∘ Prod.snd) = R.measure.map R.trajectory := by
    rw [← Measure.map_map R.measurable_trajectory measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
  exact ⟨⟨sourceMarkovProcess_transfer_same_law S _ inferInstance _ (S.measurable_trajectory.comp measurable_fst) hx,
    sourceMarkovProcess_transfer_same_law R _ inferInstance _ (R.measurable_trajectory.comp measurable_snd) hy,
    rfl,rfl,rfl,hk,rfl⟩,independentProductTrajectory_independent S R⟩

theorem source_original_independent_pair_is_product_chain (S R : SourceMarkovProcess Ω E)
    (hm : R.measure = S.measure) (hk : R.transition = S.transition)
    (hi : IndepFun S.trajectory R.trajectory S.measure) :
    ∃ Z : SourceMarkovProcess Ω (E × E), Z.measure = S.measure ∧
      Z.trajectory = (fun ω n => (S.trajectory ω n, R.trajectory ω n)) ∧
      IsSourceKernelCoupling Z.measure S.transition Z.trajectory ∧
      (∀ x y, Z.initialLaw (x,y) = S.initialLaw x * R.initialLaw y) ∧
      ∀ x y x' y', Z.transition (x,y) (x',y') = S.transition x x' * S.transition y y' := by
  classical
  let := S.probability
  let := R.probability
  let W := independentProductSourceProcess S R hk
  let pair := fun (p : (ℕ → E) × (ℕ → E)) n => (p.1 n,p.2 n)
  have hp : Measurable pair := Measurable.of_eval fun n =>
    ((measurable_pi_apply n).comp measurable_fst).prodMk ((measurable_pi_apply n).comp measurable_snd)
  let obs := fun ω => (S.trajectory ω,R.trajectory ω)
  have ho : Measurable obs := S.measurable_trajectory.prodMk R.measurable_trajectory
  have hprod := hi.map_prod_eq_prod_map_map S.measurable_trajectory.aemeasurable R.measurable_trajectory.aemeasurable
  have copy : S.measure.map (pair ∘ obs) = W.measure.map W.trajectory := by
    change _ = (S.measure.prod R.measure).map (pair ∘ Prod.map S.trajectory R.trajectory)
    rw [← Measure.map_map hp ho, ← Measure.map_map hp (S.measurable_trajectory.prodMap R.measurable_trajectory)]
    apply congrArg (Measure.map pair)
    change S.measure.map (fun ω => (S.trajectory ω, R.trajectory ω)) = _
    rw [hprod, ← Measure.map_prod_map S.measure R.measure S.measurable_trajectory R.measurable_trajectory,hm]
  let Z := sourceMarkovProcess_transfer_same_law W S.measure S.probability _ (hp.comp ho) copy
  exact ⟨Z,rfl,rfl,⟨S,R,rfl,hm,rfl,hk,rfl⟩,fun _ _ => rfl,fun _ _ _ _ => rfl⟩

end ProSto.Markov
