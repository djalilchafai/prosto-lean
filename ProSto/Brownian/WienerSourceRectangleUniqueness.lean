import ProSto.Brownian.WienerSourceMeasureExt
import Mathlib.Data.Finset.Sort

/-! The literal strict-positive finite cylinder probabilities determine a
probability on continuous paths. No zero-time law is added as a premise. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem sourceWiener_finite_box_ext {ι V : Type*} [Fintype ι] [MeasurableSpace V]
    (P Q : Measure (ι → V)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hbox : ∀ D : ι → Set V, (∀ i, MeasurableSet (D i)) → P (Set.univ.pi D)=Q (Set.univ.pi D)) : P=Q := by
  let C := Set.pi Set.univ '' Set.pi Set.univ (fun _ : ι => {S : Set V | MeasurableSet S})
  apply ext_of_generate_finite C
    (generateFrom_eq_pi (fun _ : ι => MeasurableSpace.generateFrom_measurableSet)
      (fun _ : ι => isCountablySpanning_measurableSet)).symm isPiSystem_pi
  · rintro _ ⟨D,hD,rfl⟩
    exact hbox D (fun i => hD i (Set.mem_univ i))
  · simp

theorem sourceWiener_measure_ext_strict_rectangles {d : ℕ}
    (P Q : Measure (SourceWienerPath d)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hrect : ∀ (n : ℕ), 0<n → ∀ (u : Fin n → ℝ≥0), StrictMono u → (∀ i, 0<u i) →
      ∀ D : Fin n → Set (Fin d → ℝ), (∀ i, MeasurableSet (D i)) →
        P {w | ∀ i, w (u i)∈D i}=Q {w | ∀ i, w (u i)∈D i}) : P=Q := by
  classical
  apply sourceWiener_measure_ext_positive
  intro I
  by_cases hI : I.Nonempty
  · let e : Fin I.card ≃o I := I.orderIsoOfFin rfl
    let u : Fin I.card → ℝ≥0 := fun i => (e i).val.val
    have hu : StrictMono u := fun i j hij => e.strictMono hij
    have hpos (i : Fin I.card) : 0<u i := (e i).val.property
    have hordered : P.map (fun w i => w (u i))=Q.map (fun w i => w (u i)) := by
      have hm : Measurable (fun w : SourceWienerPath d => fun i => w (u i)) :=
        Measurable.of_eval (fun i => sourceWienerEvaluation_measurable d (u i))
      haveI : IsProbabilityMeasure (P.map (fun w i => w (u i))) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
      haveI : IsProbabilityMeasure (Q.map (fun w i => w (u i))) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
      apply sourceWiener_finite_box_ext
      intro D hD
      rw [Measure.map_apply hm (MeasurableSet.univ_pi hD),Measure.map_apply hm (MeasurableSet.univ_pi hD)]
      have hp : (fun w : SourceWienerPath d => fun i => w (u i)) ⁻¹' (Set.univ.pi D)=
          {w | ∀ i, w (u i)∈D i} := by ext w; simp
      rw [hp]
      exact hrect I.card (Finset.card_pos.mpr hI) u hu hpos D hD
    let R : (Fin I.card → Fin d → ℝ) → I → Fin d → ℝ := fun x i => x (e.symm i)
    have hmR : Measurable R := Measurable.of_eval (fun i => measurable_pi_apply _)
    have hm : Measurable (fun w : SourceWienerPath d => fun i => w (u i)) :=
      Measurable.of_eval (fun i => sourceWienerEvaluation_measurable d (u i))
    have he := congrArg (fun ν : Measure (Fin I.card → Fin d → ℝ) => ν.map R) hordered
    rw [Measure.map_map hmR hm,Measure.map_map hmR hm] at he
    have hcomp : R ∘ (fun w : SourceWienerPath d => fun i => w (u i))=
        (fun w (i : I) => sourceWienerEvaluation d i.val.val w) := by
      funext w i
      simp only [R,Function.comp_def,u,e.apply_symm_apply,sourceWienerEvaluation]
    simpa only [hcomp] using he
  · haveI : IsEmpty I := ⟨fun i => hI ⟨i.val,i.property⟩⟩
    have he : (fun w : SourceWienerPath d => fun i : I => sourceWienerEvaluation d i.val.val w)=
        (fun _ => (0 : I → Fin d → ℝ)) := by funext w i; exact isEmptyElim i
    simp only [he,Measure.map_const,measure_univ,one_smul]

end ProSto.Brownian
