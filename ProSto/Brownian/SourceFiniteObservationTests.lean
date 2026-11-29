import ProSto.Brownian.SourcePositiveTimeSigmaBoundary
import ProSto.Brownian.FrenchExpectationMonotoneClass
import ProSto.Brownian.BmpropBlumenthalMonotoneClass
import ProSto.Brownian.BmpropFullSourceTheorem

/-! Bounded tests of finitely many positive observations and the sigma-field
they generate, together with pointwise-limit closure for the English
independence class. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

def FiniteObservationTest {Ω I : Type*} (X : I → Ω → ℝ) (Y : Ω → ℝ) : Prop :=
  ∃ S : Finset I, S.Nonempty ∧ ∃ f : (S → ℝ) → ℝ, Measurable f ∧
    (∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) ∧ Y = fun ω => f (fun i => X i.1 ω)

theorem finite_observation_test_of_bounded_composite {Ω I : Type*} (X : I → Ω → ℝ)
    (S : Finset I) (hS : S.Nonempty) (f : (S → ℝ) → ℝ) (hf : Measurable f)
    (C : ℝ) (hc : 0 ≤ C) (h : ∀ ω, |f (fun i => X i.1 ω)| ≤ C) :
    FiniteObservationTest X (fun ω => f (fun i => X i.1 ω)) := by
  let g := fun x => max (-C) (min C (f x))
  refine ⟨S,hS,g,measurable_const.max (measurable_const.min hf),⟨C,?_⟩,?_⟩
  · intro x
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨le_max_left ..,max_le (by linarith) (min_le_left ..)⟩
  · funext ω
    have hh := abs_le.mp (h ω)
    simp [g,min_eq_right hh.2,max_eq_right hh.1]

theorem finite_observation_test_ordered {Ω I : Type*} [LinearOrder I] (X : I → Ω → ℝ)
    {Y : Ω → ℝ} (h : FiniteObservationTest X Y) :
    ∃ (k : ℕ) (times : Fin k → I) (g : (Fin k → ℝ) → ℝ),
      0 < k ∧ StrictMono times ∧ Measurable g ∧ (∃ C : ℝ, ∀ x, ‖g x‖ ≤ C) ∧
      Y = fun ω => g (fun i => X (times i) ω) := by
  obtain ⟨S,hS,f,hf,⟨C,hC⟩,rfl⟩ := h
  let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
  refine ⟨S.card,fun i => (e i).1,fun z => f (fun j => z (e.symm j)),Finset.card_pos.mpr hS,
    fun i j hij => e.strictMono hij,hf.comp (Measurable.of_eval fun j => measurable_pi_apply _),
    ⟨C,fun x => hC _⟩,?_⟩
  funext ω
  simp

theorem finite_observation_test_mul {Ω I : Type*} (X : I → Ω → ℝ) {Y Z : Ω → ℝ}
    (hY : FiniteObservationTest X Y) (hZ : FiniteObservationTest X Z) :
    FiniteObservationTest X (fun ω => Y ω*Z ω) := by
  classical
  obtain ⟨S,hs,f,hf,⟨C,hC⟩,rfl⟩ := hY
  obtain ⟨T,ht,g,hg,⟨D,hD⟩,rfl⟩ := hZ
  let U := S ∪ T
  let first := fun (x : U → ℝ) (i : S) => x ⟨i,Finset.mem_union_left _ i.2⟩
  let second := fun (x : U → ℝ) (j : T) => x ⟨j,Finset.mem_union_right _ j.2⟩
  have hfm : Measurable first := Measurable.of_eval fun i => measurable_pi_apply _
  have hgm : Measurable second := Measurable.of_eval fun j => measurable_pi_apply _
  refine ⟨U,hs.mono Finset.subset_union_left,fun x => f (first x)*g (second x),
    (hf.comp hfm).mul (hg.comp hgm), ⟨C*D,?_⟩,rfl⟩
  intro x
  rw [norm_mul]
  exact mul_le_mul (hC _) (hD _) (norm_nonneg _) ((norm_nonneg _).trans (hC (first x)))

theorem finite_observation_tests_generate {Ω I : Type*} (X : I → Ω → ℝ) :
    (⨆ Y : {f : Ω → ℝ // FiniteObservationTest X f}, MeasurableSpace.comap Y.1 inferInstance) =
      MeasurableSpace.comap (fun ω i => X i ω) inferInstance := by
  classical
  apply le_antisymm
  · apply iSup_le
    rintro ⟨Y,S,hS,f,hf,hb,rfl⟩
    let K := MeasurableSpace.comap (fun ω i => X i ω) inferInstance
    have hm : Measurable[K] (fun ω (i : S) => X i.1 ω) := Measurable.of_eval
      (fun i => (measurable_pi_apply i.1).comp (comap_measurable (fun ω j => X j ω)))
    exact (hf.comp hm).comap_le
  · simp only [MeasurableSpace.pi,MeasurableSpace.comap_iSup,MeasurableSpace.comap_comp,Function.comp_def]
    apply iSup_le
    intro i A hA
    obtain ⟨D,hD,rfl⟩ := hA
    let f := D.indicator (fun _ => (1:ℝ))
    let Y := fun ω => f (X i ω)
    let j : ({i} : Finset I) := ⟨i,Finset.mem_singleton_self i⟩
    have hY : FiniteObservationTest X Y := by
      refine ⟨{i},Finset.singleton_nonempty _,fun x => f (x j),
        (measurable_const.indicator hD).comp (measurable_pi_apply _),⟨1,?_⟩,rfl⟩
      intro x
      by_cases hx : x j ∈ D <;> simp [f,hx]
    apply (le_iSup (fun Z : {f : Ω → ℝ // FiniteObservationTest X f} => MeasurableSpace.comap Z.1 inferInstance) ⟨Y,hY⟩)
    refine ⟨{1},measurableSet_singleton _,?_⟩
    ext ω
    by_cases h : X i ω ∈ D <;> simp [Y,f,h]

theorem event_independent_tests_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (A : Set Ω) (hA : MeasurableSet A) (X : ℕ → Ω → ℝ)
    (Y : Ω → ℝ) (hX : ∀ n, Measurable (X n)) (hY : Measurable Y)
    (hi : ∀ n, IndepFun (X n) (A.indicator (fun _ => (1 : ℝ))) P)
    (ht : ∀ ω, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω))) :
    IndepFun Y (A.indicator (fun _ => (1 : ℝ))) P := by
  apply IndepFun.symm
  apply indicator_indepFun_of_bcf hA.nullMeasurableSet hY.aemeasurable
  intro f
  have hf (n : ℕ) : FrenchExpectationClass P A (fun ω => f (X n ω)) :=
    frenchExpectation_of_indep hA (f.continuous.measurable.comp (hX _))
      ⟨‖f‖,fun ω => f.norm_coe_le_norm _⟩
      ((hi n).comp f.continuous.measurable measurable_id)
  exact (frenchExpectation_bounded_limit hf (f.continuous.measurable.comp hY) ‖f‖
    (fun n ω => f.norm_coe_le_norm _) (fun ω => f.continuous.continuousAt.tendsto.comp (ht ω))).2.2

/-- After the zero-one law is proved, every variable is independent of the
indicator of the specified germ event, since that indicator is a.s. constant. -/
theorem brownian_germ_indicator_all_tests {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (A : Set Ω) (hA : MeasurableSet[bmpropF0plusAll
      (Filtration.natural B (fun t => (hm t).stronglyMeasurable))] A) (Y : Ω → ℝ) :
    IndepFun Y (A.indicator (fun _ => (1 : ℝ))) P := by
  let F := Filtration.natural B (fun t => (hm t).stronglyMeasurable)
  have hmeas : MeasurableSet A :=
    F.le 1 _ ((MeasurableSpace.measurableSet_iInf.mp hA) ⟨1,by norm_num⟩)
  rcases bmprop_natural_zero_one_all hB hm A hA with h | h
  · have he : ∀ᵐ ω ∂P, ω ∉ A := by
      apply ae_iff.mpr
      simpa only [not_not,ofPred_mem_eq] using h
    exact (indepFun_const_right Y (0:ℝ)).congr .rfl (he.mono fun ω hω => by simp [hω])
  · have he := (ae_mem_iff_measure_eq hmeas.nullMeasurableSet).mpr (h.trans (measure_univ.symm))
    exact (indepFun_const_right Y (1:ℝ)).congr .rfl (he.mono fun ω hω => by simp [hω])

end ProSto.Brownian
