import ProSto.Brownian.WienerSourceCanonicalBrownian

/-! Adjoining an actual measurable probability-zero component preserves
the filtered Brownian hypotheses, even with arbitrary measurable coordinates
on that component. This will instantiate the raw stopping boundary with a
genuine positive-dimensional Brownian model. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

def brownianNullComponentMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) : Measure (Ω ⊕ ℝ≥0) :=
  P.map Sum.inl

instance brownianNullComponent_probability {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (brownianNullComponentMeasure P) :=
  (Measure.isProbabilityMeasure_map_iff measurable_inl.aemeasurable).mpr inferInstance

def brownianNullComponentFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω] (F : Filtration ℝ≥0 mΩ) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (Ω ⊕ ℝ≥0)) where
  seq t := @Sum.instMeasurableSpace Ω ℝ≥0 (F t) inferInstance
  mono' := by
    intro s t hst A hA
    exact ⟨F.mono hst _ hA.1,hA.2⟩
  le' t := by
    intro A hA
    exact ⟨F.le t _ hA.1,hA.2⟩

def brownianNullComponentProcess {Ω : Type*} {d : ℕ}
    (B : ℝ≥0 → Ω → Fin d → ℝ) (C : ℝ≥0 → ℝ≥0 → Fin d → ℝ) (t : ℝ≥0) : Ω ⊕ ℝ≥0 → Fin d → ℝ :=
  Sum.elim (B t) (C t)

theorem brownianNullComponent_adapted
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} (F : Filtration ℝ≥0 mΩ)
    (B : ℝ≥0 → Ω → Fin d → ℝ) (C : ℝ≥0 → ℝ≥0 → Fin d → ℝ)
    (hB : ∀ t, Measurable[F t] (B t)) (hC : ∀ t, Measurable (C t)) (t : ℝ≥0) :
    Measurable[brownianNullComponentFiltration F t] (brownianNullComponentProcess B C t) :=
  (hB t).sumElim (hC t)

theorem brownianNullComponent_isBrownian
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → Fin d → ℝ)
    (hB : IsSourceFilteredBrownian d P F B) (hcont : ∀ ω, Continuous (fun t => B t ω))
    (C : ℝ≥0 → ℝ≥0 → Fin d → ℝ) (hC : ∀ t, Measurable (C t)) :
    IsSourceFilteredBrownian d (brownianNullComponentMeasure P) (brownianNullComponentFiltration F)
      (brownianNullComponentProcess B C) := by
  let Q := brownianNullComponentMeasure P
  let G := brownianNullComponentFiltration F
  let X := brownianNullComponentProcess B C
  have ha := brownianNullComponent_adapted F B C hB.adapted hC
  have hm (t : ℝ≥0) : Measurable (X t) := (ha t).mono (G.le t) le_rfl
  have hL : MeasurableSet {z : Ω ⊕ ℝ≥0 | ∃ ω, z=Sum.inl ω} := by
    apply measurableSet_sum_iff.mpr
    constructor <;> simp
  have hnull : Q {z : Ω ⊕ ℝ≥0 | ¬∃ ω, z=Sum.inl ω}=0 := by
    change (P.map Sum.inl) ({z : Ω ⊕ ℝ≥0 | ∃ ω, z=Sum.inl ω}ᶜ)=0
    rw [Measure.map_apply measurable_inl hL.compl]
    simp
  have hleft : ∀ᵐ z ∂Q, ∃ ω, z=Sum.inl ω := ae_iff.mpr hnull
  refine ⟨ha,?_,?_,?_,?_⟩
  · filter_upwards [hleft] with z hz
    obtain ⟨ω,rfl⟩ := hz
    exact hcont ω
  · change ∀ᵐ z ∂P.map Sum.inl, X 0 z=0
    rw [ae_map_iff measurable_inl.aemeasurable (measurableSet_eq_fun (hm 0) measurable_const)]
    exact hB.zero_ae
  · intro s t hst
    have hinc : Measurable (fun z => X t z-X s z) := (hm t).sub (hm s)
    refine ⟨hinc.aemeasurable,?_⟩
    change (P.map Sum.inl).map (fun z => X t z-X s z)=_
    rw [Measure.map_map hinc measurable_inl]
    exact (hB.increment_law s t hst).map_eq
  · intro s t hst
    apply (Indep_iff _ _ _).mpr
    intro A D hA hD
    have hAm : MeasurableSet A := ((hm t).sub (hm s)).comap_le A hA
    have hDm : MeasurableSet D := G.le s D hD
    change P.map Sum.inl (A∩D)=P.map Sum.inl A*P.map Sum.inl D
    rw [Measure.map_apply measurable_inl (hAm.inter hDm),Measure.map_apply measurable_inl hAm,
      Measure.map_apply measurable_inl hDm,Set.preimage_inter]
    have hA' : MeasurableSet[MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance] (Sum.inl ⁻¹' A) := by
      obtain ⟨S,hS,rfl⟩ := hA
      exact ⟨S,hS,rfl⟩
    exact (Indep_iff _ _ _).mp (hB.increment_indep s t hst) _ _ hA' hD.1

end ProSto.Brownian
