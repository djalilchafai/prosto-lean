import ProSto.Poisson.InsurancePoissonRuinLadderDeterministicRestart

/-! The actual future at an increment-history stopping time. Infinite times
are given a harmless value; probability statements require actual AE finiteness. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace ProSto.Poisson

def insuranceRuinLadderStoppedTail {Ω : Type*} (Z : ℕ → Ω → ℝ)
    (τ : Ω → WithTop ℕ) (ω : Ω) : ℕ → ℝ :=
  insuranceRuinLadderTail Z ((τ ω).untopD 0) ω

theorem insuranceRuinLadderStoppedTail_measurable {Ω : Type*} [MeasurableSpace Ω]
    (Z : ℕ → Ω → ℝ) (hZ : ∀ i, Measurable (Z i)) (τ : Ω → WithTop ℕ)
    (hτ : IsStoppingTime (insuranceRuinLadderFiltration Z hZ) τ) :
    Measurable (insuranceRuinLadderStoppedTail Z τ) := by
  have hu : Measurable (fun ω => (τ ω).untopD 0) :=
    (measurable_of_countable (fun t : WithTop ℕ => t.untopD 0)).comp hτ.measurable'
  have hf : Measurable (fun q : Ω × ℕ => insuranceRuinLadderTail Z q.2 q.1) :=
    measurable_from_prod_countable_left (insuranceRuinLadderTail_measurable Z hZ)
  exact hf.comp (measurable_id.prodMk hu)

theorem insuranceRuinLadderStoppedTail_atom {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Z : ℕ → Ω → ℝ) (hZ : ∀ i, Measurable (Z i))
    (hi : iIndepFun Z P) (heq : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    (τ : Ω → WithTop ℕ) (hτ : IsStoppingTime (insuranceRuinLadderFiltration Z hZ) τ)
    (n : ℕ) (A : Set (ℕ → ℝ)) (hA : MeasurableSet A) :
    P ({ω | τ ω = n} ∩ insuranceRuinLadderStoppedTail Z τ ⁻¹' A) =
      P {ω | τ ω = n} * P ((fun ω i => Z i ω) ⁻¹' A) := by
  have hu (k : ℕ) : (k : WithTop ℕ).untopD 0 = k := rfl
  have hs : {ω | τ ω = n} ∩ insuranceRuinLadderStoppedTail Z τ ⁻¹' A =
      {ω | τ ω = n} ∩ insuranceRuinLadderTail Z n ⁻¹' A := by
    ext ω
    simp only [mem_inter_iff, mem_setOf_eq, mem_preimage]
    constructor <;> rintro ⟨h,h'⟩ <;> refine ⟨h,?_⟩ <;>
      simpa [insuranceRuinLadderStoppedTail,h,hu] using h'
  rw [hs]
  have hh := (insuranceRuinLadderTail_independent_history P Z hZ hi n).indepSet_of_measurableSet
    (hτ.measurableSet_eq n) (MeasurableSet.preimage hA (Measurable.of_comap_le le_rfl))
  calc
    _ = P {ω | τ ω = n} * P (insuranceRuinLadderTail Z n ⁻¹' A) := hh.measure_inter_eq_mul
    _ = _ := by rw [(insuranceRuinLadderTail_identDistrib P Z hZ hi heq n).measure_mem_eq hA]

/-- A countable partition by the genuinely finite stopping atoms. -/
theorem insuranceRuinLadder_measure_partition {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (τ : Ω → WithTop ℕ) (hτ : Measurable τ)
    (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) (B : Set Ω) (hB : MeasurableSet B) :
    P B = ∑' n : ℕ, P (B ∩ {ω | τ ω = n}) := by
  have he : B =ᵐ[P] ⋃ n : ℕ, B ∩ {ω | τ ω = n} := by
    filter_upwards [hfin] with ω hω
    obtain ⟨n,hn⟩ := WithTop.ne_top_iff_exists.mp hω
    simp only [mem_iUnion,mem_inter_iff,mem_ofPred_eq]
    apply propext
    exact ⟨fun hb => ⟨n,hb,hn.symm⟩,fun ⟨_,hb,_⟩ => hb⟩
  rw [measure_congr he]
  apply measure_iUnion
  · intro i j hij
    apply disjoint_left.mpr
    intro ω hi hj
    have hc : (i : WithTop ℕ) = j := hi.2.symm.trans hj.2
    exact hij (WithTop.coe_injective hc)
  · intro n
    exact hB.inter ((measurableSet_singleton _).preimage hτ)

theorem insuranceRuinLadderStoppedTail_law {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → ℝ) (hZ : ∀ i, Measurable (Z i))
    (hi : iIndepFun Z P) (heq : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    (τ : Ω → WithTop ℕ) (hτ : IsStoppingTime (insuranceRuinLadderFiltration Z hZ) τ)
    (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) :
    IdentDistrib (insuranceRuinLadderStoppedTail Z τ) (fun ω i => Z i ω) P P := by
  refine ⟨(insuranceRuinLadderStoppedTail_measurable Z hZ τ hτ).aemeasurable,
    (measurable_pi_iff.mpr hZ).aemeasurable,?_⟩
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply (insuranceRuinLadderStoppedTail_measurable Z hZ τ hτ) hA,
    Measure.map_apply (measurable_pi_iff.mpr hZ) hA]
  rw [insuranceRuinLadder_measure_partition P τ hτ.measurable' hfin _
    (hA.preimage (insuranceRuinLadderStoppedTail_measurable Z hZ τ hτ))]
  have hatom (n : ℕ) :
      P (insuranceRuinLadderStoppedTail Z τ ⁻¹' A ∩ {ω | τ ω = n}) =
        P {ω | τ ω = n} * P ((fun ω i => Z i ω) ⁻¹' A) := by
    rw [inter_comm]
    exact insuranceRuinLadderStoppedTail_atom P Z hZ hi heq τ hτ n A hA
  simp_rw [hatom]
  rw [ENNReal.tsum_mul_right]
  have hp := insuranceRuinLadder_measure_partition P τ hτ.measurable' hfin univ MeasurableSet.univ
  simp only [univ_inter,measure_univ] at hp
  rw [← hp,one_mul]

end ProSto.Poisson
