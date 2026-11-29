import ProSto.Brownian.BmreflecSupremumLaw

/-! Isolated D16 proof companion. A null common endpoint atom justifies the
closed-event partition. The half-open partition is valid
without that restriction, including t=a=0. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
noncomputable section
namespace ProSto.Brownian

theorem measure_halfopen_endpoint_partition {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (E : Set Ω) (hE : MeasurableSet E) (X : Ω → ℝ) (hX : Measurable X) (a : ℝ) :
    P E=P (E∩{ω | X ω≤a})+P (E∩{ω | a<X ω}) := by
  have he : E=(E∩{ω | X ω≤a})∪(E∩{ω | a<X ω}) := by
    ext ω
    constructor
    · intro h
      by_cases hh : X ω≤a
      · exact Or.inl ⟨h,hh⟩
      · exact Or.inr ⟨h,lt_of_not_ge hh⟩
    · rintro (⟨h,_⟩ | ⟨h,_⟩) <;> exact h
  have hd : Disjoint (E∩{ω | X ω≤a}) (E∩{ω | a<X ω}) := by
    apply disjoint_left.mpr
    intro ω hL hR
    have hl : X ω≤a := hL.2
    have hr : a<X ω := hR.2
    exact not_lt_of_ge hl hr
  calc
    P E=P ((E∩{ω | X ω≤a})∪(E∩{ω | a<X ω})) := congrArg P he
    _=P (E∩{ω | X ω≤a})+P (E∩{ω | a<X ω}) :=
      measure_union hd (hE.inter (measurableSet_lt measurable_const hX))

theorem measure_closed_endpoint_partition_of_no_atom {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (E : Set Ω) (hE : MeasurableSet E) (X : Ω → ℝ) (hX : Measurable X)
    (a : ℝ) (hnull : P {ω | X ω=a}=0) :
    P E=P (E∩{ω | X ω≤a})+P (E∩{ω | a≤X ω}) := by
  have hne : ∀ᵐ ω ∂P, X ω≠a := ae_iff.mpr (by simpa only [not_not] using hnull)
  have he : (E∩{ω | a≤X ω}) =ᵐ[P] (E∩{ω | a<X ω}) := by
    filter_upwards [hne] with ω hω
    change (ω∈E ∧ a≤X ω)=(ω∈E ∧ a<X ω)
    apply propext
    constructor
    · exact fun h => ⟨h.1,lt_of_le_of_ne h.2 (Ne.symm hω)⟩
    · exact fun h => ⟨h.1,h.2.le⟩
  rw [measure_congr he]
  exact measure_halfopen_endpoint_partition P E hE X hX a

theorem brownian_positive_time_closed_endpoint_partition {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (t : ℝ≥0) (ht : 0<t) (a : ℝ) :
    P {ω | a≤pathSupremum (B := B) t ω}=
      P {ω | a≤pathSupremum (B := B) t ω ∧ B t ω≤a}+
      P {ω | a≤pathSupremum (B := B) t ω ∧ a≤B t ω} := by
  exact measure_closed_endpoint_partition_of_no_atom P _
    (measurableSet_le measurable_const (brownian_pathSupremum_measurable P B hm hB.cont t))
    (B t) (hm t) a (brownian_positive_time_no_atom hB t ht a)

theorem french_reflection_positive_time_partition {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (hcomplete : BrownianCompleteFiltration P F) (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable[F t] (B t))
    (t : ℝ≥0) (ht : 0<t) (a : ℝ) :
    P {ω | a≤pathSupremum (B := B) t ω}=
      P {ω | a≤pathSupremum (B := B) t ω ∧ B t ω≤a}+
      P {ω | a≤pathSupremum (B := B) t ω ∧ a≤B t ω} := by
  let _ : P.IsComplete := ⟨fun N hN => F.le 0 N (hcomplete N hN)⟩
  exact brownian_positive_time_closed_endpoint_partition P B hB
    (fun s => (hm s).mono (F.le s) le_rfl) t ht a

/-- The reflection-law theorem itself retains t=0; this is not the false
closed-event partition used at the double-counted atom. -/
theorem french_reflection_supremum_abs_law_companion {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (hcomplete : BrownianCompleteFiltration P F) (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable[F t] (B t)) (t : ℝ≥0) :
    P.map (pathSupremum (B := B) t)=P.map (fun ω => |B t ω|) := by
  let _ : P.IsComplete := ⟨fun N hN => F.le 0 N (hcomplete N hN)⟩
  exact bmreflec_supremum_abs_law P B hB (fun s => (hm s).mono (F.le s) le_rfl) t
end ProSto.Brownian
