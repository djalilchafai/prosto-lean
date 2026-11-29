import ProSto.Martingales.SourceGamblerRuinWalk

/-! Under the nearest-neighbour hypothesis, a centered unit-variance
increment is a fair sign even though a zero increment is initially allowed. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace ProSto.Martingales

theorem source_centered_nearest_neighbor_stake {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → ℤ) (hm : Measurable Z)
    (hs : ∀ᵐ ω ∂P, Z ω ∈ ({-1,0,1}:Set ℤ))
    (hmean : (∫ ω, (Z ω:ℝ) ∂P)=0) (hvar : Var[fun ω => (Z ω:ℝ);P]=1) :
    P.real {ω | Z ω=1}=1/2 ∧ P.real {ω | Z ω = -1}=1/2 ∧
    HasLaw Z (bernoulliMeasure (1:ℤ) (-1) ⟨1/2,by norm_num⟩) P := by
  classical
  simp only [mem_insert_iff,mem_singleton_iff] at hs
  let X := fun ω => (Z ω:ℝ)
  have mX : Measurable X := (measurable_of_countable _).comp hm
  have h2 : MemLp X 2 P := MemLp.of_bound mX.aestronglyMeasurable 1 (by
    filter_upwards [hs] with ω h
    rcases h with h|h|h <;> norm_num [X,h])
  have hi := h2.integrable one_le_two
  let A := {ω | Z ω=1}
  let B := {ω | Z ω = -1}
  have hA : MeasurableSet A := measurableSet_eq_fun hm measurable_const
  have hB : MeasurableSet B := measurableSet_eq_fun hm measurable_const
  have sq : (∫ ω, (X ω)^2 ∂P)=1 := by
    rw [variance_eq_integral mX.aemeasurable,hmean] at hvar
    simpa [X] using hvar
  have moments (sgn : ℝ) (D : Set Ω) (hmD : MeasurableSet D)
      (calcD : ∀ᵐ ω ∂P, (X ω)^2+sgn*X ω=D.indicator (fun _ => 2) ω) : P.real D=1/2 := by
    have h := integral_congr_ae calcD
    rw [integral_add h2.integrable_sq (hi.const_mul sgn),integral_const_mul,sq,
      show (∫ ω, X ω ∂P)=0 from hmean,integral_indicator_const _ hmD,smul_eq_mul] at h
    linarith
  have a : P.real A=1/2 := moments 1 A hA (by
    filter_upwards [hs] with ω h
    rcases h with h|h|h <;> norm_num [X,A,h])
  have b : P.real B=1/2 := moments (-1) B hB (by
    filter_upwards [hs] with ω h
    rcases h with h|h|h <;> norm_num [X,B,h])
  have decomp : Disjoint A B := disjoint_left.mpr (fun ω ha hb => by
    have e : (1:ℤ) = -1 := (show Z ω=1 from ha).symm.trans hb; norm_num at e)
  have mass : P.real (A∪B)=1 := by rw [measureReal_union decomp hB,a,b]; norm_num
  have full : ∀ᵐ ω ∂P, ω∈A∪B := (mem_ae_iff_prob_eq_one (hA.union hB)).mpr
    ((ENNReal.toReal_eq_one_iff _).mp mass)
  let p : unitInterval := ⟨1/2,by norm_num⟩
  refine ⟨a,b,hm.aemeasurable,Measure.ext_of_singleton fun z => ?_⟩
  rw [Measure.map_apply hm (measurableSet_singleton _)]
  by_cases h : z=1
  · subst z
    change P A=_
    rw [←ENNReal.ofReal_toReal (measure_ne_top P A)]
    change ENNReal.ofReal (P.real A)=_
    rw [a]; norm_num [bernoulliMeasure_apply,p,measurableSet_singleton]
    rw [← ENNReal.ofReal_coe_nnreal]
    congr 1
  by_cases g : z = -1
  · subst z
    change P B=_
    rw [←ENNReal.ofReal_toReal (measure_ne_top P B)]
    change ENNReal.ofReal (P.real B)=_
    rw [b]; norm_num [bernoulliMeasure_apply,p,measurableSet_singleton]
    rw [← ENNReal.ofReal_coe_nnreal]
    congr 1
    norm_num [unitInterval.toNNReal,unitInterval.symm] <;> rfl
  have hz : P (Z ⁻¹' {z})=0 := measure_mono_null (by
    intro ω hω hf; rcases hf with x|y
    · exact h ((show Z ω=z from hω).symm.trans x)
    · exact g ((show Z ω=z from hω).symm.trans y)) (ae_iff.mp full)
  rw [hz]
  exact (bernoulliMeasure_apply_of_notMem_of_notMem _ (measurableSet_singleton _) (by simpa [eq_comm] using h)
    (by simpa [eq_comm] using g)).symm

end ProSto.Martingales
