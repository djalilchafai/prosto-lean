import ProSto.Markov.FiniteSourceRecurrentClassIndex

/-! Source `rec-fini`: finite invariant measures vanish on transient states.
Each actual recurrent-class projection is invariant; normalizing that derived
projection gives its coefficient times the unique supported class law. -/
open MeasureTheory Set Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E] in
/-- Source finite singleton masses imply finite total mass on finite E. -/
theorem finite_source_weight_total_lt_top [Finite E] (μ : E → ℝ≥0∞)
    (hf : ∀ y,μ y≠⊤) : (∑' y,μ y)<⊤ := by
  let := Fintype.ofFinite E
  rw [tsum_fintype]
  exact ENNReal.sum_lt_top.mpr (fun y _ => lt_top_iff_ne_top.mpr (hf y))

def sourceInvariantClassProjection (C : Set E) (μ : E → ℝ≥0∞) (y : E) : ℝ≥0∞ :=
  if y∈C then μ y else 0

/-- No incoming mass from another class is assumed zero. It is derived from
finite invariant transient mass zero and recurrent-class closedness. -/
theorem finite_source_class_projection_invariant [Finite E] (K : E → E → ℝ≥0∞)
    (hK : ∀ z,∑' y,K z y=1) (x : E) (hx : sourceStateRecurrent K hK x)
    (μ : E → ℝ≥0∞) (hμ : InvariantENNWeight K μ) (hf : ∀ y,μ y≠⊤) :
    InvariantENNWeight K (sourceInvariantClassProjection (sourceCommunicationClass K x) μ) := by
  have htotal := ne_of_lt (finite_source_weight_total_lt_top μ hf)
  intro y
  by_cases hy : y∈sourceCommunicationClass K x
  · rw [show sourceInvariantClassProjection (sourceCommunicationClass K x) μ y=μ y by
      simp [sourceInvariantClassProjection,hy],← hμ y]
    apply tsum_congr
    intro z
    by_cases hz : z∈sourceCommunicationClass K x
    · simp [sourceInvariantClassProjection,hz]
    · by_cases hzr : sourceStateRecurrent K hK z
      · have hk : K z y=0 := by
          by_contra hn
          have hp : 0<countableKernelPower K 1 z y := by
            simpa [countableKernelPower,countableKernelComp,ite_mul] using pos_iff_ne_zero.mpr hn
          have hzy := sourceRecurrentClass_power_stays K hK z hzr z
            (sourceCommunicationClass_self K z) 1 y hp
          exact hz (sourceKernelCommunicates_trans K hy (sourceKernelCommunicates_symm K hzy))
        simp [hk]
      · have hzμ := finiteInvariantWeight_zero_at_transient K hK μ hμ htotal z
          ((sourceStateTransient_iff_not_recurrent K hK z).mpr hzr)
        simp [sourceInvariantClassProjection,hz,hzμ]
  · rw [show sourceInvariantClassProjection (sourceCommunicationClass K x) μ y=0 by
      simp [sourceInvariantClassProjection,hy]]
    apply ENNReal.tsum_eq_zero.mpr
    intro z
    by_cases hz : z∈sourceCommunicationClass K x
    · simp [sourceRecurrentClass_row_support K hK x hx z hz y hy]
    · simp [sourceInvariantClassProjection,hz]

/-- A finite invariant class projection is its actual class mass times the
unique class probability. Zero class mass is treated before normalization. -/
theorem finite_source_class_projection_proportional [Finite E] (K : E → E → ℝ≥0∞)
    (hK : ∀ z,∑' y,K z y=1) (x : E) (hx : sourceStateRecurrent K hK x)
    (μ : E → ℝ≥0∞) (hμ : InvariantENNWeight K μ) (hf : ∀ y,μ y≠⊤) (y : E) :
    sourceInvariantClassProjection (sourceCommunicationClass K x) μ y =
      (∑' z,sourceInvariantClassProjection (sourceCommunicationClass K x) μ z)*
        sourceRecurrentClassProbability K hK x hx y := by
  let ν := sourceInvariantClassProjection (sourceCommunicationClass K x) μ
  let a := ∑' z,ν z
  have hν := finite_source_class_projection_invariant K hK x hx μ hμ hf
  have haFinite : a≠⊤ := by
    apply ne_of_lt
    exact finite_source_weight_total_lt_top ν (fun z => by
      by_cases hz : z∈sourceCommunicationClass K x
      · simpa [ν,sourceInvariantClassProjection,hz] using hf z
      · simp [ν,sourceInvariantClassProjection,hz])
  by_cases ha : a=0
  · have hz : ν y=0 := ENNReal.tsum_eq_zero.mp ha y
    change ν y=a*_
    rw [ha,hz,zero_mul]
  · have hnormInv : InvariantENNWeight K (fun z => ν z/a) := by
      intro z
      simp only [div_eq_mul_inv,← mul_assoc]
      rw [ENNReal.tsum_mul_right,hν z]
    have hnormSum : (∑' z,ν z/a)=1 := by
      simp only [div_eq_mul_inv]
      rw [ENNReal.tsum_mul_right]
      exact ENNReal.mul_inv_cancel ha haFinite
    have hs : ∀ z,z∉sourceCommunicationClass K x → ν z/a=0 := by
      intro z hz
      simp [ν,sourceInvariantClassProjection,hz]
    have hnorm := sourceRecurrentClassProbability_unique K hK x hx (fun z => ν z/a) hnormInv hnormSum hs
    change ν y=a*_
    rw [← congrFun hnorm y]
    exact (ENNReal.mul_div_cancel ha haFinite).symm

/-- The coefficient is canonically the mass of the actual quotient class. -/
theorem finite_source_index_projection_proportional [Finite E] (K : E → E → ℝ≥0∞)
    (hK : ∀ z,∑' y,K z y=1) (q : sourceRecurrentClassIndex K hK)
    (μ : E → ℝ≥0∞) (hμ : InvariantENNWeight K μ) (hf : ∀ y,μ y≠⊤) (y : E) :
    sourceInvariantClassProjection (sourceRecurrentClassSet K hK q) μ y =
      (∑' z,sourceInvariantClassProjection (sourceRecurrentClassSet K hK q) μ z)*
        sourceRecurrentClassLaw K hK q y := by
  rw [sourceRecurrentClassSet_eq_class]
  exact finite_source_class_projection_proportional K hK _
    (sourceRecurrentClassRepresentative_recurrent K hK q) μ hμ hf y

end ProSto.Markov
