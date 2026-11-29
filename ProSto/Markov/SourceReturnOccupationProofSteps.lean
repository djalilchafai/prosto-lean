import ProSto.Markov.SourceReturnOccupationMassBalance

/-! Tonelli, time shifting, and the repeated subinvariance argument in the
proof of the pre-return occupation lemma, French lines 1762–1815. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

theorem return_occupation_tonelli (K : E → E → ℝ≥0∞) (hr : ∀ x, ∑' y, K x y=1) (x : E) :
    let P := (canonicalSourceLawFrom K hr x).measure
    let V := visitsBeforeReturn (fun (n : ℕ) (ω : ℕ → E) => ω n) (actualFirstReturn x)
    (∑' y, ∫⁻ ω, V y ω ∂P) = ∫⁻ ω, ∑' y,V y ω ∂P ∧
    (∫⁻ ω, ∑' y,V y ω ∂P) = ∫⁻ ω, optionNatToENNReal (actualFirstReturn x ω) ∂P := by
  intro P V
  have h := lintegral_tsum (μ := P) (fun y => (actualVisitsBeforeReturn_measurable x y).aemeasurable)
  exact ⟨h.symm,h.trans (sourceChain_meanVisits_total (canonicalSourceLawFrom K hr x) x)⟩

theorem shifted_return_visit_expectations (K : E → E → ℝ≥0∞) (hr : ∀ x, ∑' y,K x y=1) (x y : E) :
    let L := canonicalSourceLawFrom K hr x
    let X := fun (n : ℕ) (ω : ℕ → E) => ω n
    let T := actualFirstReturn x
    let m := expectedShiftedVisitsBeforeReturn L.measure X T y
    let v := canonicalReturnOccupationWeight K hr x
    m ≤ v y ∧
    (sourceStateRecurrent K hr x → (∀ᵐ ω ∂L.measure, ∃ n : ℕ, T ω=some n ∧ ω n=x) ∧ m=v y) ∧
    m = ∫⁻ ω, shiftedVisitsBeforeReturnCount X T y ω ∂L.measure ∧
    m = (∑' n, L.measure {ω | beforeReturnTime T n ω ∧ ω (n+1)=y}) ∧
    m = ∑' z, K z y*v z := by
  intro L X T m v
  have hx : L.initialLaw x=1 := canonicalSourceLawFrom_initial_self K hr x
  have flow : m=∑' z, K z y*v z := sourceChain_meanVisits_flow L x hx y
  have sub : (∑' z,K z y*v z) ≤ v y := sourceChain_meanVisits_subinvariant L x hx y
  refine ⟨flow.trans_le sub,fun hc => ?_,rfl,?_,flow⟩
  · have ha := (sourceStateRecurrent_iff_actual_return K hr x).mp hc
    refine ⟨?_,flow.trans (sourceChain_meanVisits_invariant_of_recurrent L x hx ha y)⟩
    filter_upwards [ha,sourceChain_actualFirstReturn_ae L x hx] with ω hw hs
    obtain ⟨n,hn⟩ := (actualFirstReturn_isSome_iff _ _).mpr hw
    exact ⟨n,hn,by have h := hs.2; rw [hn] at h; exact h.2.1⟩
  · exact expectedShiftedVisitsBeforeReturn_eq_eventSum L.measure X T
      (measurableSet_before_actualFirstReturn x) (fun n => measurable_pi_apply n) y

theorem return_occupation_irreducible_power_bounds (K : E → E → ℝ≥0∞)
    (hr : ∀ x, ∑' y,K x y=1) (hi : ∀ x y, sourceKernelLeads K x y) (x y : E) :
    let v := canonicalReturnOccupationWeight K hr x
    v x=1 ∧ (∀ n m : ℕ, v x*countableKernelPower K n x y ≤ v y ∧
      v y*countableKernelPower K m y x ≤ v x) ∧
    (∃ n m : ℕ, 0<countableKernelPower K n x y ∧ 0<countableKernelPower K m y x) ∧
    0<v y ∧ v y<⊤ ∧
    (sourceStateRecurrent K hr x → chapterInvariantMeasure K (returnOccupationMeasure K hr x) ∧
      (returnOccupationMeasure K hr x) {y}=v y) := by
  intro v
  let L := canonicalSourceLawFrom K hr x
  have hx : L.initialLaw x = 1 := canonicalSourceLawFrom_initial_self K hr x
  have h := subinvariantWeight_mul_kernelPower_le K v (sourceChain_meanVisits_subinvariant L x hx)
  obtain ⟨n,_,hn⟩ := hi x y
  obtain ⟨m,_,hm⟩ := hi y x
  have hc := (return_occupation_mass_and_invariance K hr x).2.2.2 hi
  exact ⟨sourceChain_meanVisits_self L x hx,fun n m => ⟨h n x y,h m y x⟩,⟨n,m,hn,hm⟩,
    (hc.1 y).1,(hc.1 y).2,fun hrec => ⟨(hc.2 hrec).1,(hc.2 hrec).2 y⟩⟩
end ProSto.Markov
