import ProSto.Markov.SourceReturnOccupationMassBalance
import ProSto.Markov.SourceGreenGeneratorInverse
import ProSto.Markov.SourcePreReturnOccupation

/-! The transient footnote in the pre-return occupation proof, French
lines 1764–1771. No nonreturn hypothesis is needed for off-diagonal balance. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

theorem pre_return_occupation_offdiagonal_flow (K : E → E → ℝ≥0∞) (hr : ∀ x, ∑' y, K x y=1)
    (x y : E) (hxy : y ≠ x) :
    (∑' z, K z y*canonicalReturnOccupationWeight K hr x z) = canonicalReturnOccupationWeight K hr x y := by
  let u := actualReturnKilledMarginal K hr x
  have eqv (z : E) : canonicalReturnOccupationWeight K hr x z = ∑' n, u n z :=
    meanVisits_eq_tsum_actualReturnKilledMarginal K hr x z
  have step (n : ℕ) : u (n+1) y=∑' z,K z y*u n z := by
    simpa [u,hxy] using actualReturnKilledMarginal_succ K hr x n y
  calc
    _ = ∑' z, ∑' n, K z y*u n z := by simp_rw [eqv,ENNReal.tsum_mul_left]
    _ = ∑' n, u (n+1) y := by rw [tsum_comm]; simp_rw [step]
    _ = ∑' n,u n y := by
      rw [tsum_eq_zero_add' CompleteLattice.summable (f := fun n => u n y)]
      simp [u,actualReturnKilledMarginal_zero,hxy]
    _ = _ := (eqv y).symm

theorem transient_full_green_occupation_flow (K : E → E → ℝ≥0∞) (hr : ∀ x, ∑' y, K x y=1)
    (ht : ∀ x, sourceStateTransient K hr x) (x : E) :
    let L := canonicalSourceLawFrom K hr x
    (∀ y, kernelGreenPotential K x y < ⊤ ∧
      kernelGreenPotential K x y = ∑' n, countableKernelPower K n x y ∧
      kernelGreenPotential K x y = pathGreenPotential L.measure y ∧
      HasSum (fun z => (kernelGreenPotential K x z).toReal*(K z y).toReal)
        ((kernelGreenPotential K x y).toReal-(if x=y then 1 else 0))) ∧
    (L.measure {ω | actualFirstReturn x ω=none}=1 →
      ∀ y, kernelGreenPotential K x y=canonicalReturnOccupationWeight K hr x y) := by
  intro L
  have path (y : E) : pathGreenPotential L.measure y=kernelGreenPotential K x y :=
    pathGreenPotential_eq_kernelGreenPotential K _ (canonicalSourceLawFrom_marginal K hr) x y
  refine ⟨fun y => ?_,?_⟩
  · have g := transientGreen_generator_inverse K hr ht x y
    exact ⟨lt_top_iff_ne_top.mpr g.1,rfl,(path y).symm,g.2.2.1⟩
  intro hn y
  let := L.probability
  have hmeas : MeasurableSet {ω : ℕ → E | actualFirstReturn x ω=none} := by
    have he : {ω : ℕ → E | actualFirstReturn x ω=none} =
        ⋂ n : ℕ, {ω | ω (n+1) ≠ x} := by
      ext ω; simp only [mem_ofPred_eq,mem_iInter]
      classical
      unfold actualFirstReturn
      split_ifs with hh
      · obtain ⟨n,hn,hx⟩ := hh
        simp only [reduceCtorEq,false_iff,not_forall,not_not]
        exact ⟨n-1,by simpa [Nat.sub_add_cancel (by omega : 1≤n)] using hx⟩
      · simp only [true_iff]; exact fun n hx => hh ⟨n+1,by omega,hx⟩
    rw [he]; exact MeasurableSet.iInter fun n =>
      ((measurableSet_singleton x).preimage (measurable_pi_apply (n+1))).compl
  have ha : ∀ᵐ ω ∂L.measure, actualFirstReturn x ω=none :=
    ae_iff.mpr ((prob_compl_eq_zero_iff hmeas).mpr hn)
  rw [←path]
  unfold pathGreenPotential canonicalReturnOccupationWeight meanVisitsBeforeReturn
  apply lintegral_congr_ae
  filter_upwards [ha] with ω hω
  unfold visitsBeforeReturn
  apply tsum_congr; intro n
  simp [beforeReturnTime,hω]
end ProSto.Markov
