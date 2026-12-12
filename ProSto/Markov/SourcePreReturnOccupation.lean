import ProSto.Markov.SourceClosedSetAbsorbingState
import ProSto.Markov.SourceInvariantMeasureEquilibrium
import ProSto.Markov.InvariantOccupationRepresentation
import ProSto.Markov.SourceCommunicationRecurrence

/-! Actual pre-return occupation and its support in a general countable
chain. French Markov chapter lines 1720–1730, including the archived intro. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

theorem absorbing_iff_dirac_invariant (K : E → E → ℝ≥0∞) (hr : ∀ x, ∑' y, K x y=1) (x : E) :
    sourceKernelClassClosed K hr {x} ↔ chapterInvariantMeasure K (Measure.dirac x) := by
  let μ := Measure.dirac x
  have atom (i : E) : μ {i} = if i=x then 1 else 0 := by
    by_cases hi : i=x <;> simp [μ,Measure.dirac_apply,hi,Ne.symm]
  have col (i : E) : (∑' z, K z i*μ {z})=K x i := by
    simp_rw [atom,mul_ite,mul_one,mul_zero]; simp
  constructor
  · intro hc
    refine ⟨NeZero.ne μ,fun _ => measure_ne_top _ _,fun i => ?_⟩
    change (∑' z, K z i*μ {z})=μ {i}
    rw [col,atom]; split_ifs with hi
    · rw [hi]; exact (absorbingState_iff_diagonal_one K hr x).mp hc
    · exact (closedSet_iff_no_exit_edge K hr {x}).mp hc x rfl i hi
  · intro h; apply (absorbingState_iff_diagonal_one K hr x).mpr
    simpa [atom] using (col x).symm.trans (h.2.2 x)

open Classical in
/-- An actual point-start occupation expectation, also for infinite first
return: every finite observation before the return is included. -/
theorem pre_return_occupation_expectation (K : E → E → ℝ≥0∞) (hr : ∀ x, ∑' y, K x y=1)
    (x y : E) :
    canonicalReturnOccupationWeight K hr x y =
      ∫⁻ ω, ∑' n : ℕ, (if beforeReturnTime (actualFirstReturn x) n ω ∧ ω n=y then (1:ℝ≥0∞) else 0)
        ∂(canonicalSourceLawFrom K hr x).measure := by
  classical
  unfold canonicalReturnOccupationWeight meanVisitsBeforeReturn visitsBeforeReturn
  apply lintegral_congr; intro ω; apply tsum_congr; intro n
  by_cases h : beforeReturnTime (actualFirstReturn x) n ω ∧ ω n=y <;> simp [h]

theorem pre_return_occupation_support (K : E → E → ℝ≥0∞) (hr : ∀ x, ∑' y, K x y=1)
    (x : E) :
    canonicalReturnOccupationWeight K hr x x = 1 ∧
    (∀ y, 0<canonicalReturnOccupationWeight K hr x y ↔ x=y ∨ sourceKernelLeads K x y) ∧
    (sourceKernelClassClosed K hr {x} → ∀ y, canonicalReturnOccupationWeight K hr x y =
      (Measure.dirac x : Measure E) {y}) := by
  let L := canonicalSourceLawFrom K hr x
  let v := canonicalReturnOccupationWeight K hr x
  have hx : L.initialLaw x = 1 := canonicalSourceLawFrom_initial_self K hr x
  have hself : v x=1 := sourceChain_meanVisits_self L x hx
  have hs (y : E) : 0<v y ↔ x=y ∨ sourceKernelLeads K x y := by
    constructor
    · intro hy; by_contra! h
      have hz (n : ℕ) : actualReturnKilledMarginal K hr x n y=0 := by
        cases n with
        | zero => simp [actualReturnKilledMarginal_zero,Ne.symm h.1]
        | succ n =>
          have he : countableKernelPower K (n+1) x y=0 := by
            by_contra hne; exact h.2 ⟨n+1,by omega,pos_iff_ne_zero.mpr hne⟩
          refine measure_mono_null (t := {ω : ℕ → E | ω (n+1)=y}) (fun _ hw => hw.2) ?_
          simpa only [canonicalSourceLawFrom_marginal] using he
      change 0 < meanVisitsBeforeReturn (canonicalSourceLawFrom K hr x).measure (fun n ω => ω n) (actualFirstReturn x) y at hy
      rw [meanVisits_eq_tsum_actualReturnKilledMarginal] at hy
      simp only [hz,tsum_zero] at hy
      exact lt_irrefl _ hy
    · rintro (rfl|⟨n,_,hn⟩)
      · rw [hself]; exact zero_lt_one
      · have hp := subinvariantWeight_mul_kernelPower_le K v
          (sourceChain_meanVisits_subinvariant L x hx) n x y
        rw [hself,one_mul] at hp
        exact hn.trans_le hp
  refine ⟨hself,hs,?_⟩
  intro hc y
  have hi := (absorbing_iff_dirac_invariant K hr x).mp hc
  have h1 : (Measure.dirac x : Measure E) {x}=1 := by simp
  have hup := canonicalReturnOccupation_le_normalized_invariant K hr x
    (fun z => (Measure.dirac x : Measure E) {z}) hi.2.2 h1 y
  by_cases hy : x=y
  · subst y; simpa using hself
  · have hz : (Measure.dirac x : Measure E) {y}=0 := by simp [Measure.dirac_apply,hy]
    rw [hz] at hup ⊢; exact nonpos_iff_eq_zero.mp hup

end ProSto.Markov
