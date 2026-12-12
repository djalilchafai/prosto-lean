import ProSto.Markov.SourceFiniteSkeletonClassification
import ProSto.Markov.SourceFiniteStateCoordinates
import ProSto.Markov.FiniteRecurrenceInvarianceFullSourceTheorem
import ProSto.Markov.SourceFiniteInvariantTransientStates
import ProSto.Markov.SourceClosedClassReductions

/-! The entire real left invariant eigenspace of the class restriction is
spanned by its invariant probability, including signed invariant vectors. -/
open MeasureTheory Set Matrix
open scoped ENNReal Matrix Classical
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Fintype E] [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E]

private theorem finite_left_invariant_line [Nonempty E] (K : E → E → ℝ≥0∞)
    (hr : ∀ x, ∑' y, K x y = 1) (ir : ∀ x y, ∃ n : ℕ, 0<n ∧ 0<countableKernelPower K n x y)
    (π : E → ℝ≥0∞) (inv : InvariantENNWeight K π) (prob : ∑' x, π x = 1) :
    let A : Matrix E E ℝ := fun x y => (K x y).toReal
    LinearMap.ker ((A.transpose - 1).toLin') = Submodule.span ℝ {fun x => (π x).toReal} := by
  intro A
  let p := fun x => (π x).toReal
  have kfin x y := ne_top_of_tsum_ne_top ((hr x).trans_ne ENNReal.one_ne_top) y
  have pfin x := ne_top_of_tsum_ne_top (prob.trans_ne ENNReal.one_ne_top) x
  have ppos x := ENNReal.toReal_pos (invariantENNWeight_pos_of_irreducible K π inv
    (probabilityENNWeight_finite_nonzero π prob).2 ir x).ne' (pfin x)
  have pinv : A.transpose *ᵥ p = p := by
    funext x
    have h := congrArg ENNReal.toReal (inv x)
    simp only [tsum_fintype,ENNReal.toReal_sum (fun y _ => ENNReal.mul_ne_top (kfin y x) (pfin y)),
      ENNReal.toReal_mul] at h
    exact h
  have ker (v : E → ℝ) : v ∈ LinearMap.ker ((A.transpose-1).toLin') ↔ A.transpose *ᵥ v = v := by
    simp [LinearMap.mem_ker,Matrix.mulVecLin_apply,sub_eq_zero,Matrix.mulVec_transpose]
  apply le_antisymm
  · intro v hv
    obtain ⟨u,_,hu⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun x => v x / p x)
    let M := v u / p u
    let w := M • p - v
    have wn x : 0 ≤ w x := by
      have upper : v x / p x ≤ M := (Finset.le_sup' (fun y => v y / p y) (Finset.mem_univ x)).trans_eq hu
      exact sub_nonneg.mpr ((div_le_iff₀ (ppos x)).mp upper)
    have wz : w u = 0 := by change (v u / p u) * p u - v u = 0;exact sub_eq_zero.mpr (div_mul_cancel₀ _ (ne_of_gt (ppos u)))
    have wi : A.transpose *ᵥ w = w := by
      simp only [w,Matrix.mulVec_sub,Matrix.mulVec_smul,pinv,(ker v).mp hv]
    have iw : InvariantENNWeight K (fun x => ENNReal.ofReal (w x)) := by
      intro x
      rw [tsum_fintype]
      have hh := congrArg ENNReal.ofReal (congrFun wi x)
      change ENNReal.ofReal (∑ y, (K y x).toReal * w y) = _ at hh
      rw [ENNReal.ofReal_sum_of_nonneg (fun y _ => mul_nonneg ENNReal.toReal_nonneg (wn y))] at hh
      simpa only [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (kfin _ _)] using hh
    have zero x : w x = 0 := by
      by_contra nz
      have pos := invariantENNWeight_pos_of_irreducible K _ iw
        ⟨x,ENNReal.ofReal_pos.mpr (lt_of_le_of_ne (wn x) (Ne.symm nz))⟩ ir u
      simpa [wz] using pos
    apply Submodule.mem_span_singleton.mpr
    exact ⟨M,funext (fun x => sub_eq_zero.mp (zero x))⟩
  · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ((ker p).mpr pinv))

theorem finite_closed_class_invariant_eigenspace (K : E → E → ℝ≥0∞) (hr : ∀ z, ∑' y, K z y=1)
    (x : E) (hx : sourceStateRecurrent K hr x) :
    let C := sourceCommunicationClass K x
    let Q := sourceRestrictedKernel K C
    let A : Matrix C C ℝ := fun u v => (Q u v).toReal
    let p := fun u : C => (sourceRecurrentClassProbability K hr x hx u).toReal
    LinearMap.ker ((A.transpose-1).toLin') = Submodule.span ℝ {p} := by
  intro C Q A p
  let : Nonempty C := ⟨⟨x,sourceCommunicationClass_self K x⟩⟩
  let μ := sourceRecurrentClassProbability K hr x hx
  have data := sourceRecurrentClassProbability_properties K hr x hx
  have sum : (∑' u : C, μ u) = 1 := by
    rw [tsum_subtype_eq_of_support_subset, data.2.1]
    intro y hy
    by_contra hn
    exact hy (data.2.2 y hn)
  exact finite_left_invariant_line Q (sourceRecurrentClass_restricted_row_sum K hr x hx)
    (sourceRecurrentClass_restricted_irreducible K hr x hx) _
    (sourceClassWeight_restrict_invariant K C μ data.1 data.2.2) sum

theorem finite_class_measure_transient_zero (K : E → E → ℝ≥0∞) (hr : ∀ x, ∑' y, K x y=1)
    (μ : Measure E) (inv : chapterInvariantMeasure K μ) :
    μ univ < ⊤ ∧ μ {y | sourceStateTransient K hr y}=0 := by
  have finite := (finite_state_measure_and_tests μ inv.1 inv.2.1).1
  let : IsFiniteMeasure μ := ⟨finite⟩
  exact ⟨finite,(finite_invariant_measure_transient_targets K hr μ inv.2.2).2⟩

theorem finite_closed_class_restriction_recurrent (K : E → E → ℝ≥0∞) (hr : ∀ x, ∑' y, K x y=1) :
    ∀ (C : Set E), C ∈ sourceIrreducibleClasses K → sourceKernelClassClosed K hr C →
        ∃ hrow : ∀ u, ∑' v, sourceRestrictedKernel K C u v=1,
          SourceCycleIrreducible (sourceRestrictedKernel K C) ∧ CanonicalKernelRecurrent (sourceRestrictedKernel K C) hrow := by
  rintro C ⟨x,rfl⟩ hc
  have hx := (finite_state_recurrent_iff_class_closed K hr x).mpr hc
  have hC := (source_recurrenceClass_criterion_and_closed K hr _).1.mpr ⟨x,hx,rfl⟩
  obtain ⟨row,hirr,hrec,_⟩ := recurrence_class_reduces_to_case_one K hr _ hC
  exact ⟨row,hirr,hrec⟩

end ProSto.Markov
