import ProSto.Poisson.CtmcCanonicalHoldingExitLaw

/-! The holding duration is the actual block sum of the source global-step
array. No independent surrogate wait sequence is substituted for the process. -/
open MeasureTheory ProbabilityTheory Set Classical
open scoped ENNReal
set_option autoImplicit false
noncomputable section
namespace ProSto.Poisson

theorem sourceCtmcArrival_add (w : ℕ → ℝ) (u m : ℕ) :
    sourcePoissonArrival w (u+m) = sourcePoissonArrival w u +
      sourcePoissonArrival (fun i => w (u+i)) m := by
  unfold sourcePoissonArrival
  exact Finset.sum_range_add w u m

theorem sourceCtmc_actual_run_sum {E : Type*} (z : ℕ → E) (a : E × ℕ → ℝ)
    (n u v : ℕ) (hu : sourceCtmcEmbeddedIndex z n = (u : WithTop ℕ))
    (hv : sourceCtmcEmbeddedIndex z (n+1) = (v : WithTop ℕ)) :
    sourcePoissonArrival (fun k => a (z k,k)) v - sourcePoissonArrival (fun k => a (z k,k)) u =
      sourcePoissonArrival (fun i => a (z u,u+i)) (v-u) := by
  have huv := (sourceCtmcEmbeddedIndex_strict_of_finite_next z n u v hu hv).le
  have hadd := sourceCtmcArrival_add (fun k => a (z k,k)) u (v-u)
  rw [Nat.add_sub_of_le huv] at hadd
  rw [hadd,add_sub_cancel_left]
  unfold sourcePoissonArrival
  apply Finset.sum_congr rfl
  intro i hi
  have hiz : z (u+i) = z u := sourceCtmcEmbeddedIndex_constant_before_next z n u (u+i) hu
    (by omega) (by rw [hv]; exact_mod_cast (show u+i < v by have := Finset.mem_range.mp hi; omega))
  change a (z (u+i),u+i) = a (z u,u+i)
  rw [hiz]

theorem sourceCtmc_actual_run_count {E : Type*} (z : ℕ → E) (n u : ℕ)
    (hu : sourceCtmcEmbeddedIndex z n = (u : WithTop ℕ))
    (he : sourceCtmcFirstExitIndex (fun i => z (u+i)) ≠ ⊤) :
    sourceCtmcEmbeddedIndex z (n+1) =
      ((u + sourceCtmcFirstExitCount (fun i => z (u+i)) : ℕ) : WithTop ℕ) := by
  rw [sourceCtmcEmbeddedIndex_next z n u hu]
  cases hx : sourceCtmcFirstExitIndex (fun i => z (u+i)) with
  | top => exact (he hx).elim
  | coe m =>
    unfold sourceCtmcFirstExitCount
    rw [hx]
    rfl

end ProSto.Poisson
