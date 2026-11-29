import ProSto.Poisson.CtmcSourceWaitingArray
import ProSto.Poisson.SourcePoissonCountingMap

/-! An infinite actual clock gives the unique source interval at every
nonnegative time, hence the continuous-time state is defined there. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace ProSto.Poisson

theorem sourceCtmc_arrivals_unbounded {Ω S : Type*}
    (Z : ℕ → Ω → S) (A : S × ℕ → Ω → ℝ) (ω : Ω)
    (hp : ∀ k, 0 < sourceCtmcWait Z A k ω)
    (ht : nonExplosionTotalTime (sourceCtmcHolding Z A) ω = ∞) :
    ∀ x : ℝ, ∃ n, x < sourcePoissonArrival (fun k => sourceCtmcWait Z A k ω) n := by
  intro x
  by_contra h
  push Not at h
  have hb : nonExplosionTotalTime (sourceCtmcHolding Z A) ω ≤ ENNReal.ofReal x := by
    unfold nonExplosionTotalTime
    apply iSup_le
    intro n
    change (∑ k ∈ Finset.range (n+1), ENNReal.ofReal (sourceCtmcWait Z A k ω)) ≤ _
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => (hp k).le)]
    exact ENNReal.ofReal_le_ofReal (h (n+1))
  rw [ht] at hb
  exact ENNReal.ofReal_ne_top (top_le_iff.mp hb)

def sourceCtmcState {Ω S : Type*} (Z : ℕ → Ω → S) (A : S × ℕ → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : S :=
  Z (sourcePoissonCount (fun k => sourceCtmcWait Z A k ω) t) ω

theorem sourceCtmc_all_times_clock {Ω S : Type*}
    (Z : ℕ → Ω → S) (A : S × ℕ → Ω → ℝ) (ω : Ω)
    (hp : ∀ k, 0 < sourceCtmcWait Z A k ω)
    (ht : nonExplosionTotalTime (sourceCtmcHolding Z A) ω = ∞) :
    ∀ t : ℝ≥0, ∃! n : ℕ,
      sourcePoissonArrival (fun k => sourceCtmcWait Z A k ω) n ≤ t ∧
      (t : ℝ) < sourcePoissonArrival (fun k => sourceCtmcWait Z A k ω) (n+1) := by
  intro t
  have he := sourcePoissonCount_eq_iff_bracket (fun k => sourceCtmcWait Z A k ω)
    t t.prop hp (sourceCtmc_arrivals_unbounded Z A ω hp ht)
  exact ⟨_, (he _).mp rfl, fun n hn => ((he n).mpr hn).symm⟩

end ProSto.Poisson
