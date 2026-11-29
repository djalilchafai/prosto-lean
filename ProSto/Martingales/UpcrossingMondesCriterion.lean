import ProSto.Martingales.UpcrossingConvergentCountFinite
import ProSto.Martingales.UpcrossingRationalThresholds
import ProSto.Martingales.UpcrossingLiminfVisits
import ProSto.Martingales.UpcrossingChainCountBridge

/-!
# The source criterion for convergence by upcrossings

Source: ch-martingales.tex, lemma mondes, lines 2099–2120. The source says
that a real sequence converges in Rbar iff for every rational a<b its
recursive upcrossing count N∞([a,b]) is finite. Here N∞ is exactly the
ENNReal sum over completed source times T_k, with Lean index k=0 corresponding
to the source k=1 (T_{k+1}). The proof composes the separately formalized
source steps: convergence gives finite N∞; nonconvergence gives rational
thresholds between liminf and limsup, infinitely many strict visits, and
arbitrarily long chains, hence N∞=∞.
-/

open Filter
open scoped Topology ENNReal

namespace ProSto.Martingales

/-- The exact source criterion mondes: convergence in the extended real line
is equivalent to finiteness of the source's recursive crossing count for
every rational interval. -/
theorem mondes_upcrossing_criterion
    (x : ℕ → ℝ) :
    (∃ l : EReal, Tendsto (fun n => (x n : EReal)) atTop (𝓝 l)) ↔
      ∀ a b : ℚ, a < b →
        sourceUpcrossingCount x (a : ℝ) (b : ℝ) < ⊤ := by
  constructor
  · rintro ⟨l, hlim⟩ a b hab
    have habReal : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
    exact sourceUpcrossingCount_lt_top_of_tendsto x habReal hlim
  · intro hfinite
    by_contra hnonconv
    obtain ⟨a, b, hlow, hab, hhigh⟩ :=
      exists_rational_thresholds_between_liminf_limsup x hnonconv
    have habReal : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
    have hallChains :=
      arbitrarily_many_source_upcrossing_chains_of_liminf_lt_limsup
        x habReal (by simpa using hlow) (by simpa using hhigh)
    have hchains :
        ∀ n, HasUpcrossingChain x (a : ℝ) (b : ℝ) (n + 1) 0 := by
      intro n
      exact hallChains (n + 1) 0
    have htop :
        sourceUpcrossingCount x (a : ℝ) (b : ℝ) = ⊤ :=
      (sourceUpcrossingCount_eq_top_iff_arbitrarily_many_chains
        x habReal).2 hchains
    have habRat : a < b := by exact_mod_cast hab
    have hfiniteAB := hfinite a b habRat
    rw [htop] at hfiniteAB
    exact (lt_irrefl ⊤ hfiniteAB)

end ProSto.Martingales
