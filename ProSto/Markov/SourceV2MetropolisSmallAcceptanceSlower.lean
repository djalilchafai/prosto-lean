import ProSto.Markov.MetropolisDetailedBalance
import ProSto.Markov.KernelIteratesAndPaths
import ProSto.Appendices.TotalVariationSetSupremum

/-!
# Small Metropolis–Hastings acceptance can slow convergence to equilibrium

Source: `ch-markov.tex`, corrected source v2, lines 3327–3330:
"À l'opposé, si `α` prend de petites valeurs, alors le taux de rejet peut
devenir important, et la vitesse de convergence à l'équilibre de la chaîne de
noyau `P` [peut] diminuer."

The v2 claim is modal ("peut"): it asserts a possibility, not an implication
(the implication is refuted by `acceptance_size_does_not_determine_mixing`).
We formalize it by an explicit witness family on `Fin 2`.

* Target law `μ = (1/3, 2/3)` (`mhSlowTarget`), fixed.
* Proposal `R_a(0,·) = (1-a, a)`, `R_a(1,·) = (1, 0)` for `0 < a ≤ 2/3`
  (`mhSlowProposal a`), a stochastic matrix with symmetric off-diagonal support.
* The course's Metropolis–Hastings kernel `P_a = mhHastingsEntry μ R_a`, with
  the course's acceptance `mhAcceptance`: `α(0,1) = 1`, `α(1,0) = a/2`; thus
  the minimal acceptance is `a/2`, and the rejection rate from state `1`
  (given the proposal `0`) is `P_a(1,1) = 1 - a/2`.

Notion of "vitesse de convergence à l'équilibre": the exact total-variation
distance of the chapter (`DVT`, the source's set-supremum formula
`setSupTotalVariation`, lines 2668–2671) between the law at time `n` of the
chain started at `x`, i.e. the row `δ_x P_aⁿ = realKernelPower P_a n x`, and the
equilibrium `μ`. We compute it in closed form:
`DVT(δ_x P_aⁿ, μ) = (1 - μ(x)) · (1 - 3a/2)ⁿ` for all `n` and `x`.
Hence when the acceptance `a/2` is smaller, the geometric rate `1 - 3a/2` is
strictly larger, and the distance to equilibrium is strictly larger at every
time `n ≥ 1` from every starting state: the convergence is strictly slower.
As `a → 0` the acceptance tends to `0` and the rate tends to `1`.
-/

noncomputable section
namespace ProSto.Markov
open ProSto.Appendices

/-- The fixed target law `μ = (1/3, 2/3)` on `Fin 2`. -/
def mhSlowTarget : Fin 2 → ℝ := ![1/3, 2/3]

/-- The proposal `R_a(0,·) = (1-a, a)`, `R_a(1,·) = (1, 0)`. -/
def mhSlowProposal (a : ℝ) : Fin 2 → Fin 2 → ℝ := ![![1 - a, a], ![1, 0]]

/-- The geometric rate `1 - 3a/2` of the Metropolis–Hastings chain for `R_a`. -/
def mhSlowRate (a : ℝ) : ℝ := 1 - 3 * a / 2

private theorem t0 : mhSlowTarget 0 = 1/3 := by simp [mhSlowTarget]
private theorem t1 : mhSlowTarget 1 = 2/3 := by simp [mhSlowTarget]
private theorem r00 (a : ℝ) : mhSlowProposal a 0 0 = 1 - a := by simp [mhSlowProposal]
private theorem r01 (a : ℝ) : mhSlowProposal a 0 1 = a := by simp [mhSlowProposal]
private theorem r10 (a : ℝ) : mhSlowProposal a 1 0 = 1 := by simp [mhSlowProposal]
private theorem r11 (a : ℝ) : mhSlowProposal a 1 1 = 0 := by simp [mhSlowProposal]

private theorem mhSlow_accept01 (a : ℝ) (ha : 0 < a) (ha' : a ≤ 2/3) :
    mhAcceptance (mhSlowTarget 0) (mhSlowTarget 1) (mhSlowProposal a 0 1)
      (mhSlowProposal a 1 0) = 1 := by
  rw [mhAcceptance, r01, r10, t0, t1, ite_eq_left ha]
  exact min_eq_left (by rw [le_div_iff₀ (by positivity)]; linarith)

private theorem mhSlow_accept10 (a : ℝ) (ha : 0 < a) (ha' : a ≤ 2/3) :
    mhAcceptance (mhSlowTarget 1) (mhSlowTarget 0) (mhSlowProposal a 1 0)
      (mhSlowProposal a 0 1) = a / 2 := by
  rw [mhAcceptance, r10, r01, t0, t1, ite_eq_left one_pos,
    show 1 / 3 * a / (2 / 3 * 1) = a / 2 by ring]
  exact min_eq_right (by linarith)

/-- The Metropolis–Hastings kernel of the witness, entry by entry. -/
theorem mhSlow_kernel_eq (a : ℝ) (ha : 0 < a) (ha' : a ≤ 2/3) :
    mhHastingsEntry mhSlowTarget (mhSlowProposal a) =
      ![![1 - a, a], ![a / 2, 1 - a / 2]] := by
  have h01 := mhSlow_accept01 a ha ha'
  have h10 := mhSlow_accept10 a ha ha'
  have n01 : (0 : Fin 2) ≠ 1 := by decide
  have off0 : ∑' z, mhOffDiagonalEntry mhSlowTarget (mhSlowProposal a) 0 z = a := by
    rw [tsum_fintype, Fin.sum_univ_two]
    unfold mhOffDiagonalEntry
    rw [ite_eq_left rfl, ite_eq_right n01, h01, r01]; ring
  have off1 : ∑' z, mhOffDiagonalEntry mhSlowTarget (mhSlowProposal a) 1 z = a / 2 := by
    rw [tsum_fintype, Fin.sum_univ_two]
    unfold mhOffDiagonalEntry
    rw [ite_eq_left rfl, ite_eq_right n01.symm, h10, r10]; ring
  have e00 : mhHastingsEntry mhSlowTarget (mhSlowProposal a) 0 0 = 1 - a := by
    rw [mhHastingsEntry, ite_eq_left rfl, off0]
  have e01 : mhHastingsEntry mhSlowTarget (mhSlowProposal a) 0 1 = a := by
    rw [mhHastingsEntry, ite_eq_right n01, h01, r01]; ring
  have e10 : mhHastingsEntry mhSlowTarget (mhSlowProposal a) 1 0 = a / 2 := by
    rw [mhHastingsEntry, ite_eq_right n01.symm, h10, r10]; ring
  have e11 : mhHastingsEntry mhSlowTarget (mhSlowProposal a) 1 1 = 1 - a / 2 := by
    rw [mhHastingsEntry, ite_eq_left rfl, off1]
  funext x y
  fin_cases x <;> fin_cases y
  · exact e00
  · exact e01
  · exact e10
  · exact e11

/-- Closed form of the iterates: `Pⁿ(x,y) = μ(y) + (δ_xy - μ(y)) λⁿ`. -/
theorem mhSlow_power_eq (a : ℝ) (ha : 0 < a) (ha' : a ≤ 2/3) (n : ℕ) (x y : Fin 2) :
    realKernelPower (mhHastingsEntry mhSlowTarget (mhSlowProposal a)) n x y =
      mhSlowTarget y + ((if x = y then 1 else 0) - mhSlowTarget y) * mhSlowRate a ^ n := by
  rw [mhSlow_kernel_eq a ha ha']
  induction n generalizing y with
  | zero => fin_cases x <;> fin_cases y <;> simp [realKernelPower]
  | succ n ih =>
    simp only [realKernelPower, realKernelComp, tsum_fintype, Fin.sum_univ_two]
    rw [ih 0, ih 1]
    fin_cases x <;> fin_cases y <;> simp [mhSlowTarget, mhSlowRate, pow_succ] <;> ring

/-- Exact total-variation distance to equilibrium (source set-supremum `DVT`). -/
theorem mhSlow_totalVariation_eq (a : ℝ) (ha : 0 < a) (ha' : a ≤ 2/3) (n : ℕ) (x : Fin 2) :
    setSupTotalVariation
        (realKernelPower (mhHastingsEntry mhSlowTarget (mhSlowProposal a)) n x)
        mhSlowTarget =
      (1 - mhSlowTarget x) * mhSlowRate a ^ n := by
  have hrow : HasSum (realKernelPower (mhHastingsEntry mhSlowTarget (mhSlowProposal a)) n x) 1 := by
    have := hasSum_fintype (realKernelPower (mhHastingsEntry mhSlowTarget (mhSlowProposal a)) n x)
    convert this using 1
    rw [Fin.sum_univ_two, mhSlow_power_eq a ha ha', mhSlow_power_eq a ha ha']
    fin_cases x <;> simp [mhSlowTarget] <;> ring
  have hμ : HasSum mhSlowTarget 1 := by
    convert hasSum_fintype mhSlowTarget using 1
    rw [Fin.sum_univ_two]; simp [mhSlowTarget]; norm_num
  have hrate : 0 ≤ mhSlowRate a ^ n := pow_nonneg (show 0 ≤ mhSlowRate a by unfold mhSlowRate; linarith) n
  rw [setSupTotalVariation_eq_countableTotalVariation _ _ hrow hμ, countableTotalVariation,
    tsum_fintype, Fin.sum_univ_two, mhSlow_power_eq a ha ha', mhSlow_power_eq a ha ha']
  fin_cases x <;> norm_num [mhSlowTarget, abs_mul, abs_of_nonneg hrate]

/-- **Corrected source v2, `ch-markov.tex` l. 3327–3330.** The witness is a genuine
Metropolis–Hastings construction (positive target law of mass one, stochastic
proposal with symmetric support, detailed balance of the resulting kernel), its
acceptances are `α(0,1) = 1`, `α(1,0) = a/2`, the rejection rate from `1` is
`1 - a/2`, and the total-variation distance to equilibrium at time `n` from `x` is
exactly `(1 - μ(x)) (1 - 3a/2)ⁿ`. -/
theorem metropolis_small_acceptance_rate (a : ℝ) (ha : 0 < a) (ha' : a ≤ 2/3) :
    (∀ x, 0 < mhSlowTarget x) ∧ (∑' x, mhSlowTarget x) = 1 ∧
    (∀ x y, 0 ≤ mhSlowProposal a x y) ∧ (∀ x, ∑' y, mhSlowProposal a x y = 1) ∧
    (∀ x y, mhSlowProposal a x y = 0 ↔ mhSlowProposal a y x = 0) ∧
    (∀ x y, mhSlowTarget x * mhHastingsEntry mhSlowTarget (mhSlowProposal a) x y =
      mhSlowTarget y * mhHastingsEntry mhSlowTarget (mhSlowProposal a) y x) ∧
    mhAcceptance (mhSlowTarget 0) (mhSlowTarget 1) (mhSlowProposal a 0 1)
      (mhSlowProposal a 1 0) = 1 ∧
    mhAcceptance (mhSlowTarget 1) (mhSlowTarget 0) (mhSlowProposal a 1 0)
      (mhSlowProposal a 0 1) = a / 2 ∧
    mhHastingsEntry mhSlowTarget (mhSlowProposal a) 1 1 = 1 - a / 2 ∧
    0 ≤ mhSlowRate a ∧ mhSlowRate a < 1 ∧
    ∀ n x, setSupTotalVariation
        (realKernelPower (mhHastingsEntry mhSlowTarget (mhSlowProposal a)) n x)
        mhSlowTarget = (1 - mhSlowTarget x) * mhSlowRate a ^ n := by
  have pos : ∀ x, 0 < mhSlowTarget x := by
    intro x; fin_cases x <;> simp [mhSlowTarget]
  have nn : ∀ x y, 0 ≤ mhSlowProposal a x y := by
    intro x y; fin_cases x <;> fin_cases y <;> simp [mhSlowProposal] <;> linarith
  have rows : ∀ x, ∑' y, mhSlowProposal a x y = 1 := by
    intro x; fin_cases x <;> simp [mhSlowProposal, tsum_fintype, Fin.sum_univ_two]
  have supp : ∀ x y, mhSlowProposal a x y = 0 ↔ mhSlowProposal a y x = 0 := by
    intro x y; fin_cases x <;> fin_cases y <;> simp [mhSlowProposal, ha.ne']
  refine ⟨pos, ?_, nn, rows, supp,
    metropolis_hastings_detailed_balance _ _ pos nn rows supp,
    mhSlow_accept01 a ha ha', mhSlow_accept10 a ha ha', ?_, ?_, ?_,
    mhSlow_totalVariation_eq a ha ha'⟩
  · simp [mhSlowTarget, tsum_fintype, Fin.sum_univ_two]; norm_num
  · rw [mhSlow_kernel_eq a ha ha']; simp
  · unfold mhSlowRate; linarith
  · unfold mhSlowRate; linarith

/-- **Corrected source v2, `ch-markov.tex` l. 3327–3330 (modal claim).** For the same
target law `μ`, if the Metropolis–Hastings acceptance `α(1,0) = a/2` of the proposal
`R_a` is strictly smaller than that `b/2` of `R_b`, then for every time `n ≥ 1` and every
starting state `x`, the total-variation distance to equilibrium of the chain of kernel
`P_a` is strictly larger than that of `P_b`: the convergence to equilibrium is strictly
slower (geometric rate `1 - 3a/2 > 1 - 3b/2`). -/
theorem metropolis_small_acceptance_can_slow_convergence (a b : ℝ) (ha : 0 < a)
    (hab : a < b) (hb : b ≤ 2/3) :
    mhAcceptance (mhSlowTarget 1) (mhSlowTarget 0) (mhSlowProposal a 1 0)
        (mhSlowProposal a 0 1) <
      mhAcceptance (mhSlowTarget 1) (mhSlowTarget 0) (mhSlowProposal b 1 0)
        (mhSlowProposal b 0 1) ∧
    mhSlowRate b < mhSlowRate a ∧
    ∀ n, 1 ≤ n → ∀ x,
      setSupTotalVariation
          (realKernelPower (mhHastingsEntry mhSlowTarget (mhSlowProposal b)) n x)
          mhSlowTarget <
        setSupTotalVariation
          (realKernelPower (mhHastingsEntry mhSlowTarget (mhSlowProposal a)) n x)
          mhSlowTarget := by
  have ha' : a ≤ 2/3 := by linarith
  have hb0 : 0 < b := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [mhSlow_accept10 a ha ha', mhSlow_accept10 b hb0 hb]; linarith
  · unfold mhSlowRate; linarith
  · intro n hn x
    rw [mhSlow_totalVariation_eq a ha ha', mhSlow_totalVariation_eq b hb0 hb]
    have hx : 0 < 1 - mhSlowTarget x := by fin_cases x <;> simp [mhSlowTarget] <;> norm_num
    apply mul_lt_mul_of_pos_left _ hx
    exact pow_lt_pow_left₀ (by unfold mhSlowRate; linarith)
      (by unfold mhSlowRate; linarith) (by omega)

end ProSto.Markov
