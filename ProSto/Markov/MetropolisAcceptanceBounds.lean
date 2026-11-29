import Mathlib

/-!
# Bounds on the Metropolis–Hastings acceptance and off-diagonal transition

Source: `ch-markov.tex`, definition preceding theorem `mhP` and its proof,
item (i), lines 3203–3214 and 3239–3242. The course assumes that `μ` charges
every state and that the proposal is a transition kernel, so the masses and
proposal probabilities are nonnegative and `μ(x)>0`. This module formalizes
the exact threshold argument: the acceptance is zero when the forward
proposal is zero, and otherwise is the minimum of one and the reverse-flow
ratio. It proves only the off-diagonal inequalities; it does not establish
that the diagonal completes a stochastic kernel or that row sums are one.
-/

namespace ProSto.Markov

/-- Acceptance probability from the course's piecewise definition. -/
noncomputable def metropolisAcceptance (massX massY proposalXY proposalYX : ℝ) : ℝ :=
  if 0 < proposalXY then
    min 1 (massY * proposalYX / (massX * proposalXY))
  else 0

/-- The off-diagonal Metropolis–Hastings transition `R(x,y) α(x,y)`. -/
noncomputable def metropolisOffDiagonal (massX massY proposalXY proposalYX : ℝ) : ℝ :=
  proposalXY * metropolisAcceptance massX massY proposalXY proposalYX

/-- For nonnegative masses/proposal probabilities and positive target mass,
the source's acceptance rule lies in `[0,1]`. -/
theorem metropolisAcceptance_bounds
    (massX massY proposalXY proposalYX : ℝ)
    (hMassX : 0 < massX) (hMassY : 0 ≤ massY)
    (hProposalXY : 0 ≤ proposalXY) (hProposalYX : 0 ≤ proposalYX) :
    0 ≤ metropolisAcceptance massX massY proposalXY proposalYX ∧
      metropolisAcceptance massX massY proposalXY proposalYX ≤ 1 := by
  by_cases hxy : 0 < proposalXY
  · simp only [metropolisAcceptance, hxy]
    have hden : 0 < massX * proposalXY := mul_pos hMassX hxy
    have hnum : 0 ≤ massY * proposalYX := mul_nonneg hMassY hProposalYX
    have hratio : 0 ≤ massY * proposalYX / (massX * proposalXY) :=
      div_nonneg hnum hden.le
    constructor
    · exact le_min (by norm_num) hratio
    · exact min_le_left _ _
  · simp only [metropolisAcceptance, hxy]
    have hxy0 : proposalXY = 0 := by
      apply le_antisymm _ hProposalXY
      exact le_of_not_gt hxy
    simp

/-- The off-diagonal transition is nonnegative and bounded by the proposal
probability, as used in item (i) of the course proof. -/
theorem metropolisOffDiagonal_bounds
    (massX massY proposalXY proposalYX : ℝ)
    (hMassX : 0 < massX) (hMassY : 0 ≤ massY)
    (hProposalXY : 0 ≤ proposalXY) (hProposalYX : 0 ≤ proposalYX) :
    0 ≤ metropolisOffDiagonal massX massY proposalXY proposalYX ∧
      metropolisOffDiagonal massX massY proposalXY proposalYX ≤ proposalXY := by
  obtain ⟨hα0, hα1⟩ := metropolisAcceptance_bounds massX massY proposalXY
    proposalYX hMassX hMassY hProposalXY hProposalYX
  unfold metropolisOffDiagonal
  exact ⟨mul_nonneg hProposalXY hα0,
    mul_le_of_le_one_right hProposalXY hα1⟩

end ProSto.Markov
