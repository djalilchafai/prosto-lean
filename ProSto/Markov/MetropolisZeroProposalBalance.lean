import Mathlib

/-!
# Zero-proposal case of Metropolis detailed balance

Source: `ch-markov.tex`, proof of theorem `mhP`, item (ii), lines 3243–3252.
The source treats the case `R(x,y) > 0` in the displayed minimum identity. This
module formalizes the other off-diagonal case: when `R(x,y) = 0`, the
proposal-support symmetry forces `R(y,x) = 0`; the acceptance probabilities
are both zero and both flows vanish. It does not treat the diagonal case or
derive invariance from detailed balance.
-/

namespace ProSto.Markov

/-- Acceptance probability from `x` to `y`, using the piecewise definition in
`ch-markov.tex:3203–3207`. -/
noncomputable def mhAcceptance (mass_x mass_y proposal_xy proposal_yx : ℝ) : ℝ :=
  if 0 < proposal_xy then
    min 1 (mass_y * proposal_yx / (mass_x * proposal_xy))
  else 0

/-- If the proposal from `x` to `y` vanishes, symmetry of proposal support
makes the reverse proposal vanish too. The piecewise acceptance rule then
gives zero flow in both directions, the remaining off-diagonal case in
`ch-markov.tex:3243–3252`. -/
theorem metropolis_zero_proposal_flow_balance
    (mass_x mass_y proposal_xy proposal_yx : ℝ)
    (_mass_x_positive : 0 < mass_x) (_mass_y_positive : 0 < mass_y)
    (_proposal_xy_nonnegative : 0 ≤ proposal_xy)
    (_proposal_yx_nonnegative : 0 ≤ proposal_yx)
    (proposal_support_symmetric : proposal_xy = 0 ↔ proposal_yx = 0)
    (proposal_xy_zero : proposal_xy = 0) :
    mass_x * (proposal_xy * mhAcceptance mass_x mass_y proposal_xy proposal_yx) =
      mass_y * (proposal_yx * mhAcceptance mass_y mass_x proposal_yx proposal_xy) := by
  have proposal_yx_zero : proposal_yx = 0 := proposal_support_symmetric.mp proposal_xy_zero
  simp [mhAcceptance, proposal_xy_zero, proposal_yx_zero]

end ProSto.Markov
