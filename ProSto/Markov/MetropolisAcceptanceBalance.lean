import Mathlib

/-!
# Metropolis–Hastings detailed-balance calculation

Source: `ch-markov.tex`, proof of theorem `mhP`, item (ii), lines 3243–3252.
For an off-diagonal transition with positive proposal probability, the course
substitutes the acceptance probability into `μ(x) P(x,y)` and simplifies it to
`min (μ(x) R(x,y)) (μ(y) R(y,x))`. This module proves exactly that local
calculation; it does not establish detailed balance in the zero-proposal or
diagonal cases, nor the whole Metropolis–Hastings theorem.
-/

namespace ProSto.Markov

private theorem mass_mul_min_one_div
    (a b : ℝ) (ha : 0 < a) :
    a * min 1 (b / a) = min a b := by
  by_cases hab : a ≤ b
  · have h_ratio : 1 ≤ b / a := (one_le_div ha).2 hab
    rw [min_eq_left h_ratio, min_eq_left hab]
    ring
  · have hba : b ≤ a := le_of_not_ge hab
    have h_ratio : b / a ≤ 1 := (div_le_one ha).2 hba
    rw [min_eq_right h_ratio, min_eq_right hba]
    exact mul_div_cancel₀ b ha.ne'

/-- The off-diagonal Metropolis–Hastings flow equals the minimum of the two
opposing proposal flows, as calculated in `ch-markov.tex:3247–3251`. -/
theorem metropolis_off_diagonal_flow
    (mass_x mass_y proposal_xy proposal_yx : ℝ)
    (mass_x_positive : 0 < mass_x)
    (_mass_y_positive : 0 < mass_y)
    (proposal_xy_positive : 0 < proposal_xy)
    (_proposal_yx_positive : 0 < proposal_yx) :
    mass_x *
        (proposal_xy *
          min 1 (mass_y * proposal_yx / (mass_x * proposal_xy))) =
      min (mass_x * proposal_xy) (mass_y * proposal_yx) := by
  have flow_positive : 0 < mass_x * proposal_xy :=
    mul_pos mass_x_positive proposal_xy_positive
  calc
    mass_x *
        (proposal_xy *
          min 1 (mass_y * proposal_yx / (mass_x * proposal_xy))) =
      (mass_x * proposal_xy) *
        min 1 (mass_y * proposal_yx / (mass_x * proposal_xy)) := by ring
    _ = min (mass_x * proposal_xy) (mass_y * proposal_yx) :=
      mass_mul_min_one_div _ _ flow_positive

end ProSto.Markov
