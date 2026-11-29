import Mathlib

/-!
# Product expansion for the Brownian martingale calculation

Source: `ch-brownien.tex`, proof of Theorem `bmdm`, item (ii), displayed
expansion at lines 463–465. Before taking conditional expectations, the text
rewrites the product of endpoint coordinates as the product of increments
plus the two mixed terms and the initial-time product. This module formalizes
that scalar algebraic identity only; it does not formalize the conditional
expectation, independence, or covariance arguments that follow it.
-/

namespace ProSto.Brownian

/-- Pointwise product expansion used in the conditional-expectation proof for
`B_t^j B_t^k - t 1_{j=k}` in `bmdm` (ii). The scalar `q` represents the
correction `t 1_{j=k}`. -/
theorem endpoint_product_eq_increment_expansion
    (endpointJ endpointK startJ startK q : ℝ) :
    endpointJ * endpointK - q =
      (endpointJ - startJ) * (endpointK - startK) +
        endpointJ * startK + startJ * endpointK - startJ * startK - q := by
  ring

end ProSto.Brownian
