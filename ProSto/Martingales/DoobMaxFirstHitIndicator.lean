import ProSto.Martingales.DoobMaxFirstHitMeasurable

/-!
# Pointwise threshold bound on the first-crossing event

Source: `ch-martingales.tex`, proof of `doobmaxineq` (i), lines 1540–1542.
Once the first-crossing event is represented by `doobFirstHitAt`, its defining
condition gives `r ≤ X k` on the event. Multiplying by its indicator yields
the pointwise inequality used before taking conditional expectations. This
module does not formalize the submartingale conditional-expectation step.
-/

namespace ProSto.Martingales

/-- On the first-crossing event at time `k`, the threshold `r` is bounded by
`X k`; outside the event both sides vanish. -/
theorem threshold_mul_first_hit_indicator_le
    {Ω : Type*} (X : ℕ → Ω → ℝ) (r : ℝ) (k : ℕ) (ω : Ω) :
    r * Set.indicator (doobFirstHitAt X r k) (fun _ => (1 : ℝ)) ω ≤
      X k ω * Set.indicator (doobFirstHitAt X r k) (fun _ => (1 : ℝ)) ω := by
  by_cases hω : ω ∈ doobFirstHitAt X r k
  · have hthreshold : r ≤ X k ω := hω.1
    simp [hω, hthreshold]
  · simp [hω]

end ProSto.Martingales
