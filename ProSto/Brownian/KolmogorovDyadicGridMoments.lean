import ProSto.Brownian.KolmogorovDyadicMarkovStage
import Mathlib.Topology.Instances.NNReal.Lemmas

/-! Source `kolcon`, dyadic Markov/Borel–Cantelli stage. The edge moments
are derived from the original all-time moment inequality at the actual dyadic
times. This does not construct or assume a continuous modification.
Measurability of the nonnegative moment integrands is stated explicitly;
no claim about arbitrary nonseparable Banach measurable-product conventions
is made by this proof stage. -/
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
noncomputable section
namespace ProSto.Brownian

def kolconDyadicTime (n k : ℕ) : ℝ≥0 := (k : ℝ≥0) / 2^n

theorem kolconDyadicTime_edist (n k : ℕ) :
    edist (kolconDyadicTime n (k+1)) (kolconDyadicTime n k) =
      (2 : ℝ≥0∞)^(-(n : ℝ)) := by
  rw [edist_dist, NNReal.dist_eq]
  simp only [kolconDyadicTime, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat,
    NNReal.coe_natCast, Nat.cast_add, Nat.cast_one, NNReal.coe_add, NNReal.coe_one]
  have he : ((k : ℝ)+1)/2^n-(k : ℝ)/2^n = 1/2^n := by ring
  rw [he, abs_of_nonneg (by positivity), ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat,
    one_div, ← ENNReal.rpow_natCast, ENNReal.rpow_neg]

/-- The actual neighboring-grid increment norms. -/
def kolconDyadicEdge {Ω E : Type*} [PseudoEMetricSpace E]
    (X : ℝ≥0 → Ω → E) (n : ℕ) (i : Fin (2^n)) (ω : Ω) : ℝ≥0∞ :=
  edist (X (kolconDyadicTime n (i.val+1)) ω) (X (kolconDyadicTime n i.val) ω)

/-- Derive the printed eventual neighboring-dyadic estimate from the actual
all-time moment condition, not a supplied dyadic-tail or regularity contract. -/
theorem kolcon_actual_dyadic_edges_eventually
    {Ω E : Type*} [MeasurableSpace Ω] [PseudoEMetricSpace E]
    (P : Measure Ω) (X : ℝ≥0 → Ω → E) (p ε γ : ℝ) (hp : 0 < p)
    (hgap : γ*p < ε) (c : ℝ≥0∞) (hc : c ≠ ∞)
    (hm : ∀ s t, AEMeasurable (fun ω => edist (X s ω) (X t ω)^p) P)
    (hbound : ∀ s t, (∫⁻ ω, edist (X s ω) (X t ω)^p ∂P) ≤ c*(edist s t)^(1+ε)) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ i : Fin (2^n),
      edist (X (kolconDyadicTime n (i.val+1)) ω) (X (kolconDyadicTime n i.val) ω) <
        (2 : ℝ≥0∞)^(-γ*n) := by
  apply kolcon_dyadic_edges_eventually P (kolconDyadicEdge X) p ε γ hp hgap c hc
  · intro n i
    exact hm _ _
  · intro n i
    have hh := hbound (kolconDyadicTime n (i.val+1)) (kolconDyadicTime n i.val)
    rw [kolconDyadicTime_edist, ← ENNReal.rpow_mul] at hh
    exact hh

end ProSto.Brownian
