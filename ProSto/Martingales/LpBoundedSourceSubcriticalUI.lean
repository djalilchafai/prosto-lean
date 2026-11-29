import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import ProSto.Martingales.LpBoundedSourceMomentBridge
import ProSto.Basics.UniformIntegrabilityValleePoussin
import ProSto.Basics.UIBoundsFromTails

/-!
# The subcritical Vallée–Poussin step of `martborLp`

Source: `ch-martingales.tex:1967–1974`. For 1≤r<p the powers |M_n|^r
have uniformly bounded moments of order q=p/r>1. The explicit convex power
potential x↦x^q is superlinear and preserves the original pth-moment bound.
The source's forward Vallée–Poussin criterion therefore makes these powers
uniformly integrable. No maximal inequality or martingale property is used.
-/

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace ProSto.Martingales

/-- The power potential used in the source is quantitatively superlinear. -/
theorem lpSource_power_superlinear (q : ℝ) (hq : 1 < q) :
    ∀ c : ℝ≥0, 0 < c → ∃ R : ℝ≥0, ∀ x : ℝ≥0, R ≤ x → x ≤ c * x ^ q := by
  intro c hc
  have hcReal : (0 : ℝ) < c := hc
  have ht := tendsto_rpow_atTop (show 0 < q - 1 by linarith)
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp ((tendsto_atTop.mp ht) (1 / (c : ℝ)))
  refine ⟨⟨max R 1, le_trans (by norm_num) (le_max_right R 1)⟩, ?_⟩
  intro x hx
  have hxR : R ≤ (x : ℝ) := (le_max_left R 1).trans hx
  have hxOne : (1 : ℝ) ≤ x := (le_max_right R 1).trans hx
  have hxPos : (0 : ℝ) < x := lt_of_lt_of_le (by norm_num) hxOne
  have hLower : (1 : ℝ) ≤ (c : ℝ) * (x : ℝ) ^ (q - 1) := by
    have h := (div_le_iff₀ hcReal).mp (hR (x : ℝ) hxR)
    nlinarith
  have hPow : (x : ℝ) ^ q = (x : ℝ) * (x : ℝ) ^ (q - 1) := by
    calc
      (x : ℝ) ^ q = (x : ℝ) ^ (1 + (q - 1)) := by congr 1; ring
      _ = (x : ℝ) * (x : ℝ) ^ (q - 1) := by rw [Real.rpow_add hxPos, Real.rpow_one]
  apply NNReal.coe_le_coe.mp
  change (x : ℝ) ≤ (c : ℝ) * (x : ℝ) ^ q
  rw [hPow]
  nlinarith [mul_le_mul_of_nonneg_left hLower x.property]

/-- The source bounded-L^(p/r) and explicit potential certificate imply UI
of |M_n|^r, without using maximal domination or martingale structure. -/
theorem lpSource_subcritical_power_UI
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (M : ℕ → Ω → ℝ) (hMeas : ∀ n, Measurable (M n))
    (p r : ℝ) (hr : 1 ≤ r) (hrp : r < p)
    (hBound : (⨆ n, ∫⁻ ω, ENNReal.ofReal (|M n ω| ^ p) ∂μ) < ∞) :
    (∃ C : ℝ≥0, ∀ n,
      eLpNorm (fun ω => |M n ω| ^ r) (ENNReal.ofReal (p / r)) μ ≤ C) ∧
    ConvexOn ℝ (Set.Ici 0) (fun x : ℝ => x ^ (p / r)) ∧
    ProSto.Basics.HasValleePoussinPotential μ (fun n ω => ‖M n ω‖₊ ^ r) ∧
    ProSto.Basics.IsUniformlyIntegrable μ (fun n ω => ‖M n ω‖₊ ^ r) := by
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) hr
  have hp0 : 0 < p := hr0.trans hrp
  have hq : 1 < p / r := (one_lt_div hr0).mpr hrp
  have hmul : r * (p / r) = p := by field_simp
  let A : ℕ → Ω → ℝ≥0 := fun n ω => ‖M n ω‖₊ ^ r
  have hAmeas (n : ℕ) : Measurable (A n) :=
    (NNReal.continuous_rpow_const hr0.le).measurable.comp (hMeas n).nnnorm
  have hPotentialEq (n : ℕ) (ω : Ω) : ((A n ω ^ (p / r) : ℝ≥0) : ℝ≥0∞) =
      ENNReal.ofReal (|M n ω| ^ p) := by
    dsimp only [A]
    rw [← NNReal.rpow_mul, hmul]
    rw [ENNReal.coe_rpow_of_nonneg _ hp0.le, ← enorm_eq_nnnorm, ← ofReal_norm, Real.norm_eq_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
  have hBoundA : (⨆ n, ∫⁻ ω, ENNReal.ofReal ((|M n ω| ^ r) ^ (p / r)) ∂μ) < ∞ := by
    simpa only [← Real.rpow_mul (abs_nonneg _), hmul] using hBound
  have hNormBound := lpBounded_norm_bound_of_moment_bound (fun n ω => |M n ω| ^ r)
    (fun n => ((Real.continuous_rpow_const hr0.le).measurable.comp (hMeas n).abs).aestronglyMeasurable)
    (p / r) (by linarith) (by simpa [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] using hBoundA)
  have hPotential : ProSto.Basics.HasValleePoussinPotential μ A := by
    refine ⟨fun x => x ^ (p / r), (NNReal.continuous_rpow_const (by linarith)).measurable,
      (fun x y hxy => NNReal.rpow_le_rpow hxy (by linarith)),
      lpSource_power_superlinear (p / r) hq,
      (⨆ n, ∫⁻ ω, ENNReal.ofReal (|M n ω| ^ p) ∂μ), hBound, ?_⟩
    intro n
    calc
      (∫⁻ ω, ((A n ω ^ (p / r) : ℝ≥0) : ℝ≥0∞) ∂μ) =
          ∫⁻ ω, ENNReal.ofReal (|M n ω| ^ p) ∂μ := lintegral_congr (hPotentialEq n)
      _ ≤ _ := le_iSup_of_le n le_rfl
  exact ⟨hNormBound, convexOn_rpow hq.le, hPotential,
    ProSto.Basics.valleePoussin_implies_uniformIntegrability hAmeas hPotential⟩

end ProSto.Martingales
