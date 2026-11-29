import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L1Space.AEEqFun

/-! Integration in the actual time variable contracts L1 distances.
This derives the energy-compensator convergence interface from Fubini
and the integral norm inequality, rather than assuming a density or
continuity contract for random energies. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace ProSto.Brownian
noncomputable section
variable {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
    (μ : Measure A) [SFinite μ] (P : Measure Ω) [SFinite P]

def sourceItoFiberIntegralLp (X : Lp ℝ 1 (μ.prod P)) : Lp ℝ 1 P :=
  (memLp_one_iff_integrable.mp (Lp.memLp X)).integral_prod_right.toL1
    (fun ω => ∫ r, X (r,ω) ∂μ)

lemma sourceItoFiberIntegralLp_ae (X : Lp ℝ 1 (μ.prod P)) :
    (sourceItoFiberIntegralLp μ P X : Ω → ℝ) =ᵐ[P] (fun ω => ∫ r, X (r,ω) ∂μ) :=
  by
  exact (memLp_one_iff_integrable.mp (Lp.memLp X)).integral_prod_right.coeFn_toL1

lemma sourceItoFiberIntegralLp_dist_le (X Y : Lp ℝ 1 (μ.prod P)) :
    dist (sourceItoFiberIntegralLp μ P X) (sourceItoFiberIntegralLp μ P Y) ≤ dist X Y := by
  have hX : Integrable (X : A × Ω → ℝ) (μ.prod P) := memLp_one_iff_integrable.mp (Lp.memLp X)
  have hY : Integrable (Y : A × Ω → ℝ) (μ.prod P) := memLp_one_iff_integrable.mp (Lp.memLp Y)
  have hD : Integrable (fun p : A × Ω => X p-Y p) (μ.prod P) := hX.sub hY
  rw [L1.dist_eq_integral_dist]
  calc
    _ = ∫ ω, ‖∫ r, X (r,ω)-Y (r,ω) ∂μ‖ ∂P := by
      apply integral_congr_ae
      filter_upwards [sourceItoFiberIntegralLp_ae μ P X,sourceItoFiberIntegralLp_ae μ P Y,
        hX.prod_left_ae,hY.prod_left_ae] with ω hx hy hxi hyi
      rw [hx,hy,dist_eq_norm,integral_sub hxi hyi]
    _ ≤ ∫ ω, ∫ r, ‖X (r,ω)-Y (r,ω)‖ ∂μ ∂P :=
      integral_mono hD.integral_prod_right.norm hD.norm.integral_prod_right
        (fun ω => norm_integral_le_integral_norm _)
    _ = ∫ p : A × Ω, ‖X p-Y p‖ ∂μ.prod P := (integral_prod_symm (fun p : A × Ω => ‖X p-Y p‖) hD.norm).symm
    _ = dist X Y := by
      rw [L1.dist_eq_integral_dist]
      rfl

lemma sourceItoFiberIntegralLp_tendsto (X : ℕ → Lp ℝ 1 (μ.prod P)) (L : Lp ℝ 1 (μ.prod P))
    (hX : Tendsto X atTop (𝓝 L)) :
    Tendsto (fun n => sourceItoFiberIntegralLp μ P (X n)) atTop (𝓝 (sourceItoFiberIntegralLp μ P L)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp hX) ε hε] with n hn
  exact (sourceItoFiberIntegralLp_dist_le μ P (X n) L).trans_lt hn

end
end ProSto.Brownian
