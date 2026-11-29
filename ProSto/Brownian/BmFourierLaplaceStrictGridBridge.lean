import ProSto.Brownian.BmFourierLaplaceIndependenceLimits
import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic

/-! Literal strict grids starting at zero imply the library's equivalent
all-monotone-grid convention, by strict positive perturbations and continuity. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

def sourceStrictGridApprox {n : ℕ} (u : Fin (n+1) → ℝ≥0) (eps : ℝ≥0) : Fin (n+2) → ℝ≥0 :=
  Fin.cases 0 (fun i => u i+eps*((i.val : ℝ≥0)+1))

theorem sourceStrictGridApprox_strict {n : ℕ} (u : Fin (n+1) → ℝ≥0) (hu : Monotone u)
    (eps : ℝ≥0) (heps : 0 < eps) : StrictMono (sourceStrictGridApprox u eps) := by
  intro i j hij
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact False.elim ((lt_irrefl _) hij)
    | succ j =>
      change 0 < u j+eps*((j.val : ℝ≥0)+1)
      exact lt_of_lt_of_le (mul_pos heps (by positivity)) (le_add_of_nonneg_left (u j).prop)
  | succ i =>
    cases j using Fin.cases with
    | zero => exact False.elim ((not_lt_of_ge bot_le) hij)
    | succ j =>
      have hij' : i < j := Fin.succ_lt_succ_iff.mp hij
      change u i+eps*((i.val : ℝ≥0)+1) < u j+eps*((j.val : ℝ≥0)+1)
      apply add_lt_add_of_le_of_lt (hu hij'.le)
      apply mul_lt_mul_of_pos_left _ heps
      have hb : (i.val : ℝ≥0) < (j.val : ℝ≥0) := by exact_mod_cast (Fin.lt_def.mp hij')
      simpa only [add_comm] using add_lt_add_right hb (1 : ℝ≥0)

theorem source_strict_zero_grids_hasIndepIncrements
    {Ω V : Type*} [MeasurableSpace Ω] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → V)
    (hm : ∀ t, Measurable (B t)) (hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω))
    (hs : ∀ n : ℕ, ∀ u : Fin (n+1) → ℝ≥0, u 0=0 → StrictMono u →
      iIndepFun (fun i : Fin n => fun ω => B (u i.succ) ω-B (u i.castSucc) ω) P) :
    HasIndepIncrements B P := by
  intro n u hu
  let eps := fun m : ℕ => (((m+1 : ℕ) : ℝ≥0))⁻¹
  have hep (m : ℕ) : 0 < eps m := by dsimp [eps]; positivity
  have het : Tendsto eps atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  let X := fun m (i : Fin n) ω =>
    B (u i.succ+eps m*((i.succ.val : ℝ≥0)+1)) ω-
      B (u i.castSucc+eps m*((i.castSucc.val : ℝ≥0)+1)) ω
  have hXm (m : ℕ) (i : Fin n) : Measurable (X m i) := (hm _).sub (hm _)
  have hYm (i : Fin n) : Measurable (fun ω => B (u i.succ) ω-B (u i.castSucc) ω) := (hm _).sub (hm _)
  have hi (m : ℕ) : iIndepFun (X m) P := by
    have h := (hs (n+1) (sourceStrictGridApprox u (eps m)) rfl
      (sourceStrictGridApprox_strict u hu _ (hep m))).precomp (Fin.succ_injective n)
    convert h using 1
    funext i ω
    rfl
  apply source_iIndepFun_of_ae_tendsto P X _ hXm hYm hi
  filter_upwards [hc] with ω hω
  have ht (i : Fin (n+1)) : Tendsto
      (fun m => B (u i+eps m*((i.val : ℝ≥0)+1)) ω) atTop (𝓝 (B (u i) ω)) := by
    apply (hω.tendsto (u i)).comp
    simpa only [zero_mul, add_zero] using tendsto_const_nhds.add (het.mul_const ((i.val : ℝ≥0)+1))
  intro i
  exact (ht i.succ).sub (ht i.castSucc)

end ProSto.Brownian
