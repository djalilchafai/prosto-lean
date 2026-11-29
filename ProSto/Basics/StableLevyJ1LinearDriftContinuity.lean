import ProSto.Basics.StableLevyJ1ConstantAddition
import Mathlib.Topology.Sequences

/-! Addition of a varying deterministic linear drift is continuous in
J1. The actual selected clocks control the drift error; arbitrary J1
addition of two jumping paths is not asserted. -/
open Set Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

def stableLevyJ1AddLinearDrift (c : ℝ) (x : StableLevyJ1Path) : StableLevyJ1Path :=
  ⟨fun t => c*(t : ℝ)+x.val t,
    (show Continuous (fun t : StableLevyJ1Time => c*(t : ℝ)) by fun_prop).isCadlag.continuous_comp₂ x.cadlag continuous_add⟩

theorem stableLevyJ1_linear_drift_edist (c d : ℝ) (s t : StableLevyJ1Time) :
    edist (c*(s : ℝ)) (d*(t : ℝ)) ≤ edist c d+ENNReal.ofReal |d| *edist s t := by
  have hb : |c*(s : ℝ)-d*(t : ℝ)| ≤ |c-d|+|d| *|(s : ℝ)-(t : ℝ)| := by
    calc
      _ = |(c-d)*(s : ℝ)+d*((s : ℝ)-(t : ℝ))| := by congr 1;ring
      _ ≤ |(c-d)*(s : ℝ)|+|d*((s : ℝ)-(t : ℝ))| := abs_add_le _ _
      _ = |c-d| *(s : ℝ)+|d| *|(s : ℝ)-(t : ℝ)| := by rw [abs_mul,abs_mul,abs_of_nonneg s.property.1]
      _ ≤ _ := by
        have hh := mul_le_of_le_one_right (abs_nonneg (c-d)) s.property.2
        linarith
  simp only [Subtype.edist_eq,edist_dist,Real.dist_eq]
  rw [← ENNReal.ofReal_mul (abs_nonneg d),← ENNReal.ofReal_add (abs_nonneg _) (by positivity)]
  exact ENNReal.ofReal_le_ofReal hb

theorem stableLevyJ1AddLinearDrift_space_error (c d : ℝ) (x y : StableLevyJ1Path) (σ : StableLevyJ1TimeChange) :
    stableLevyJ1SpaceError (stableLevyJ1AddLinearDrift c x).val (stableLevyJ1AddLinearDrift d y).val σ ≤
      edist c d+ENNReal.ofReal |d| *stableLevyJ1TimeError σ+stableLevyJ1SpaceError x.val y.val σ := by
  apply iSup_le
  intro t
  change edist (c*((σ t : StableLevyJ1Time) : ℝ)+x.val (σ t)) (d*(t : ℝ)+y.val t) ≤ _
  have hh : edist (c*((σ t : StableLevyJ1Time) : ℝ)+x.val (σ t)) (d*(t : ℝ)+y.val t) ≤
      edist (c*((σ t : StableLevyJ1Time) : ℝ)) (d*(t : ℝ))+edist (x.val (σ t)) (y.val t) := by
    simp only [edist_eq_enorm_sub]
    rw [show c*((σ t : StableLevyJ1Time) : ℝ)+x.val (σ t)-(d*(t : ℝ)+y.val t) =
      (c*((σ t : StableLevyJ1Time) : ℝ)-d*(t : ℝ))+(x.val (σ t)-y.val t) by ring]
    exact enorm_add_le _ _
  have htime : ENNReal.ofReal |d| * edist (σ t) t ≤ ENNReal.ofReal |d| * stableLevyJ1TimeError σ := by
    gcongr
    exact le_iSup (fun t => edist (σ t) t) t
  exact hh.trans (add_le_add
    ((stableLevyJ1_linear_drift_edist c d (σ t) t).trans (add_le_add le_rfl htime))
    (le_iSup (fun t => edist (x.val (σ t)) (y.val t)) t))

theorem stableLevyJ1AddLinearDrift_tendsto (c : ℕ → ℝ) (d : ℝ) (x : ℕ → StableLevyJ1Path) (y : StableLevyJ1Path)
    (hc : Tendsto c atTop (𝓝 d)) (hx : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun n => stableLevyJ1AddLinearDrift (c n) (x n)) atTop (𝓝 (stableLevyJ1AddLinearDrift d y)) := by
  obtain ⟨σ,ht,hs⟩ := (stableLevyJ1Path_tendsto_iff x y).mp hx
  apply (stableLevyJ1Path_tendsto_iff _ _).mpr
  refine ⟨σ,ht,?_⟩
  have hce : Tendsto (fun n => edist (c n) d) atTop (𝓝 0) := by
    simpa only [edist_self] using hc.edist (tendsto_const_nhds (x := d))
  have hte : Tendsto (fun n => ENNReal.ofReal |d| *stableLevyJ1TimeError (σ n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul ht (Or.inr ENNReal.ofReal_ne_top)
  have hb := (hce.add hte).add hs
  simp only [zero_add] at hb
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ => bot_le)
    (fun n => stableLevyJ1AddLinearDrift_space_error (c n) d (x n) y (σ n))

theorem stableLevyJ1AddLinearDrift_continuous :
    Continuous (fun q : ℝ × StableLevyJ1Path => stableLevyJ1AddLinearDrift q.1 q.2) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  apply tendsto_nhds_iff_seq_tendsto.mpr
  intro v hv
  exact stableLevyJ1AddLinearDrift_tendsto (fun n => (v n).1) q.1 (fun n => (v n).2) q.2
    (continuous_fst.continuousAt.tendsto.comp hv) (continuous_snd.continuousAt.tendsto.comp hv)

end ProSto.Basics
