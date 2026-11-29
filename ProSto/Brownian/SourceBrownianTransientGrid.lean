import ProSto.Brownian.BrownianNowhereDifferentiableSmallBall
import ProSto.Brownian.SourceIndependentCoordinateProcesses
import Mathlib.Analysis.PSeries

/-! In dimensions at least three, the Brownian grid eventually remains outside
the expanding cube of radius 2 n^(1/8). Only three coordinates are needed. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

def brownianEscapeScale (n : ℕ) : ℝ := (n : ℝ) ^ (1/8 : ℝ)

theorem brownianEscapeScale_tendsto : Tendsto brownianEscapeScale atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : 0 < (1/8 : ℝ))).comp tendsto_natCast_atTop_atTop

theorem brownian_three_coordinate_grid_escape
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} (hd : 3 ≤ d) {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsEnglishSourceBrownian d P B) (h0 : ∀ᵐ ω ∂P, B 0 ω=0) :
    ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop, ∃ i : Fin 3,
      2*brownianEscapeScale k < |B k ω (i.castLE hd)| := by
  let X (k : ℕ) := fun ω (i : Fin 3) => B k ω (i.castLE hd)
  let A (k : ℕ) : Set Ω := {ω | ∀ i : Fin 3, |X k ω i| ≤ 2*brownianEscapeScale k}
  have hcoord := (english_brownian_iff_independent_coordinate_processes hB.measurable).mp ⟨hB,h0⟩
  have h3 := iIndepFun.precomp (g := fun i : Fin 3 => i.castLE hd) (fun i j h => Fin.ext (congrArg (fun z : Fin d => z.val) h)) hcoord.2
  have law (k : ℕ) : HasLaw (X k) (Measure.pi (fun _ : Fin 3 => gaussianReal 0 (k : ℝ≥0))) P := by
    apply (h3.comp (fun _ w => w (k : ℝ≥0)) (fun _ => measurable_pi_apply _)).hasLaw_pi
    exact fun i => (hcoord.1 (i.castLE hd)).toIsPreBrownianReal.hasLaw_eval _
  have bound (k : ℕ) (hk : k ≠ 0) :
      P (A k) ≤ ENNReal.ofReal (64 * (k : ℝ)^(-(9/8) : ℝ)) := by
    let D := {z : ℝ | |z| ≤ 2*brownianEscapeScale k}
    have hD : MeasurableSet D := measurableSet_le measurable_id.abs measurable_const
    have hball : P (A k) = ((gaussianReal 0 (k : ℝ≥0)) D)^3 := by
      rw [show A k = X k ⁻¹' (univ.pi (fun _ : Fin 3 => D)) by ext; simp [A,D,X]]
      rw [← Measure.map_apply_of_aemeasurable (law k).aemeasurable (MeasurableSet.univ_pi (fun _ => hD)),(law k).map_eq,Measure.pi_pi]
      simp
    have hkR : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
    have hsm := brownianNowhere_gaussian_small_ball (k : ℝ≥0) (by positivity)
      (2*brownianEscapeScale k) (by unfold brownianEscapeScale; positivity)
    have he : 2*(2*brownianEscapeScale k)/Real.sqrt (k : ℝ) = 4*(k : ℝ)^(-(3/8):ℝ) := by
      rw [brownianEscapeScale,Real.sqrt_eq_rpow,show (-(3/8):ℝ) = 1/8-1/2 by norm_num,Real.rpow_sub hkR]
      ring
    rw [hball,←ENNReal.toReal_le_toReal (by finiteness) ENNReal.ofReal_ne_top,ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by positivity)]
    change ((gaussianReal 0 (k : ℝ≥0)).real D)^3 ≤ _
    calc
      _ ≤ (4*(k : ℝ)^(-(3/8):ℝ))^3 := by
        apply pow_le_pow_left₀ measureReal_nonneg
        exact hsm.trans_eq (by simpa using he)
      _ = _ := by
        rw [mul_pow,←Real.rpow_mul_natCast hkR.le]
        norm_num
  have hs : Summable (fun k : ℕ => 64*(k : ℝ)^(-(9/8) : ℝ)) :=
    (Real.summable_nat_rpow.mpr (by norm_num : (-(9/8):ℝ) < -1)).mul_left 64
  have hsum : (∑' n : ℕ, P (A (n+1))) < ∞ := by
    apply (ENNReal.tsum_le_tsum (fun n => bound (n+1) (Nat.succ_ne_zero n))).trans_lt
    exact ((summable_nat_add_iff 1).mpr hs).tsum_ofReal_ne_top.lt_top
  filter_upwards [ae_eventually_notMem hsum.ne] with ω hω
  rw [eventually_atTop] at hω ⊢
  obtain ⟨N,hN⟩ := hω
  refine ⟨N+1,?_⟩
  rintro (_|k) hk
  · omega
  · simpa [A,X,not_forall,not_le] using hN k (by omega)

end ProSto.Brownian
