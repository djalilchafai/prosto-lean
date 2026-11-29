import ProSto.Brownian.RegbmFixedTimeShift

/-! Exact joint law on the finite equidistant time grid used for Brownian simulation. -/
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace ProSto.Brownian

/-- The Gaussian steps and the Brownian motion may live on different spaces.
The i-th sum contains precisely i+1 terms, corresponding to the printed grid
indexed from 1. Zero total time yields the degenerate all-zero vector. -/
theorem source_gaussian_random_walk_grid {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsPreBrownianReal B P) (n : ℕ)
    (Z : Fin n → Ω' → ℝ) (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) Q)
    (hi : iIndepFun Z Q) (t : ℝ≥0) :
    IdentDistrib
      (fun ω (i : Fin n) => Real.sqrt ((t : ℝ)/n) *
        ∑ j : Fin (i.val+1), Z (j.castLE i.isLt) ω)
      (fun ω (i : Fin n) => B (((i.val+1 : ℕ) : ℝ≥0)/n*t) ω) Q P := by
  let d := t/n
  let u := fun k : ℕ => (k : ℝ≥0)*d
  let Δ := fun i : Fin n => fun ω => B (u (i.val+1)) ω - B (u i.val) ω
  have hd (k : ℕ) : u (k+1) = u k+d := by dsimp [u]; push_cast; ring
  have hu : Monotone (fun i : Fin (n+1) => u i.val) := fun i j hij =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hij) zero_le
  have hD : iIndepFun Δ P := hB.hasIndepIncrements n _ hu
  have hDL (i : Fin n) : HasLaw (Δ i) (gaussianReal 0 d) P := by
    have hh := hB.hasLaw_sub (u (i.val+1)) (u i.val)
    convert hh using 1
    congr 1
    apply NNReal.eq
    rw [coe_nndist,Real.dist_eq,hd]
    change (d : ℝ) = |((u i.val : ℝ) + (d : ℝ)) - (u i.val : ℝ)|
    rw [add_sub_cancel_left]
    exact (abs_of_nonneg (show 0 ≤ (d : ℝ) from d.property)).symm
  let a := Real.sqrt (d : ℝ)
  have hS : iIndepFun (fun i ω => a * Z i ω) Q :=
    hi.comp (fun _ x => a*x) (fun _ => measurable_id.const_mul _)
  have hSL (i : Fin n) : HasLaw (fun ω => a * Z i ω) (gaussianReal 0 d) Q := by
    simpa only [a,Real.toNNReal_coe] using sqrt_mul_standard_gaussian_hasLaw Q (Z i) (hZ i)
      (d : ℝ) d.property
  let F := fun (z : Fin n → ℝ) (i : Fin n) => ∑ j : Fin (i.val+1), z (j.castLE i.isLt)
  have hF : Measurable F := Measurable.of_eval fun i => Finset.measurable_sum _ (fun _ _ => measurable_pi_apply _)
  have hid := ((hS.hasLaw_pi hSL).identDistrib (hD.hasLaw_pi hDL)).comp hF
  have hsim (ω : Ω') : F (fun i => a*Z i ω) = (fun i : Fin n =>
      Real.sqrt ((t : ℝ)/n) * ∑ j : Fin (i.val+1), Z (j.castLE i.isLt) ω) := by
    funext i
    simp only [F,a,d,NNReal.coe_div,NNReal.coe_natCast,Finset.mul_sum]
  have hpath : (fun ω => F (fun i => Δ i ω)) =ᵐ[P]
      (fun ω (i : Fin n) => B (((i.val+1 : ℕ) : ℝ≥0)/n*t) ω) := by
    filter_upwards [hB.eval_zero_ae_eq_zero] with ω h0
    funext i
    have hsum : F (fun j => Δ j ω) i = B (u (i.val+1)) ω - B (u 0) ω := by
      change (∑ j : Fin (i.val+1), (B (u (j.val+1)) ω - B (u j.val) ω)) = _
      rw [Finset.sum_fin_eq_sum_range]
      convert Finset.sum_range_sub (fun k => B (u k) ω) (i.val+1) using 1
      apply Finset.sum_congr rfl
      intro k hk
      simp [Finset.mem_range.mp hk]
    rw [hsum,show u 0 = 0 by simp [u],h0,sub_zero]
    congr 1
    dsimp [u,d]
    ring
  exact (IdentDistrib.of_ae_eq hid.aemeasurable_fst (Filter.Eventually.of_forall hsim)).symm.trans
    (hid.trans (IdentDistrib.of_ae_eq hid.aemeasurable_snd hpath))

end ProSto.Brownian
