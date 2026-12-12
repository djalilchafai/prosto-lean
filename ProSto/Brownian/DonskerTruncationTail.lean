import ProSto.Brownian.DonskerCenteredTruncation

/-! The genuinely small second-moment truncation error. Its limiting zero
variance follows by dominated convergence from the original finite second
moment, before any maximal or tightness argument is applied. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal
noncomputable section
namespace ProSto.Brownian

def donskerTailValue (m : ℕ) (x : ℝ) : ℝ := x - donskerTruncate m x

theorem donskerTailValue_measurable (m : ℕ) : Measurable (donskerTailValue m) :=
  measurable_id.sub (donskerTruncate_measurable m)

theorem donskerTailValue_bound (m : ℕ) (x : ℝ) : |donskerTailValue m x| ≤ |x| := by
  unfold donskerTailValue donskerTruncate
  split_ifs with h <;> simp

theorem donskerTailValue_eventually_zero (x : ℝ) : ∀ᶠ m : ℕ in atTop, donskerTailValue m x = 0 := by
  filter_upwards [(tendsto_natCast_atTop_atTop : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop).eventually_ge_atTop |x|]
    with m hm
  have hh : |x| ≤ donskerCutoff m := by unfold donskerCutoff; linarith
  simp only [donskerTailValue, donskerTruncate, ite_eq_left hh, sub_self]

theorem donsker_tail_second_moment_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → ℝ) (hm : Measurable Y) (hL2 : MemLp Y 2 P) :
    Tendsto (fun m => ∫ ω, (donskerTailValue m (Y ω))^2 ∂P) atTop (𝓝 0) := by
  have hInt : Integrable (fun ω => (Y ω)^2) P :=
    (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hL2
  have hmeas (m : ℕ) : AEStronglyMeasurable (fun ω => (donskerTailValue m (Y ω))^2) P :=
    (((donskerTailValue_measurable m).comp hm).pow_const 2).aestronglyMeasurable
  have hbound (m : ℕ) : ∀ᵐ ω ∂P, ‖(donskerTailValue m (Y ω))^2‖ ≤ (Y ω)^2 := by
    filter_upwards [] with ω
    have hb := donskerTailValue_bound m (Y ω)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (donskerTailValue m (Y ω)))
      (abs_nonneg (Y ω))).mpr hb
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun m => (donskerTailValue m (Y ω))^2) atTop (𝓝 0) := by
    filter_upwards [] with ω
    apply tendsto_const_nhds.congr'
    filter_upwards [donskerTailValue_eventually_zero (Y ω)] with m hm
    simp only [hm, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  simpa only [integral_zero] using
    tendsto_integral_of_dominated_convergence (fun ω => (Y ω)^2) hmeas hInt hbound hlim

theorem donskerCenteredTail_measurable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (X n)) (m n : ℕ) :
    Measurable (donskerCenteredTail P X m n) :=
  (hm n).sub (donskerCenteredTruncate_measurable P X hm m n)

theorem donskerCenteredTail_memLp {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (X n))
    (heq : ∀ n, IdentDistrib (X n) (X 0) P P) (hL2 : MemLp (X 0) 2 P) (m n : ℕ) :
    MemLp (donskerCenteredTail P X m n) 2 P :=
  ((heq n).memLp_iff.mpr hL2).sub (donskerCenteredTruncate_memLp P X hm m n 2)

theorem donskerCenteredTail_variance_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (X n))
    (hL2 : MemLp (X 0) 2 P) :
    Tendsto (fun m => Var[donskerCenteredTail P X m 0; P]) atTop (𝓝 0) := by
  have hb (m : ℕ) : Var[donskerCenteredTail P X m 0; P] ≤
      ∫ ω, (donskerTailValue m (X 0 ω))^2 ∂P := by
    have he : donskerCenteredTail P X m 0 = fun ω => donskerTailValue m (X 0 ω) +
        ∫ z, donskerTruncate m (X 0 z) ∂P := by
      funext ω
      unfold donskerCenteredTail donskerCenteredTruncate donskerTailValue
      ring
    rw [he]
    have hmeas : AEStronglyMeasurable (fun ω => donskerTailValue m (X 0 ω)) P :=
      ((donskerTailValue_measurable m).comp (hm 0)).aestronglyMeasurable
    calc
      Var[fun ω => donskerTailValue m (X 0 ω) + ∫ z, donskerTruncate m (X 0 z) ∂P; P] =
          Var[fun ω => donskerTailValue m (X 0 ω); P] := variance_add_const hmeas _
      _ ≤ _ := variance_le_expectation_sq hmeas
  exact squeeze_zero (fun m => variance_nonneg _ _) hb
    (donsker_tail_second_moment_zero P (X 0) (hm 0) hL2)

end ProSto.Brownian
