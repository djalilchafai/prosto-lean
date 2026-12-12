import ProSto.Martingales.SourceThreeSuccessBlocks
import Mathlib.Probability.Moments.IntegrableExpMul

/-! An actual stopping time bounded by a geometric block clock has a positive
exponential moment, and hence moments of every finite order. -/
open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
namespace ProSto.Martingales

theorem source_geometric_clock_moments {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (L : Ω → ℝ) (hL : Measurable L)
    (hpos : ∀ ω, 0≤L ω) (K : Ω → ℕ) (p : unitInterval) (hp : 0<(p:ℝ))
    (hk : HasLaw K (geometricMeasure p) P) (N : ℕ) (hN : 0<N)
    (hbound : ∀ᵐ ω ∂P, L ω ≤ (N:ℝ)*((K ω:ℝ)+1)) :
    (∃ θ : ℝ, 0<θ ∧ Integrable (fun ω => Real.exp (θ*L ω)) P) ∧
      (∀ j : ℕ, Integrable (fun ω => (L ω)^j) P) ∧ Integrable L P := by
  let w := 1+(p:ℝ)/2
  have hw : 1<w := by dsimp [w]; linarith
  have hw₀ : 0<w := zero_lt_one.trans hw
  have q₀ : 0 ≤ 1-(p:ℝ) := sub_nonneg.mpr p.prop.2
  have hratio : (1-(p:ℝ))*w<1 := by dsimp [w]; nlinarith [sq_nonneg (p:ℝ)]
  have hne : p≠0 := fun e => hp.ne' (congrArg Subtype.val e)
  have iw : Integrable (fun k : ℕ => w^k) (geometricMeasure p) := by
    apply (integrable_geometricMeasure_iff hne).mpr
    have summ := (summable_geometric_of_lt_one (mul_nonneg q₀ hw₀.le) hratio).mul_right (p:ℝ)
    convert summ using 1
    ext k; rw [mul_pow,Real.norm_of_nonneg (pow_nonneg hw₀.le k)]; ring
  let θ := Real.log w / (N:ℝ)
  have Npos : 0<(N:ℝ) := by exact_mod_cast hN
  have hθ : 0<θ := div_pos (Real.log_pos hw) Npos
  have eq : θ*(N:ℝ)=Real.log w := div_mul_cancel₀ _ Npos.ne'
  have iwK : Integrable (fun ω => w^(K ω)) P := hk.integrable_comp iw
  have good : ∀ t ≤ θ, Integrable (fun ω => Real.exp (t*L ω)) P := by
    intro t ht
    apply (iwK.const_mul w).mono' (by fun_prop)
    filter_upwards [hbound] with ω hb
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    calc
      Real.exp (t*L ω) ≤ Real.exp (θ*((N:ℝ)*((K ω:ℝ)+1))) := Real.exp_le_exp.mpr
        ((mul_le_mul_of_nonneg_right ht (hpos ω)).trans (mul_le_mul_of_nonneg_left hb hθ.le))
      _ = w*w^(K ω) := by
        rw [←mul_assoc,eq,mul_add,mul_one,Real.exp_add,mul_comm (Real.log w),
          Real.exp_natCast_mul,Real.exp_log hw₀,mul_comm]
  have interior : 0∈interior (integrableExpSet L P) := mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (Iio_mem_nhds hθ) (fun t ht => good t ht.le))
  exact ⟨⟨θ,hθ,good θ le_rfl⟩,integrable_pow_of_mem_interior_integrableExpSet interior,
    integrable_of_mem_interior_integrableExpSet interior⟩

end ProSto.Martingales
