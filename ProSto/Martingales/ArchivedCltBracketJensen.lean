import ProSto.Martingales.DoobDecompositionBracket
import ProSto.Martingales.DoobPowerMomentMonotonicity

/-! Conditional Jensen for original bracket increments, archived
ch-martingales.tex lines 2811–2820. -/
open MeasureTheory Filter
open scoped ProbabilityTheory
namespace ProSto.Martingales

/-- The actual increment at source index n=k+1 is conditioned on F_k.
A common bound on the genuine conditional third moments bounds every
predictable bracket increment by its two-thirds power on one full-measure event. -/
theorem archived_clt_conditional_bracket_jensen {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ)
    (C : ℝ) (hI : ∀ k, Integrable (fun ω => |M (k+1) ω-M k ω|^3) P)
    (hb : ∀ k, P[(fun ω => |M (k+1) ω-M k ω|^3) | F k] ≤ᵐ[P] fun _ => C) :
    ∀ᵐ ω ∂P, ∀ k : ℕ,
      let B := obliqueBracket F P M (k+1) ω - obliqueBracket F P M k ω
      let S := P[(fun z => (M (k+1) z-M k z)^2) | F k] ω
      let T := P[(fun z => |M (k+1) z-M k z|^3) | F k] ω
      0≤B ∧ B=S ∧ S ≤ T^(2/3:ℝ) ∧ T^(2/3:ℝ) ≤ C^(2/3:ℝ) := by
  apply ae_all_iff.mpr
  intro k
  let d := fun ω => M (k+1) ω - M k ω
  let f := fun ω => (d ω)^2
  have hp (x : ℝ) : ‖x^2‖^(3/2:ℝ)=|x|^3 := by
    rw [Real.norm_eq_abs,← sq_abs,abs_of_nonneg (sq_nonneg _),← Real.rpow_natCast_mul (abs_nonneg _)]
    norm_num
  have eq : (fun ω => ‖f ω‖^(3/2:ℝ)) = fun ω => |d ω|^3 := funext fun ω => hp (d ω)
  have hJ := Integrable.norm_condExp_rpow_le (μ:=P) (m:=F k) (f:=f) (by norm_num : 1≤(3/2:ℝ))
    (show Integrable (fun ω => ‖f ω‖^(3/2:ℝ)) P by rw [eq]; exact hI k)
  rw [eq] at hJ
  have pos : 0≤ᵐ[P] P[f|F k] := condExp_nonneg (ae_of_all _ fun ω => sq_nonneg (d ω))
  filter_upwards [hJ,pos,hb k] with ω hj hs hb'
  have bh : obliqueBracket F P M (k+1) ω-obliqueBracket F P M k ω=P[f|F k] ω := by
    simp [obliqueBracket,Finset.sum_range_succ,obliqueBracketIncrement,f,d]
  rw [bh]
  change ‖P[f|F k] ω‖^(3/2:ℝ) ≤ P[(fun z => |d z|^3) | F k] ω at hj
  rw [Real.norm_eq_abs,abs_of_nonneg hs] at hj
  have ht : 0≤P[(fun z => |d z|^3) | F k] ω := (Real.rpow_nonneg hs _).trans hj
  refine ⟨hs,rfl,?_,Real.rpow_le_rpow ht hb' (by norm_num)⟩
  have h := Real.rpow_le_rpow (Real.rpow_nonneg hs _) hj (by norm_num : 0 ≤ (2/3:ℝ))
  rw [← Real.rpow_mul hs] at h
  norm_num at h
  exact h

end ProSto.Martingales
