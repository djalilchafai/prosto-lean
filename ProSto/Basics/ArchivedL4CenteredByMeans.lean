import ProSto.Basics.ArchivedL4CenteredStrongLaw

/-! The same corrected source argument for an arbitrary uncentered family:
subtract its individual actual means, derive the new uniform fourth-moment
bound, and then apply the proved expansion/Tonelli argument. -/
open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Basics
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

def archivedL4CenteredByMeans (P : Measure Ω) (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  X k ω - ∫ ω', X k ω' ∂P

theorem archivedL4Centered_abs_le_fourth_add_two (r : ℝ) : |r| ≤ r^4+2 := by
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg r,sq_nonneg (r+1),sq_nonneg (r-1),sq_nonneg (r^2-1)]

theorem archivedL4Centered_sub_fourth_le (a b : ℝ) :
    (a-b)^4 ≤ 8*(a^4+b^4) := by
  have hh : 0 ≤ (a+b)^2*(2*a^2+2*b^2+5*(a-b)^2) := by positivity
  nlinarith

theorem archivedL4Centered_mean_bound {Y : Ω → ℝ} (hY : MemLp Y 4 P)
    (C : ℝ) (hC : (∫ ω, Y ω^4 ∂P) ≤ C) : |∫ ω, Y ω ∂P| ≤ C+2 := by
  have hI := hY.integrable (by norm_num : (1:ℝ≥0∞) ≤ 4)
  have h4 := archivedL4Centered_integrable_pow hY 4 (by omega)
  calc
    |∫ ω, Y ω ∂P| ≤ ∫ ω, |Y ω| ∂P := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm Y
    _ ≤ ∫ ω, Y ω^4+2 ∂P := by
      apply integral_mono (by simpa only [Real.norm_eq_abs] using hI.norm)
        (h4.add (integrable_const 2))
      intro ω
      change |Y ω| ≤ Y ω^4+2
      exact archivedL4Centered_abs_le_fourth_add_two _
    _ = (∫ ω, Y ω^4 ∂P)+2 := by
      rw [archivedL4Centered_integral_add h4 (integrable_const 2)]
      simp
    _ ≤ C+2 := by linarith

theorem archivedL4Centered_centering_fourth_bound {Y : Ω → ℝ} (hY : MemLp Y 4 P)
    (C : ℝ) (hC : (∫ ω, Y ω^4 ∂P) ≤ C) :
    (∫ ω, (Y ω-(∫ ω', Y ω' ∂P))^4 ∂P) ≤ 8*(C+(C+2)^4) := by
  let m := ∫ ω, Y ω ∂P
  have hC0 : 0 ≤ C := (integral_nonneg (fun ω => by positivity : ∀ ω, 0≤Y ω^4)).trans hC
  have hM : MemLp (fun ω => Y ω-m) 4 P := by
    exact hY.sub (memLp_const m)
  have h4 := archivedL4Centered_integrable_pow hY 4 (by omega)
  have hc4 : m^4 ≤ (C+2)^4 := by
    have hh := pow_le_pow_left₀ (abs_nonneg m) (archivedL4Centered_mean_bound hY C hC) 4
    rw [← abs_pow,abs_of_nonneg (by positivity : 0 ≤ m ^ 4)] at hh
    exact hh
  calc
    _ ≤ ∫ ω, 8*(Y ω^4+m^4) ∂P := by
      apply integral_mono (archivedL4Centered_integrable_pow hM 4 (by omega))
        ((h4.add (integrable_const (m^4))).const_mul 8)
      intro ω
      change (Y ω-m)^4 ≤ 8*(Y ω^4+m^4)
      exact archivedL4Centered_sub_fourth_le _ _
    _ = 8*((∫ ω, Y ω^4 ∂P)+m^4) := by
      rw [integral_const_mul,archivedL4Centered_integral_add h4 (integrable_const (m^4))]
      simp
    _ ≤ 8*(C+(C+2)^4) := by linarith

theorem archivedL4CenteredByMeans_average_identity (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    archivedL4CenteredAverage (archivedL4CenteredByMeans P X) n ω =
      archivedL4CenteredAverage X n ω -
        (∑ k ∈ Finset.range n, ∫ ω', X (k+1) ω' ∂P)/(n:ℝ) := by
  simp only [archivedL4CenteredAverage,archivedL4CenteredSum,archivedL4CenteredByMeans,
    Finset.sum_sub_distrib,sub_div]

/-- Corrected archive for the original uncentered family: the centering is by
its own means and its fourth-moment bound is proved, not supplied. -/
theorem archivedL4Centered_by_individual_means_source_theorem (X : ℕ → Ω → ℝ)
    (hm : ∀ k, Measurable (X k)) (hi : iIndepFun X P)
    (hX : ∀ k, MemLp (X k) 4 P)
    (hBound : ∃ C : ℝ, ∀ k, (∫ ω, X k ω^4 ∂P) ≤ C) :
    let Y := archivedL4CenteredByMeans P X
    IsBigO atTop (fun n => ∫ ω, archivedL4CenteredAverage Y n ω^4 ∂P)
      (fun n : ℕ => 1/(n:ℝ)^2) ∧
    Summable (fun n => ∫ ω, archivedL4CenteredAverage Y n ω^4 ∂P) ∧
    (∀ᵐ ω ∂P, Summable (fun n => archivedL4CenteredAverage Y n ω^4) ∧
      Tendsto (fun n => archivedL4CenteredAverage Y n ω) atTop (𝓝 0)) := by
  let Y := archivedL4CenteredByMeans P X
  have hmY (k : ℕ) : Measurable (Y k) := (hm k).sub measurable_const
  have hiY : iIndepFun Y P := hi.comp (fun k x => x-(∫ ω, X k ω ∂P))
    (fun _ => measurable_id.sub measurable_const)
  have hMem (k : ℕ) : MemLp (Y k) 4 P := (hX k).sub (memLp_const _)
  have hzero (k : ℕ) : (∫ ω, Y k ω ∂P)=0 := by
    dsimp [Y,archivedL4CenteredByMeans]
    rw [integral_sub ((hX k).integrable (by norm_num)) (integrable_const _)]
    simp
  obtain ⟨C,hC⟩ := hBound
  exact archivedL4Centered_corrected_source_theorem Y hmY hiY hMem hzero
    ⟨8*(C+(C+2)^4),fun k => archivedL4Centered_centering_fourth_bound (hX k) C (hC k)⟩
end ProSto.Basics
