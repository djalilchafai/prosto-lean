import Mathlib

/-! Corrected companion to archived ch-rappels.tex495–501.
The additional hypothesis E[X_n]=0 is essential. This stage expands actual
second and fourth powers and factors their mixed terms by independence.
It assumes neither a moment bound for sums nor a convergence conclusion. -/
open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Basics
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

def archivedL4CenteredSum (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n, X (k+1) ω

def archivedL4CenteredAverage (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  archivedL4CenteredSum X n ω / (n:ℝ)

theorem archivedL4Centered_integrable_pow {Y : Ω → ℝ} (hY : MemLp Y 4 P)
    (k : ℕ) (hk : k ≤ 4) : Integrable (fun ω => Y ω ^ k) P := by
  have hl : MemLp Y (k : ℝ≥0∞) P := hY.mono_exponent (by exact_mod_cast hk)
  have hi := hl.integrable_norm_pow'
  apply hi.mono' (hY.aestronglyMeasurable.pow k)
  filter_upwards [] with ω
  simp [Real.norm_eq_abs,abs_pow]

theorem archivedL4Centered_independent_power_terms {U V : Ω → ℝ}
    (hU : MemLp U 4 P) (hV : MemLp V 4 P) (hI : IndepFun U V P)
    (a b : ℕ) (ha : a ≤ 4) (hb : b ≤ 4) :
    Integrable (fun ω => U ω ^ a * V ω ^ b) P ∧
    (∫ ω, U ω ^ a * V ω ^ b ∂P) =
      (∫ ω, U ω ^ a ∂P) * (∫ ω, V ω ^ b ∂P) := by
  have hh : IndepFun (fun ω => U ω ^ a) (fun ω => V ω ^ b) P :=
    hI.comp (measurable_id.pow_const a) (measurable_id.pow_const b)
  exact ⟨hh.integrable_mul (archivedL4Centered_integrable_pow hU a ha)
      (archivedL4Centered_integrable_pow hV b hb),
    hh.integral_fun_mul_eq_mul_integral (hU.aestronglyMeasurable.pow a)
      (hV.aestronglyMeasurable.pow b)⟩

theorem archivedL4Centered_integral_add {U V : Ω → ℝ}
    (hU : Integrable U P) (hV : Integrable V P) :
    (∫ ω, U ω+V ω ∂P) = (∫ ω, U ω ∂P)+(∫ ω, V ω ∂P) := by
  convert! integral_add hU hV using 1

theorem archivedL4Centered_add_second_moment {U V : Ω → ℝ}
    (hU : MemLp U 4 P) (hV : MemLp V 4 P) (hI : IndepFun U V P)
    (hU0 : (∫ ω, U ω ∂P) = 0) (hV0 : (∫ ω, V ω ∂P) = 0) :
    (∫ ω, (U ω+V ω)^2 ∂P) =
      (∫ ω, U ω^2 ∂P)+(∫ ω, V ω^2 ∂P) := by
  have hiU := archivedL4Centered_integrable_pow hU 2 (by omega)
  have hiV := archivedL4Centered_integrable_pow hV 2 (by omega)
  have hh := archivedL4Centered_independent_power_terms hU hV hI 1 1 (by omega) (by omega)
  have he : (fun ω => (U ω+V ω)^2) =
      fun ω => U ω^2 + 2*(U ω*V ω) + V ω^2 := by funext ω;ring
  erw [he,archivedL4Centered_integral_add (hiU.add (by simpa using hh.1.const_mul 2)) hiV,
    archivedL4Centered_integral_add hiU (by simpa using hh.1.const_mul 2), integral_const_mul]
  have hz : (∫ ω, U ω*V ω ∂P)=0 := by simpa [hU0,hV0] using hh.2
  rw [hz]
  ring

theorem archivedL4Centered_add_fourth_moment {U V : Ω → ℝ}
    (hU : MemLp U 4 P) (hV : MemLp V 4 P) (hI : IndepFun U V P)
    (hU0 : (∫ ω, U ω ∂P) = 0) (hV0 : (∫ ω, V ω ∂P) = 0) :
    (∫ ω, (U ω+V ω)^4 ∂P) =
      (∫ ω, U ω^4 ∂P) + 6*(∫ ω, U ω^2 ∂P)*(∫ ω, V ω^2 ∂P) +
        (∫ ω, V ω^4 ∂P) := by
  have h40 := archivedL4Centered_integrable_pow hU 4 (by omega)
  have h04 := archivedL4Centered_integrable_pow hV 4 (by omega)
  have h31 := archivedL4Centered_independent_power_terms hU hV hI 3 1 (by omega) (by omega)
  have h22 := archivedL4Centered_independent_power_terms hU hV hI 2 2 (by omega) (by omega)
  have h13 := archivedL4Centered_independent_power_terms hU hV hI 1 3 (by omega) (by omega)
  have he : (fun ω => (U ω+V ω)^4) =
      fun ω => U ω^4+4*(U ω^3*V ω)+6*(U ω^2*V ω^2)+4*(U ω*V ω^3)+V ω^4 := by
    funext ω;ring
  have h31i : Integrable (fun ω => U ω^3*V ω) P := by simpa using h31.1
  have h13i : Integrable (fun ω => U ω*V ω^3) P := by simpa using h13.1
  have hz31 : (∫ ω, U ω^3*V ω ∂P)=0 := by simpa [hV0] using h31.2
  have hz13 : (∫ ω, U ω*V ω^3 ∂P)=0 := by simpa [hU0] using h13.2
  erw [he,archivedL4Centered_integral_add (((h40.add (h31i.const_mul 4)).add (h22.1.const_mul 6)).add
    (h13i.const_mul 4)) h04,
    archivedL4Centered_integral_add ((h40.add (h31i.const_mul 4)).add (h22.1.const_mul 6)) (h13i.const_mul 4),
    archivedL4Centered_integral_add (h40.add (h31i.const_mul 4)) (h22.1.const_mul 6),
    archivedL4Centered_integral_add h40 (h31i.const_mul 4)]
  simp only [integral_const_mul,hz31,hz13,h22.2,mul_zero,add_zero]
  ring
end ProSto.Basics
