import ProSto.Gaussian.DarmoisSkitovichDirectionalIsolation
import ProSto.Gaussian.DarmoisSkitovichLocalPolynomialCharacterization

/-! An actual original-space local polynomial conclusion in the distinct-ratio
stratum. The finite-difference equation is derived from the original two
independence hypotheses. This intermediate theorem does not replace the
unrestricted Darmois–Skitovich assertion or assume Gaussian characterization. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section
namespace ProSto.Gaussian

theorem darmoisSkitovich_actual_form_log_polynomial {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Fin (n+1) → Ω → ℝ) (hm : ∀ i, AEMeasurable (X i) P)
    (hi : iIndepFun X P) (a b : Fin (n+1) → ℝ)
    (hab : IndepFun (darmoisSkitovichLinearForm a X)
      (darmoisSkitovichLinearForm b X) P)
    (ha : a 0 ≠ 0) (hb : b 0 ≠ 0)
    (hd : ∀ j : Fin n, a 0*b j.succ-b 0*a j.succ ≠ 0) :
    ∃ r > 0, ∃ c : Fin (n+2) → ℝ, ∀ t : ℝ, |t| < r →
      darmoisSkitovichLogModulus (P.map (X 0)) t = ∑ i, c i*t^(i:ℕ) := by
  let f : Fin (n+1) → ℝ → ℝ := fun i => darmoisSkitovichLogModulus (P.map (X i))
  let F : ℝ → ℝ := fun s => ∑ i, f i (a i*s)
  let G : ℝ → ℝ := fun t => ∑ i, f i (b i*t)
  have he : (fun z : ℝ × ℝ => ∑ i, f i (darmoisSkitovichArgument (a i) (b i) z))
      =ᶠ[𝓝 (0,0)] (fun z => F z.1+G z.2) :=
    darmoisSkitovich_actual_local_log_equation P X hm hi a b hab
  have hD := darmoisSkitovich_directional_isolation a b ha hb hd f F G he
  letI : IsProbabilityMeasure (P.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hm 0)).mpr inferInstance
  exact darmoisSkitovich_logModulus_polynomial_of_local_differences (P.map (X 0)) (n+1) hD

end ProSto.Gaussian
