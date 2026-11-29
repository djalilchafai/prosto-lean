import ProSto.Martingales.MandelbrotCascadeHigherDepthDependenceSiblings

/-! Intended higher-depth qualification of exam2025:194. The literal
unqualified k=0/1 wording has separately labelled accepted countermodels.
Here every k≥2 actual level contains nonindependent sibling energies;
zero atoms and infinite second moments of primitive weights are permitted. -/
open MeasureTheory ProbabilityTheory
noncomputable section
namespace ProSto.Martingales

theorem mandelbrotCascade_higherDepth_dependence_source
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : List Bool → Ω → ℝ) (hm : ∀ v,Measurable (W v)) (hi : iIndepFun W P)
    (hint : ∀ v,Integrable (W v) P) (hmean : ∀ v,(∫ ω,W v ω ∂P)=1)
    (_hW : ∀ v, 0 ≤ᵐ[P] W v)
    (heq : ∀ v w, v≠[] → w≠[] → IdentDistrib (W v) (W w) P P)
    (hN : ∀ r : ℝ, ¬ (W [false] =ᵐ[P] fun _ => r))
    (root : ℝ) (hr : 0<root) :
    (∀ n : ℕ, 0<n → ∀ a : mandelbrotCascadeLevel n,
      ¬ IndepFun (mandelbrotCascadeVertexEnergy W root (Fin.snoc a false))
        (mandelbrotCascadeVertexEnergy W root (Fin.snoc a true)) P) ∧
    (∀ k : ℕ, 2≤k → ¬ iIndepFun (fun a : mandelbrotCascadeLevel k =>
      mandelbrotCascadeVertexEnergy W root a) P) := by
  have hNv (v : List Bool) (hv : v≠[]) (r : ℝ) : ¬ (W v =ᵐ[P] fun _ => r) :=
    mandelbrotCascade_weight_nonconstant_of_identDistrib P W heq hN v hv r
  have hp (n : ℕ) (hn : 0<n) (a : mandelbrotCascadeLevel n) :=
    mandelbrotCascade_sibling_energies_nonindependent P W hm hi hint hmean hNv root hr.ne' n hn a
  refine ⟨hp,?_⟩
  intro k hk hind
  cases k with
  | zero => omega
  | succ n =>
    have hn : 0<n := by omega
    let a : mandelbrotCascadeLevel n := fun _ => false
    have hne : (Fin.snoc a false : mandelbrotCascadeLevel (n+1)) ≠ Fin.snoc a true := by
      intro he
      have hh := congrFun he (Fin.last n)
      simp only [Fin.snoc_last] at hh
      cases hh
    exact hp n hn a (hind.indepFun hne)

end ProSto.Martingales
