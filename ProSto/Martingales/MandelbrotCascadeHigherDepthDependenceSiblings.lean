import ProSto.Martingales.MandelbrotCascadeHigherDepthDependenceCommonFactor
import ProSto.Martingales.MandelbrotCascadeHigherDepthDependenceNonconstant
import ProSto.Martingales.MandelbrotCascadeSubtreeLaws

/-! Actual sibling energies: their common parent factor and two genuinely
fresh child weights. No output independence or moment contract is supplied. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace ProSto.Martingales

theorem mandelbrotCascade_parent_independent_children
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : List Bool → Ω → ℝ) (hm : ∀ v,Measurable (W v)) (hi : iIndepFun W P)
    (root : ℝ) (n : ℕ) (a : mandelbrotCascadeLevel n) :
    IndepFun (fun ω => mandelbrotCascadeVertexEnergy W root a ω/2)
      (fun ω => (W (List.ofFn (Fin.snoc a false)) ω,W (List.ofFn (Fin.snoc a true)) ω)) P := by
  let S : Set (List Bool) := {v | v≠[] ∧ v.length≤n}
  let T : Set (List Bool) := {List.ofFn (Fin.snoc a false),List.ofFn (Fin.snoc a true)}
  have hd : Disjoint S T := by
    apply disjoint_left.mpr
    intro v hv ht
    have hlen : v.length≤n := hv.2
    rcases ht with ht | ht
    · subst v
      simp at hlen
    · subst v
      simp at hlen
  apply mandelbrotCascade_independent_generated_functionals P W hm hi S T hd
  · exact (mandelbrotCascadeVertexEnergy_measurable_past W hm root n a).div_const 2
  · have hch (b : Bool) : Measurable[mandelbrotCascadeGeneratedSigma W T]
        (W (List.ofFn (Fin.snoc a b))) := by
      apply Measurable.of_comap_le
      apply le_iSup_of_le (List.ofFn (Fin.snoc a b))
      apply le_iSup_of_le (show List.ofFn (Fin.snoc a b) ∈ T by cases b <;> simp [T])
      exact le_rfl
    exact (hch false).prodMk (hch true)

theorem mandelbrotCascade_sibling_energies_nonindependent
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : List Bool → Ω → ℝ) (hm : ∀ v,Measurable (W v)) (hi : iIndepFun W P)
    (hint : ∀ v,Integrable (W v) P) (hmean : ∀ v,(∫ ω,W v ω ∂P)=1)
    (hN : ∀ v, v≠[] → ∀ r : ℝ, ¬ (W v =ᵐ[P] fun _ => r))
    (root : ℝ) (hr : root≠0) (n : ℕ) (hn : 0<n) (a : mandelbrotCascadeLevel n) :
    ¬ IndepFun (mandelbrotCascadeVertexEnergy W root (Fin.snoc a false))
      (mandelbrotCascadeVertexEnergy W root (Fin.snoc a true)) P := by
  let C := fun ω => mandelbrotCascadeVertexEnergy W root a ω/2
  let X := W (List.ofFn (Fin.snoc a false))
  let Y := W (List.ofFn (Fin.snoc a true))
  have hmC : Measurable C :=
    ((mandelbrotCascadeVertexEnergy_measurable_past W hm root n a).mono
      ((mandelbrotCascadeFiltration W hm).le n) le_rfl).div_const 2
  have hiC : Integrable C P :=
    (mandelbrotCascadeVertexEnergy_integrable P W hm hi hint root a).div_const 2
  have hword : List.ofFn (Fin.snoc a false) ≠ List.ofFn (Fin.snoc a true) := by
    intro he
    have hh := congrFun (List.ofFn_injective he) (Fin.last n)
    simp only [Fin.snoc_last] at hh
    cases hh
  have hiXY : IndepFun X Y P := hi.indepFun hword
  have hNC (r : ℝ) : ¬ (C =ᵐ[P] fun _ => r) := by
    intro he
    apply mandelbrotCascade_vertex_nonconstant P W hm hi hint hmean hN root hr n hn a (2*r)
    filter_upwards [he] with ω hω
    dsimp [C] at hω
    linarith
  have hleft : C*X=mandelbrotCascadeVertexEnergy W root (Fin.snoc a false) := by
    funext ω
    simp only [Pi.mul_apply]
    rw [mandelbrotCascadeVertexEnergy_snoc]
    dsimp [C,X]
    ring
  have hright : C*Y=mandelbrotCascadeVertexEnergy W root (Fin.snoc a true) := by
    funext ω
    simp only [Pi.mul_apply]
    rw [mandelbrotCascadeVertexEnergy_snoc]
    dsimp [C,Y]
    ring
  have hh := mandelbrotCascade_commonFactor_nonindependent P C X Y hmC (hm _) (hm _)
    hiC (hint _) (hint _) hiXY (mandelbrotCascade_parent_independent_children P W hm hi root n a)
    (hmean _) (hmean _) hNC
  rwa [hleft,hright] at hh

end ProSto.Martingales
