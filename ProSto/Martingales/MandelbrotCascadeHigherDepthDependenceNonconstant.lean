import ProSto.Martingales.MandelbrotCascadeFiltration
import ProSto.Martingales.MandelbrotCascadeLevelLaws

/-! Nonconstancy of actual branch energies, using only their derived
conditional expectations and the primitive nonconstancy of the weights. -/
open MeasureTheory ProbabilityTheory
noncomputable section
namespace ProSto.Martingales

theorem mandelbrotCascade_weight_nonconstant_of_identDistrib
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : List Bool → Ω → ℝ)
    (heq : ∀ v w, v ≠ [] → w ≠ [] → IdentDistrib (W v) (W w) P P)
    (hN : ∀ r : ℝ, ¬ (W [false] =ᵐ[P] fun _ => r))
    (v : List Bool) (hv : v≠[]) (r : ℝ) : ¬ (W v =ᵐ[P] fun _ => r) := by
  intro he
  exact hN r ((heq v [false] hv (by decide)).ae_snd
    (measurableSet_eq_fun measurable_id measurable_const) he)

theorem mandelbrotCascade_vertex_nonconstant
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : List Bool → Ω → ℝ) (hm : ∀ v,Measurable (W v)) (hi : iIndepFun W P)
    (hint : ∀ v,Integrable (W v) P) (hmean : ∀ v,(∫ ω,W v ω ∂P)=1)
    (hN : ∀ v, v≠[] → ∀ r : ℝ, ¬ (W v =ᵐ[P] fun _ => r))
    (root : ℝ) (hr : root≠0) (k : ℕ) (hk : 0<k)
    (a : mandelbrotCascadeLevel k) (r : ℝ) :
    ¬ (mandelbrotCascadeVertexEnergy W root a =ᵐ[P] fun _ => r) := by
  induction k generalizing r with
  | zero => omega
  | succ k ih =>
    intro he
    by_cases hk0 : k=0
    · subst k
      have hv : List.ofFn a ≠ [] := by
        intro heq
        have hh := congrArg List.length heq
        simp at hh
      apply hN (List.ofFn a) hv (2*r/root)
      filter_upwards [he] with ω hω
      have hd := mandelbrotCascadeVertexEnergy_depth_one W root a ω
      rw [hω] at hd
      apply (eq_div_iff hr).mpr
      nlinarith
    · have hpos : 0<k := Nat.pos_of_ne_zero hk0
      let F := mandelbrotCascadeFiltration W hm
      have hc := mandelbrotCascadeVertexEnergy_child_condExp P W hm hi hint hmean root k
        (Fin.init a) (a (Fin.last k))
      rw [Fin.snoc_init_self] at hc
      have hec := condExp_congr_ae (m := F k) he
      rw [condExp_const (F.le k) r] at hec
      have hp : mandelbrotCascadeVertexEnergy W root (Fin.init a) =ᵐ[P] fun _ => 2*r := by
        filter_upwards [hc,hec] with ω h1 h2
        linarith
      exact ih hpos (Fin.init a) (2*r) hp

end ProSto.Martingales
