import ProSto.Martingales.MandelbrotCascadeFiltration

/-! Exact deterministic construction in exam2025:174–189. The propagation
rule and initial energy uniquely determine the already defined prefix product.
The explicit depth-one and depth-two formulas hold for arbitrary weights,
including zero and signed weights, and do not assert probabilistic hypotheses. -/
noncomputable section
namespace ProSto.Martingales

theorem mandelbrotCascadeConstruction_initial {Ω : Type*}
    (W : List Bool → Ω → ℝ) (root : ℝ) (a : mandelbrotCascadeLevel 0) (ω : Ω) :
    mandelbrotCascadeVertexEnergy W root a ω = root := by
  simp [mandelbrotCascadeVertexEnergy]

/-- The literal recurrence in the source has a unique solution at every vertex. -/
theorem mandelbrotCascadeConstruction_unique {Ω : Type*}
    (W : List Bool → Ω → ℝ) (root : ℝ)
    (E : (k : ℕ) → mandelbrotCascadeLevel k → Ω → ℝ)
    (hzero : ∀ a ω, E 0 a ω = root)
    (hstep : ∀ k (a : mandelbrotCascadeLevel k) b ω,
      E (k+1) (Fin.snoc a b) ω =
        W (List.ofFn (Fin.snoc a b)) ω / 2 * E k a ω) :
    ∀ k a ω, E k a ω = mandelbrotCascadeVertexEnergy W root a ω := by
  intro k
  induction k with
  | zero =>
    intro a ω
    rw [hzero, mandelbrotCascadeConstruction_initial]
  | succ k ih =>
    intro a ω
    have ha : Fin.snoc (Fin.init a) (a (Fin.last k)) = a := Fin.snoc_init_self a
    rw [← ha, hstep, ih, mandelbrotCascadeVertexEnergy_snoc]

/-- Both first-generation displayed formulas, with false/true coding 1/2. -/
theorem mandelbrotCascadeConstruction_depth_one {Ω : Type*}
    (W : List Bool → Ω → ℝ) (root : ℝ) (b : Bool) (ω : Ω) :
    mandelbrotCascadeVertexEnergy W root (Fin.snoc Fin.elim0 b) ω =
      (1/2:ℝ) * W [b] ω * root := by
  rw [mandelbrotCascadeVertexEnergy_snoc, mandelbrotCascadeConstruction_initial]
  simp only [mandelbrotCascadeWord_snoc, List.ofFn_zero, List.nil_append]
  ring

/-- All four second-generation formulas in the printed display. -/
theorem mandelbrotCascadeConstruction_depth_two {Ω : Type*}
    (W : List Bool → Ω → ℝ) (root : ℝ) (b c : Bool) (ω : Ω) :
    mandelbrotCascadeVertexEnergy W root (Fin.snoc (Fin.snoc Fin.elim0 b) c) ω =
      (1/4:ℝ) * W [b,c] ω * W [b] ω * root := by
  rw [mandelbrotCascadeVertexEnergy_snoc, mandelbrotCascadeConstruction_depth_one]
  simp only [mandelbrotCascadeWord_snoc, List.ofFn_zero, List.nil_append,
    List.cons_append, List.nil_append]
  ring

end ProSto.Martingales
