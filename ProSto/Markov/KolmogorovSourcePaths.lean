import ProSto.Markov.ReversibleFinitePathWeights

/-!
# Typed positive paths for the source Kolmogorov cycle proof

The construction keeps the actual edge products. Zero-length paths are
included for concatenation; their cycle identity is the empty-product tautology.
-/
open Classical
noncomputable section
namespace ProSto.Markov
variable {E : Type*}

inductive SourceCyclePath (R : E → E → ℝ) : E → E → Type _ where
  | nil (x : E) : SourceCyclePath R x x
  | cons {x y z : E} (positive : 0 < R x y) (tail : SourceCyclePath R y z) :
      SourceCyclePath R x z

namespace SourceCyclePath
variable {R : E → E → ℝ}

def length {x y : E} : SourceCyclePath R x y → ℕ
  | .nil _ => 0
  | .cons _ p => p.length + 1

def forward {x y : E} : SourceCyclePath R x y → ℝ
  | .nil _ => 1
  | .cons (x := x) (y := y) _ p => R x y * p.forward

def backward {x y : E} : SourceCyclePath R x y → ℝ
  | .nil _ => 1
  | .cons (x := x) (y := y) _ p => R y x * p.backward

def append {x y z : E} : SourceCyclePath R x y → SourceCyclePath R y z → SourceCyclePath R x z
  | .nil _, q => q
  | .cons h p, q => .cons h (p.append q)

def reverse (hsym : ∀ x y, 0 < R x y ↔ 0 < R y x)
    {x y : E} : SourceCyclePath R x y → SourceCyclePath R y x
  | .nil x => .nil x
  | .cons h p => p.reverse hsym |>.append (.cons (hsym _ _ |>.mp h) (.nil _))

theorem forward_pos {x y : E} (p : SourceCyclePath R x y) : 0 < p.forward := by
  induction p with
  | nil => exact zero_lt_one
  | cons h _ ih => exact mul_pos h ih

theorem backward_pos (hsym : ∀ x y, 0 < R x y ↔ 0 < R y x)
    {x y : E} (p : SourceCyclePath R x y) : 0 < p.backward := by
  induction p with
  | nil => exact zero_lt_one
  | cons h _ ih => exact mul_pos ((hsym _ _).mp h) ih

theorem forward_append {x y z : E} (p : SourceCyclePath R x y) (q : SourceCyclePath R y z) :
    (p.append q).forward = p.forward * q.forward := by
  induction p with
  | nil => simp [append, forward]
  | cons h p ih => simp only [append, forward, ih, mul_assoc]

theorem backward_append {x y z : E} (p : SourceCyclePath R x y) (q : SourceCyclePath R y z) :
    (p.append q).backward = p.backward * q.backward := by
  induction p with
  | nil => simp [append, backward]
  | cons h p ih => simp only [append, backward, ih, mul_assoc]

theorem forward_reverse (hsym : ∀ x y, 0 < R x y ↔ 0 < R y x)
    {x y : E} (p : SourceCyclePath R x y) : (p.reverse hsym).forward = p.backward := by
  induction p with
  | nil => rfl
  | cons h p ih => simp only [reverse, forward_append, forward, ih, backward]; ring

theorem backward_reverse (hsym : ∀ x y, 0 < R x y ↔ 0 < R y x)
    {x y : E} (p : SourceCyclePath R x y) : (p.reverse hsym).backward = p.forward := by
  induction p with
  | nil => rfl
  | cons h p ih => simp only [reverse, backward_append, backward, ih, forward]; ring

/-- Vertex sequence, continued constantly after its terminal point. -/
def verticesNat {x y : E} : SourceCyclePath R x y → ℕ → E
  | .nil x, _ => x
  | .cons (x := x) _ _, 0 => x
  | .cons _ p, k+1 => p.verticesNat k

def vertices {x y : E} (p : SourceCyclePath R x y) : Fin (p.length + 1) → E :=
  fun i => p.verticesNat i.val

theorem vertices_first {x y : E} (p : SourceCyclePath R x y) : p.vertices 0 = x := by
  cases p <;> rfl

theorem vertices_last {x y : E} (p : SourceCyclePath R x y) :
    p.vertices (Fin.last p.length) = y := by
  induction p with
  | nil => rfl
  | cons h p ih => exact ih

theorem forward_eq_vertex_product {x y : E} (p : SourceCyclePath R x y) :
    p.forward = ∏ i : Fin p.length, R (p.vertices i.castSucc) (p.vertices i.succ) := by
  induction p with
  | nil x =>
    change (1 : ℝ) = ∏ i : Fin 0, _
    simp
  | @cons x y z h p ih =>
    change R x y * p.forward = ∏ i : Fin (p.length + 1), _
    rw [Fin.prod_univ_succ]
    simp only [vertices, length, Fin.val_succ, Fin.val_castSucc, Fin.val_zero, verticesNat]
    have h0 : p.verticesNat 0 = y := by
      simpa only [vertices, Fin.val_zero] using p.vertices_first
    rw [h0]
    simpa only [vertices, Fin.val_castSucc, Fin.val_succ] using congrArg (fun a => R x y * a) ih

theorem backward_eq_vertex_product {x y : E} (p : SourceCyclePath R x y) :
    p.backward = ∏ i : Fin p.length, R (p.vertices i.succ) (p.vertices i.castSucc) := by
  induction p with
  | nil x =>
    change (1 : ℝ) = ∏ i : Fin 0, _
    simp
  | @cons x y z h p ih =>
    change R y x * p.backward = ∏ i : Fin (p.length + 1), _
    rw [Fin.prod_univ_succ]
    simp only [vertices, length, Fin.val_succ, Fin.val_castSucc, Fin.val_zero, verticesNat]
    have h0 : p.verticesNat 0 = y := by
      simpa only [vertices, Fin.val_zero] using p.vertices_first
    rw [h0]
    simpa only [vertices, Fin.val_castSucc, Fin.val_succ] using congrArg (fun a => R y x * a) ih

end SourceCyclePath
end ProSto.Markov
