import ProSto.Markov.KolmogorovSourcePaths

/-!
# Source path ratios and construction of a reversible potential

The proof is the course's cocycle construction: compare two paths by
concatenating one with the other's reverse, then extend a path by one edge.
The original finite-cycle/power assumptions will be discharged separately.
-/
open Classical
noncomputable section
namespace ProSto.Markov
variable {E : Type*} {R : E → E → ℝ}

def SourcePositiveCycleIdentity (R : E → E → ℝ) : Prop :=
  ∀ x, ∀ p : SourceCyclePath R x x, p.forward = p.backward

/-- The actual products of two positive paths with the same endpoints have
the same quotient, by applying the source cycle identity to their union. -/
theorem sourceCyclePath_ratio_independent
    (hsym : ∀ x y, 0 < R x y ↔ 0 < R y x)
    (hc : SourcePositiveCycleIdentity R) {x y : E}
    (p q : SourceCyclePath R x y) :
    p.forward / p.backward = q.forward / q.backward := by
  have hh := hc x (p.append (q.reverse hsym))
  rw [SourceCyclePath.forward_append, SourceCyclePath.backward_append,
    SourceCyclePath.forward_reverse, SourceCyclePath.backward_reverse] at hh
  exact (div_eq_div_iff (p.backward_pos hsym).ne' (q.backward_pos hsym).ne').mpr
    (by simpa only [mul_comm] using hh)

/-- The source choice of one positive path from the base state to each x. -/
def sourceCycleChosenPath (hconn : ∀ x y, Nonempty (SourceCyclePath R x y))
    (o x : E) : SourceCyclePath R o x := Classical.choice (hconn o x)

def sourceCyclePotential (hconn : ∀ x y, Nonempty (SourceCyclePath R x y))
    (o x : E) : ℝ :=
  (sourceCycleChosenPath hconn o x).forward / (sourceCycleChosenPath hconn o x).backward

theorem sourceCyclePotential_pos (hsym : ∀ x y, 0 < R x y ↔ 0 < R y x)
    (hconn : ∀ x y, Nonempty (SourceCyclePath R x y)) (o x : E) :
    0 < sourceCyclePotential hconn o x :=
  div_pos (sourceCycleChosenPath hconn o x).forward_pos
    ((sourceCycleChosenPath hconn o x).backward_pos hsym)

theorem sourceCyclePotential_eq_path_ratio
    (hsym : ∀ x y, 0 < R x y ↔ 0 < R y x) (hc : SourcePositiveCycleIdentity R)
    (hconn : ∀ x y, Nonempty (SourceCyclePath R x y))
    (o x : E) (p : SourceCyclePath R o x) :
    sourceCyclePotential hconn o x = p.forward / p.backward :=
  sourceCyclePath_ratio_independent hsym hc _ _

/-- The one-edge extension gives literal detailed balance. Zero edges are
handled using nonnegativity and symmetric support, rather than division. -/
theorem sourceCyclePotential_detailedBalance
    (hnonneg : ∀ x y, 0 ≤ R x y) (hsym : ∀ x y, 0 < R x y ↔ 0 < R y x)
    (hc : SourcePositiveCycleIdentity R)
    (hconn : ∀ x y, Nonempty (SourceCyclePath R x y)) (o : E) :
    ∀ x y, sourceCyclePotential hconn o x * R x y = sourceCyclePotential hconn o y * R y x := by
  intro x y
  by_cases hxy : 0 < R x y
  · let p := sourceCycleChosenPath hconn o x
    let q : SourceCyclePath R x y := .cons hxy (.nil y)
    have hy := sourceCyclePotential_eq_path_ratio hsym hc hconn o y (p.append q)
    rw [SourceCyclePath.forward_append, SourceCyclePath.backward_append] at hy
    simp only [q, SourceCyclePath.forward, SourceCyclePath.backward, mul_one] at hy
    rw [hy]
    change (p.forward / p.backward) * R x y = _
    have hp := (p.backward_pos hsym).ne'
    have hr := ((hsym x y).mp hxy).ne'
    field_simp
  · have hx0 : R x y = 0 := le_antisymm (le_of_not_gt hxy) (hnonneg x y)
    have hy0 : R y x = 0 := by
      apply le_antisymm _ (hnonneg y x)
      exact le_of_not_gt (fun h => hxy ((hsym x y).mpr h))
    rw [hx0, hy0, mul_zero, mul_zero]

/-- Move a reversible mass through the actual positive path products. -/
theorem sourceRealDetailedBalance_path (μ : E → ℝ)
    (hdb : ∀ x y, μ x * R x y = μ y * R y x)
    {x y : E} (p : SourceCyclePath R x y) : μ x * p.forward = μ y * p.backward := by
  induction p with
  | nil => simp [SourceCyclePath.forward, SourceCyclePath.backward]
  | @cons x y z h p ih =>
    simp only [SourceCyclePath.forward, SourceCyclePath.backward]
    calc
      μ x * (R x y * p.forward) = (μ x * R x y) * p.forward := by ring
      _ = (μ y * R y x) * p.forward := by rw [hdb]
      _ = (μ y * p.forward) * R y x := by ring
      _ = (μ z * p.backward) * R y x := by rw [ih]
      _ = μ z * (R y x * p.backward) := by ring

theorem sourcePositiveCycleIdentity_of_detailedBalance (μ : E → ℝ) (hpos : ∀ x, 0 < μ x)
    (hdb : ∀ x y, μ x * R x y = μ y * R y x) : SourcePositiveCycleIdentity R := by
  intro x p
  exact (mul_left_cancel₀ (hpos x).ne') (sourceRealDetailedBalance_path μ hdb p)

/-- Every positive reversible measure is proportional to this potential. -/
theorem sourceRealDetailedBalance_proportional
    (hsym : ∀ x y, 0 < R x y ↔ 0 < R y x)
    (hconn : ∀ x y, Nonempty (SourceCyclePath R x y)) (o : E)
    (μ : E → ℝ) (hdb : ∀ x y, μ x * R x y = μ y * R y x) :
    ∀ x, μ x = μ o * sourceCyclePotential hconn o x := by
  intro x
  let p := sourceCycleChosenPath hconn o x
  have hh := sourceRealDetailedBalance_path μ hdb p
  change μ x = μ o * (p.forward / p.backward)
  have hp := (p.backward_pos hsym).ne'
  rw [← mul_div_assoc]
  exact (eq_div_iff hp).mpr hh.symm

end ProSto.Markov
