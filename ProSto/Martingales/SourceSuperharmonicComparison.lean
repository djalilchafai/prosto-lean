import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Superharmonic functions lie above harmonic functions with the same boundary values

Source: `ch-martingales.tex`, lines 134–139:
“les fonctions surharmoniques sont littéralement sur les fonctions harmoniques,
au sens suivant: si `f` est surharmonique et si `u` est harmonique avec `f=u`
sur `∂D` alors `f ≥ u`, au moins lorsque `f,u ∈ C²(D) ∩ C(D̄)` et `D ⊂ ℝ^d`
borné.”

Conventions: superharmonic means `-Δf ≥ 0` (as the source says at line 144),
harmonic means `Δu = 0`, `D` is a bounded open set of a nonzero
finite-dimensional real inner product space (`ℝ^d`, `d ≥ 1`; for `d = 0` the
only nonempty open set is the whole point, whose boundary is empty, and the
statement degenerates), `C²(D)` is `ContDiffOn ℝ 2 · D`, `C(D̄)` is continuity on
the closure, `∂D` is the topological frontier. Conclusion: `f ≥ u` on `D̄`.

Proof: the weak minimum principle, by perturbation `w - ε‖x‖²` of `w = f - u`
and the second-derivative test at an interior minimum.
-/

open InnerProductSpace Laplacian Filter Set Metric
open scoped Topology InnerProductSpace

namespace ProSto.Martingales

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- At an interior local minimum of a `C²` function, the second derivative in
any direction is nonnegative. -/
private theorem second_deriv_nonneg_of_isLocalMin {w : E → ℝ} {x : E} (hw : ContDiffAt ℝ 2 w x)
    (hmin : IsLocalMin w x) (e : E) : 0 ≤ fderiv ℝ (fderiv ℝ w) x e e := by
  have hlc : Continuous (fun t : ℝ => x + t • e) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hlder : ∀ t : ℝ, HasDerivAt (fun t : ℝ => x + t • e) e t := fun t => by
    have := ((hasDerivAt_id t).smul_const e).const_add x
    simpa using this
  have hmin' : IsLocalMin w (x + (0 : ℝ) • e) := by simpa using hmin
  have hφmin : IsLocalMin (fun t : ℝ => w (x + t • e)) 0 :=
    hmin'.comp_continuous (g := fun t : ℝ => x + t • e) hlc.continuousAt
  have htend : Tendsto (fun t : ℝ => x + t • e) (𝓝 0) (𝓝 x) := by
    have := hlc.tendsto 0
    simpa using this
  have hev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 w y := hw.eventually (by simp)
  have hev' : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 w (x + t • e) := htend.eventually hev
  have hderφ : deriv (fun t : ℝ => w (x + t • e)) =ᶠ[𝓝 0]
      fun t => fderiv ℝ w (x + t • e) e := by
    filter_upwards [hev'] with t ht
    have hd : DifferentiableAt ℝ w (x + t • e) := ht.differentiableAt (by norm_num)
    exact (hd.hasFDerivAt.comp_hasDerivAt t (hlder t)).deriv
  have hfd : DifferentiableAt ℝ (fderiv ℝ w) x :=
    (hw.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hψder : HasDerivAt (fun t : ℝ => fderiv ℝ w (x + t • e) e)
      (fderiv ℝ (fderiv ℝ w) x e e) 0 := by
    have hfd' : HasFDerivAt (fderiv ℝ w) (fderiv ℝ (fderiv ℝ w) x) (x + (0 : ℝ) • e) := by
      simpa using hfd.hasFDerivAt
    have h1 := hfd'.comp_hasDerivAt (0 : ℝ) (hlder 0)
    have h2 := h1.clm_apply (hasDerivAt_const (0 : ℝ) e)
    simpa using h2
  have hφ0 : deriv (fun t : ℝ => w (x + t • e)) 0 = 0 := by
    rw [hderφ.eq_of_nhds]
    simp only [zero_smul, add_zero]
    rw [hmin.fderiv_eq_zero]; rfl
  have hφ2 : deriv (deriv (fun t : ℝ => w (x + t • e))) 0 = fderiv ℝ (fderiv ℝ w) x e e := by
    rw [hderφ.deriv_eq]; exact hψder.deriv
  by_contra hneg
  push Not at hneg
  have hφc : ContinuousAt (fun t : ℝ => w (x + t • e)) 0 :=
    ContinuousAt.comp (g := w) (by simpa using hw.continuousAt) hlc.continuousAt
  have hmax : IsLocalMax (fun t : ℝ => w (x + t • e)) 0 :=
    isLocalMax_of_deriv_deriv_neg (by rw [hφ2]; exact hneg) hφ0 hφc
  have hconst : (fun t : ℝ => w (x + t • e)) =ᶠ[𝓝 0] fun _ => w (x + (0 : ℝ) • e) := by
    filter_upwards [hmax, hφmin] with t h1 h2
    exact le_antisymm h1 h2
  have h3 : deriv (deriv (fun t : ℝ => w (x + t • e))) 0 = 0 := by
    have hd := hconst.deriv
    rw [hd.deriv_eq]; simp
  linarith [hφ2 ▸ h3]

/-- At an interior local minimum of a `C²` function, `Δw ≥ 0`. -/
private theorem laplacian_nonneg_of_isLocalMin {w : E → ℝ} {x : E} (hw : ContDiffAt ℝ 2 w x)
    (hmin : IsLocalMin w x) : 0 ≤ Δ w x := by
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis w (stdOrthonormalBasis ℝ E)) x]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [iteratedFDeriv_two_apply]
  simpa using second_deriv_nonneg_of_isLocalMin hw hmin (stdOrthonormalBasis ℝ E i)

/-- `Δ(c‖x‖²) = 2c · dim E`. -/
private theorem laplacian_const_mul_norm_sq (c : ℝ) (x : E) :
    Δ (fun y : E => c * ‖y‖ ^ 2) x = 2 * c * (Module.finrank ℝ E) := by
  set v := stdOrthonormalBasis ℝ E
  have hfd : fderiv ℝ (fun y : E => c * ‖y‖ ^ 2) =
      fun y => (c • (2 : ℝ) • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)) y := by
    funext y
    rw [((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul c).fderiv]
    ext z; simp
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis _ v) x]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hfd, ContinuousLinearMap.fderiv]
  have h1 : ∀ i, (c • (2 : ℝ) • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)) (v i) (v i) = 2 * c := by
    intro i
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    rw [real_inner_self_eq_norm_sq, v.orthonormal.1 i]; ring
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Lines 134–139: if `f` is superharmonic (`-Δf ≥ 0`) and `u` harmonic
(`Δu = 0`) on a bounded open set `D ⊂ ℝ^d`, with `f, u ∈ C²(D) ∩ C(D̄)` and
`f = u` on `∂D`, then `f ≥ u` (on `D̄`, in particular on `D`). -/
theorem source_superharmonic_above_harmonic [Nontrivial E] (D : Set E) (hDo : IsOpen D)
    (hDb : Bornology.IsBounded D) (f u : E → ℝ)
    (hf : ContDiffOn ℝ 2 f D) (hu : ContDiffOn ℝ 2 u D)
    (hfc : ContinuousOn f (closure D)) (huc : ContinuousOn u (closure D))
    (hsuper : ∀ x ∈ D, 0 ≤ -(Δ f) x) (hharm : ∀ x ∈ D, (Δ u) x = 0)
    (hbd : ∀ x ∈ frontier D, f x = u x) :
    ∀ x ∈ closure D, u x ≤ f x := by
  set w : E → ℝ := f - u with hw
  have hwc : ContinuousOn w (closure D) := hfc.sub huc
  have hwC2 : ∀ x ∈ D, ContDiffAt ℝ 2 w x := fun x hx =>
    (hf.contDiffAt (hDo.mem_nhds hx)).sub (hu.contDiffAt (hDo.mem_nhds hx))
  have hwlap : ∀ x ∈ D, Δ w x ≤ 0 := fun x hx => by
    rw [hw, ContDiffAt.laplacian_sub (hf.contDiffAt (hDo.mem_nhds hx))
      (hu.contDiffAt (hDo.mem_nhds hx)), hharm x hx]
    linarith [hsuper x hx]
  have hwbd : ∀ x ∈ frontier D, w x = 0 := fun x hx => by simp [hw, hbd x hx]
  have hcl : closure D = D ∪ frontier D := by
    rw [closure_eq_interior_union_frontier, hDo.interior_eq]
  have hK : IsCompact (closure D) := hDb.isCompact_closure
  obtain ⟨R, hR⟩ := hDb.closure.subset_closedBall 0
  intro x0 hx0
  by_contra hlt
  push Not at hlt
  have hw0 : w x0 < 0 := by simp [hw]; linarith
  set ε : ℝ := -(w x0) / (2 * (R ^ 2 + 1)) with hε
  have hε0 : 0 < ε := div_pos (by linarith) (by positivity)
  set q : E → ℝ := fun y => ε * ‖y‖ ^ 2 with hq
  set we : E → ℝ := w - q with hwe
  have hwec : ContinuousOn we (closure D) :=
    hwc.sub ((continuous_const.mul (continuous_norm.pow 2)).continuousOn)
  obtain ⟨x1, hx1, hmin⟩ := hK.exists_isMinOn ⟨x0, hx0⟩ hwec
  have hnormR : ∀ y ∈ closure D, ‖y‖ ^ 2 ≤ R ^ 2 + 1 := fun y hy => by
    have h := hR hy
    rw [mem_closedBall, dist_zero_right] at h
    nlinarith [norm_nonneg y]
  have hqle : ∀ y ∈ closure D, q y ≤ -(w x0) / 2 := fun y hy => by
    simp only [hq, hε]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have := hnormR y hy
    nlinarith
  have hx1D : x1 ∈ D := by
    rcases (hcl ▸ hx1 : x1 ∈ D ∪ frontier D) with h | h
    · exact h
    · exfalso
      have h1 : we x1 ≤ we x0 := hmin hx0
      have h2 : we x0 ≤ w x0 := by
        simp only [hwe, Pi.sub_apply, hq]; nlinarith [norm_nonneg x0, sq_nonneg ‖x0‖]
      have h3 : we x1 = -q x1 := by simp [hwe, hwbd x1 h]
      have h4 := hqle x1 hx1
      linarith
  have hloc : IsLocalMin we x1 :=
    hmin.isLocalMin (mem_of_superset (hDo.mem_nhds hx1D) subset_closure)
  have hqC2 : ContDiffAt ℝ 2 q x1 := (contDiff_const.mul (contDiff_norm_sq ℝ)).contDiffAt
  have hlap1 : 0 ≤ Δ we x1 := laplacian_nonneg_of_isLocalMin ((hwC2 x1 hx1D).sub hqC2) hloc
  rw [hwe, ContDiffAt.laplacian_sub (hwC2 x1 hx1D) hqC2, hq, laplacian_const_mul_norm_sq] at hlap1
  have hdim : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos
  have := hwlap x1 hx1D
  nlinarith

end ProSto.Martingales
