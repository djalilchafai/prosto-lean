import Mathlib

/-!
# Heine's uniform-continuity step for periodic tests

Source: `ch-rappels.tex`, proof that convergence in probability implies
convergence in law, lines 329–332. For the periodic branch, a positive period
reduces nearby pairs to a fixed compact interval; Heine–Cantor on that interval
provides the required distance modulus. This module proves only uniform
continuity and its explicit ε–δ form, not a convergence-in-law result.
-/

namespace ProSto.Basics

/-- A continuous function on `ℝ` with positive period is uniformly
continuous. The proof translates a nearby pair by one common integer multiple
of the period into the compact interval `[-1, c+1]`, then applies Heine–Cantor
there. -/
theorem periodic_continuous_uniformContinuous
    (f : ℝ → ℝ) (c : ℝ) (hc : 0 < c)
    (hperiod : Function.Periodic f c) (hf : Continuous f) :
    UniformContinuous f := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  let K : Set ℝ := Set.Icc (-1) (c + 1)
  have hKcompact : IsCompact K := by
    simpa [K] using isCompact_Icc
  have hKuc : UniformContinuousOn f K :=
    hKcompact.uniformContinuousOn_of_continuous (by
      simpa [K] using hf.continuousOn)
  obtain ⟨δ₀, hδ₀, hmod⟩ :=
    Metric.uniformContinuousOn_iff.mp hKuc ε hε
  let δ : ℝ := min δ₀ 1 / 2
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  refine ⟨δ, hδ, ?_⟩
  intro x y hxy
  obtain ⟨k, hkBounds, _hkUnique⟩ := existsUnique_zsmul_near_of_pos' hc x
  rcases hkBounds with ⟨hkLower, hkUpper⟩
  let x' : ℝ := x - k • c
  let y' : ℝ := y - k • c
  have hx'lower : 0 ≤ x' := by simpa [x'] using hkLower
  have hx'upper : x' < c := by simpa [x'] using hkUpper
  have hdelta_le_one : δ ≤ 1 := by
    dsimp [δ]
    have : min δ₀ 1 ≤ 1 := min_le_right _ _
    linarith
  have hdelta_lt_delta0 : δ < δ₀ := by
    dsimp [δ]
    have : min δ₀ 1 ≤ δ₀ := min_le_left _ _
    linarith
  have hxyAbs : |x - y| < δ := by simpa [Real.dist_eq] using hxy
  have hdist' : |x' - y'| ≤ δ := by
    dsimp [x', y']
    calc
      |(x - k • c) - (y - k • c)| = |x - y| := by ring_nf
      _ ≤ δ := le_of_lt hxyAbs
  have hy'lower : -1 ≤ y' := by
    have hupp : x' - y' ≤ δ := (abs_le.mp hdist').2
    calc
      -1 ≤ x' - δ := by linarith [hx'lower, hdelta_le_one]
      _ ≤ y' := by linarith [hupp]
  have hy'upper : y' ≤ c + 1 := by
    have hlow : -δ ≤ x' - y' := (abs_le.mp hdist').1
    calc
      y' ≤ x' + δ := by linarith [hlow]
      _ ≤ c + 1 := by linarith [hx'upper, hdelta_le_one]
  have hxK : x' ∈ K := by
    simp only [K, Set.mem_Icc]
    constructor <;> linarith [hx'lower, hx'upper]
  have hyK : y' ∈ K := by
    simp only [K, Set.mem_Icc]
    exact ⟨hy'lower, hy'upper⟩
  have hclose : dist x' y' < δ₀ := by
    rw [Real.dist_eq]
    exact lt_of_le_of_lt hdist' hdelta_lt_delta0
  have hvalues : dist (f x') (f y') < ε := hmod x' hxK y' hyK hclose
  have hxperiod : f x' = f x := hperiod.sub_zsmul_eq k
  have hyperiod : f y' = f y := hperiod.sub_zsmul_eq k
  rw [← hxperiod, ← hyperiod]
  rw [Real.dist_eq] at hvalues ⊢
  exact hvalues

/-- Given `ε>0`, continuous periodicity supplies an explicit positive `δ`
such that all pairs within `δ` have function values within `ε`. -/
theorem periodic_continuous_uniform_modulus
    (f : ℝ → ℝ) (c : ℝ) (hc : 0 < c)
    (hperiod : Function.Periodic f c) (hf : Continuous f)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : ℝ, |x - y| ≤ δ → |f x - f y| ≤ ε := by
  obtain ⟨δ, hδ, hmod⟩ :=
    Metric.uniformContinuous_iff_le.mp
      (periodic_continuous_uniformContinuous f c hc hperiod hf) ε hε
  exact ⟨δ, hδ, fun x y hxy => by simpa only [Real.dist_eq] using hmod hxy⟩

end ProSto.Basics
