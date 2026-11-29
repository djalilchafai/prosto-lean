import ProSto.Brownian.BrownianSourceScalarExistence
import ProSto.Brownian.DonskerFullSourceTheorem

/-! The two mathematical constructions introduced at French lines 1291–1301. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal InnerProductSpace BoundedContinuousFunction

namespace ProSto.Brownian

/-- On the concrete normal product, each value of the constructed continuous
Brownian motion is represented by the L² sum of centered orthonormal normals. -/
theorem construction_intro_orthogonal_series :
    let P := preBrownianNormalProduct
    let X := fun n (ω : PreBrownianNormalSample) => ω n
    let Z := preBrownianNormalLp P X preBrownianNormalProduct_law
    let B := brownianSourceScalarModel
    IsBrownianReal B P ∧ (∀ ω, Continuous (fun t => B t ω)) ∧
      iIndepFun X P ∧ (∀ n, HasLaw (X n) (gaussianReal 0 1) P ∧ P[X n] = 0) ∧
      Orthonormal ℝ Z ∧ ∀ t : ℝ≥0,
        let f := actualHilbertSequenceEmbedding ActualBrownianHilbert (brownianTimeVector t)
        ∃ L : Lp ℝ 2 P, HasSum (fun n => inner ℝ f (preBrownianSequenceBasis n) • Z n) L ∧
          (L : PreBrownianNormalSample → ℝ) =ᵐ[P] B t := by
  refine ⟨brownianSourceScalarModel_isBrownian,brownianSourceScalarModel_modification.continuous,
    preBrownianNormalProduct_independent,fun n => ⟨preBrownianNormalProduct_law n,?_⟩,
    preBrownianNormalLp_orthonormal _ _ _ preBrownianNormalProduct_independent,?_⟩
  · rw [(preBrownianNormalProduct_law n).integral_eq,integral_id_gaussianReal]
  · intro t
    refine ⟨actualHilbertGaussianIsometry ActualBrownianHilbert (brownianTimeVector t),
      preBrownianHilbertSeries_hasSum _ _ _ preBrownianSequenceBasis preBrownianNormalProduct_independent _,?_⟩
    exact (brownianSourceJuxtaposition_eq_indicator t).symm.trans
      (brownianSourceScalarModel_modification.ae_eq t).symm

/-- Finite-variance centered iid walks approximate the full Wiener path law.
Expectations of any bounded continuous path observable are computed on the
original random-walk sampling space. -/
theorem construction_intro_random_walk {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X P)
    (heq : ∀ n, IdentDistrib (X n) (X 0) P P) (hL2 : MemLp (X 0) 2 P)
    (hc : P[X 0] = 0) (hv : 0 < Var[X 0; P]) :
    let v := Var[X 0; P]
    IsBrownianReal (fun t (w : C(ℝ≥0, ℝ)) => w t) donskerWienerMeasure ∧
      Tendsto (donskerTrajectoryLaw P X hm v) atTop (𝓝 donskerWienerMeasure.toProbabilityMeasure) ∧
      ∀ F : C(ℝ≥0, ℝ) →ᵇ ℝ, Tendsto (fun n => ∫ ω, F (donskerPath X v n ω) ∂P)
        atTop (𝓝 (∫ w, F w ∂donskerWienerMeasure)) := by
  have h := donsker_trajectory_weak_convergence P X hm hi heq hL2 hc hv
  refine ⟨donskerWiener_isBrownian,h,fun F => ?_⟩
  have htest := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h F
  apply htest.congr'
  apply Eventually.of_forall
  intro n
  exact integral_map (donskerPath_measurable X hm _ n).aemeasurable F.continuous.aestronglyMeasurable

/-- An explicit implementation in law using the coordinate draws of the countable
standard-normal product, with normalization √n. -/
theorem construction_intro_gaussian_walk :
    let P := preBrownianNormalProduct
    let X := fun n (ω : PreBrownianNormalSample) => ω n
    (∀ n t ω, donskerWalk X 1 n t ω =
      ((∑ k ∈ Finset.range ⌊(n : ℝ)*(t : ℝ)⌋₊, X k ω) +
        ((n : ℝ)*(t : ℝ) - ⌊(n : ℝ)*(t : ℝ)⌋₊) * X ⌊(n : ℝ)*(t : ℝ)⌋₊ ω) /
        Real.sqrt (n : ℝ)) ∧
      Tendsto (donskerTrajectoryLaw P X (fun n => measurable_pi_apply n) 1) atTop
        (𝓝 donskerWienerMeasure.toProbabilityMeasure) ∧
      ∀ F : C(ℝ≥0, ℝ) →ᵇ ℝ, Tendsto (fun n => ∫ ω, F (donskerPath X 1 n ω) ∂P)
        atTop (𝓝 (∫ w, F w ∂donskerWienerMeasure)) := by
  let X := fun n (ω : PreBrownianNormalSample) => ω n
  have law := preBrownianNormalProduct_law
  have hvar : Var[X 0; preBrownianNormalProduct] = 1 := by
    rw [(law 0).variance_eq,variance_id_gaussianReal]
    rfl
  have h := construction_intro_random_walk preBrownianNormalProduct X (fun n => measurable_pi_apply n)
    preBrownianNormalProduct_independent
    (fun n => ⟨(law n).aemeasurable,(law 0).aemeasurable,(law n).map_eq.trans (law 0).map_eq.symm⟩)
    (law 0).hasGaussianLaw.memLp_two (by rw [(law 0).integral_eq,integral_id_gaussianReal])
    (hvar.symm ▸ zero_lt_one)
  dsimp only at h
  rw [hvar] at h
  exact ⟨by simpa using donskerWalk_formula X 1,h.2⟩

end ProSto.Brownian
