import ProSto.Gaussian.CochranGammaInduction
import ProSto.Gaussian.CochranChiSquareCoordinateSum
import ProSto.Gaussian.CochranSquareNormalFullLaw
import ProSto.Gaussian.CochranGammaConvolutionBetaEvaluation
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# The source chi-square/Gamma induction

Source: `ch-gaussiennes.tex:308–312`. This module connects the independent
coordinate definition of `chiSquareLaw` to additive convolution, then runs the
printed induction using the proved square-normal and Gamma-convolution laws.
It does not use the later Cochran projection argument.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace ProSto.Gaussian

private theorem chiSquareLaw_succ_eq_conv
    (n : ℕ) :
    chiSquareLaw (n + 1) = chiSquareLaw n ∗ standardNormalSquareLaw := by
  let α : Fin (n + 1) → Type := fun _ => ℝ
  let μ : (i : Fin (n + 1)) → Measure (α i) := fun _ => gaussianReal 0 1
  let e : (∀ i : Fin (n + 1), α i) ≃ᵐ
      α (Fin.last n) × (∀ j : Fin n, α ((Fin.last n).succAbove j)) :=
    MeasurableEquiv.piFinSuccAbove α (Fin.last n)
  have hSplit : (Measure.pi μ).map e =
      (gaussianReal 0 1).prod (Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
    simpa [e, μ, α] using
      (MeasureTheory.measurePreserving_piFinSuccAbove μ (Fin.last n)).map_eq
  have hSum : (fun z : (∀ i : Fin (n + 1), ℝ) => ∑ i, z i ^ 2) ∘ e.symm =
      fun p : ℝ × (Fin n → ℝ) => (∑ i : Fin n, p.2 i ^ 2) + p.1 ^ 2 := by
    funext p
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.sum_univ_castSucc]
  let f : ℝ → ℝ := fun x => x ^ 2
  let g : (Fin n → ℝ) → ℝ := fun z => ∑ i : Fin n, z i ^ 2
  have hIndep : (fun p : ℝ × (Fin n → ℝ) => f p.1) ⟂ᵢ[
      (gaussianReal 0 1).prod (Measure.pi fun _ : Fin n => gaussianReal 0 1)]
      (fun p => g p.2) :=
    indepFun_prod (by fun_prop) (by fun_prop)
  have hMapAdd :
      Measure.map (fun p : ℝ × (Fin n → ℝ) => f p.1 + g p.2)
          ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin n => gaussianReal 0 1)) =
        Measure.map (fun p : ℝ × (Fin n → ℝ) => f p.1)
            ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin n => gaussianReal 0 1)) ∗
          Measure.map (fun p : ℝ × (Fin n → ℝ) => g p.2)
            ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin n => gaussianReal 0 1)) := by
    change Measure.map ((fun p : ℝ × (Fin n → ℝ) => f p.1) +
        (fun p => g p.2))
      ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin n => gaussianReal 0 1)) = _
    exact hIndep.map_add_eq_map_conv_map (by fun_prop) (by fun_prop)
  have hSumFun :
      (fun p : ℝ × (Fin n → ℝ) => (∑ i : Fin n, p.2 i ^ 2) + p.1 ^ 2) =
        fun p => f p.1 + g p.2 := by
    funext p
    simp [f, g, add_comm]
  have hSquareMap : Measure.map f (gaussianReal 0 1) = standardNormalSquareLaw := by
    rfl
  have hRestMap : Measure.map g (Measure.pi fun _ : Fin n => gaussianReal 0 1) =
      chiSquareLaw n := by
    symm
    exact chiSquareLaw_eq_product_sum_squares n
  have hMapSplit : (Measure.pi μ).map (fun z => ∑ i, z i ^ 2) =
      ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin n => gaussianReal 0 1)).map
        (fun p => (∑ i : Fin n, p.2 i ^ 2) + p.1 ^ 2) := by
    calc
      (Measure.pi μ).map (fun z => ∑ i, z i ^ 2) =
          ((Measure.pi μ).map e).map
            ((fun z => ∑ i, z i ^ 2) ∘ e.symm) := by
              rw [Measure.map_map (by fun_prop) (by fun_prop)]
              congr 1
              funext z
              simp
      _ = ((gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin n => gaussianReal 0 1)).map
            ((fun z => ∑ i, z i ^ 2) ∘ e.symm) := by rw [hSplit]
      _ = _ := by rw [hSum]
  calc
    chiSquareLaw (n + 1) =
        (Measure.pi μ).map (fun z => ∑ i, z i ^ 2) := by
          simpa [α, μ] using chiSquareLaw_eq_product_sum_squares (n + 1)
    _ = ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin n => gaussianReal 0 1)).map
        (fun p => (∑ i : Fin n, p.2 i ^ 2) + p.1 ^ 2) := hMapSplit
    _ = Measure.map f (gaussianReal 0 1) ∗
        Measure.map g (Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
          calc
            _ = Measure.map (fun p : ℝ × (Fin n → ℝ) => f p.1 + g p.2)
                  ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin n => gaussianReal 0 1)) := by
                    rw [hSumFun]
            _ = Measure.map (fun p : ℝ × (Fin n → ℝ) => f p.1)
                  ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin n => gaussianReal 0 1)) ∗
                Measure.map (fun p => g p.2)
                  ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin n => gaussianReal 0 1)) := hMapAdd
            _ = _ := by
              congr 1
              · calc
                  Measure.map (fun p : ℝ × (Fin n → ℝ) => f p.1)
                      ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin n => gaussianReal 0 1))
                    = Measure.map f (Measure.map Prod.fst
                        ((gaussianReal 0 1).prod
                          (Measure.pi fun _ : Fin n => gaussianReal 0 1))) := by
                          rw [Measure.map_map (by fun_prop) measurable_fst]
                          rfl
                    _ = Measure.map f (gaussianReal 0 1) := by
                          rw [Measure.map_fst_prod]
                          simp
              · calc
                  Measure.map (fun p : ℝ × (Fin n → ℝ) => g p.2)
                      ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin n => gaussianReal 0 1))
                    = Measure.map g (Measure.map Prod.snd
                        ((gaussianReal 0 1).prod
                          (Measure.pi fun _ : Fin n => gaussianReal 0 1))) := by
                          rw [Measure.map_map (by fun_prop) measurable_snd]
                          rfl
                    _ = Measure.map g (Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
                          rw [Measure.map_snd_prod]
                          simp
    _ = chiSquareLaw n ∗ standardNormalSquareLaw := by
          haveI : SFinite (chiSquareLaw n) := by
            rw [← hRestMap]
            infer_instance
          haveI : SFinite standardNormalSquareLaw := by
            rw [← hSquareMap]
            infer_instance
          rw [hRestMap, hSquareMap, Measure.conv_comm]

/-- The sum-of-squares definition of `chiSquareLaw` is the iterated
convolution of the one-coordinate square law. -/
theorem chiSquareLaw_eq_iteratedStandardNormalSquareLaw :
    ∀ d : ℕ, chiSquareLaw d = iteratedStandardNormalSquareLaw d := by
  intro d
  induction d with
  | zero =>
      rw [chiSquareLaw_eq_product_sum_squares 0]
      simp [iteratedStandardNormalSquareLaw]
  | succ n ih =>
      calc
        chiSquareLaw (n + 1) = chiSquareLaw n ∗ standardNormalSquareLaw :=
          chiSquareLaw_succ_eq_conv n
        _ = iteratedStandardNormalSquareLaw n ∗ standardNormalSquareLaw := by rw [ih]
        _ = iteratedStandardNormalSquareLaw (n + 1) := rfl

/-- The source's induction hypotheses are now the proved one-coordinate
square law and the proved Gamma convolution identity. -/
theorem iteratedStandardNormalSquareLaw_eq_gammaInductionTarget_source :
    ∀ n : ℕ, iteratedStandardNormalSquareLaw n = gammaInductionTarget n := by
  intro n
  apply iteratedStandardNormalSquareLaw_eq_gammaInductionTarget
  · change standardNormalSquareLaw = gammaMeasure (1 / 2) (1 / 2)
    exact standardNormalSquareLaw_eq_gammaMeasure
  · intro a ha
    change gammaMeasure a (1 / 2) ∗ gammaMeasure (1 / 2) (1 / 2) =
      gammaMeasure (a + 1 / 2) (1 / 2)
    exact gammaMeasure_conv_eq a (1 / 2) (1 / 2) ha (by norm_num) (by norm_num)

/-- For positive dimension, the source chi-square law is the Gamma law with
shape `d/2` and rate `1/2`. -/
theorem chiSquareLaw_eq_gammaMeasure
    (d : ℕ) (hd : 0 < d) :
    chiSquareLaw d = gammaMeasure ((d : ℝ) / 2) (1 / 2) := by
  rw [chiSquareLaw_eq_iteratedStandardNormalSquareLaw]
  have hTarget := iteratedStandardNormalSquareLaw_eq_gammaInductionTarget_source d
  rw [hTarget]
  simp [gammaInductionTarget, Nat.ne_of_gt hd]

end ProSto.Gaussian
