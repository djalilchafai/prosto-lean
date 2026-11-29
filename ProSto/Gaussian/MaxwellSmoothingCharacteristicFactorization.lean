import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Characteristic function of the smoothed Maxwell variable

Source: `ch-gaussiennes.tex`, proof of `maxwell`, regularization step,
lines 435–440. For independent vectors `X` and `Z`, the source writes
`φ_{X+εZ}(t) = φ_X(t) φ_Z(εt)`. This is the exact characteristic-function
factorization used before identifying the smoothed covariance.

The module proves this identity from independence and the characteristic
function map/smul APIs. It does not prove that the convolution is smooth,
strictly positive, rotation invariant or a product law, nor does it remove
the smoothing parameter.
-/

open MeasureTheory ProbabilityTheory

namespace ProSto.Gaussian

/-- The source characteristic-function identity for the independent smoothing
`X + ε Z` in Maxwell's regularization argument.
-/
theorem maxwell_smoothing_charFun_factorization
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (X Z : Ω → E)
    (hX : AEMeasurable X μ) (hZ : AEMeasurable Z μ)
    (hIndependent : X ⟂ᵢ[μ] Z)
    (ε : ℝ) (t : E) :
    charFun (μ.map (fun ω => X ω + ε • Z ω)) t =
      charFun (μ.map X) t * charFun (μ.map Z) (ε • t) := by
  have hScaled : AEMeasurable (fun ω => ε • Z ω) μ := hZ.const_smul ε
  have hScaledIndependent : X ⟂ᵢ[μ] (fun ω => ε • Z ω) := by
    change X ⟂ᵢ[μ] ((fun z : E => ε • z) ∘ Z)
    exact hIndependent.comp measurable_id (by fun_prop)
  calc
    charFun (μ.map (fun ω => X ω + ε • Z ω)) t =
        charFun (μ.map X) t * charFun (μ.map (fun ω => ε • Z ω)) t :=
      congrFun (hScaledIndependent.charFun_map_fun_add_eq_mul hX hScaled) t
    _ = charFun (μ.map X) t * charFun (μ.map Z) (ε • t) := by
      rw [charFun_map_smul_comp hZ ε t]

end ProSto.Gaussian
