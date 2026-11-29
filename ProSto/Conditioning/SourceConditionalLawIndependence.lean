import ProSto.Conditioning.ConditionalLawSourceTheorem
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Independence.Basic

/-! Source occurrence `ch-conditionnement.tex:claim-955-157`, lines 955–970.
Independence is equivalent to the conditional kernel being almost everywhere
constant, with that constant equal to the unconditional law of `X`. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProSto.Conditioning

/-- A regular conditional law is almost everywhere the unconditional law of
`X` exactly when `X` and `Y` are independent. -/
theorem source_conditionalLaw_independence_iff_kernel_eq_marginal
    {Ω F E : Type*} [MeasurableSpace Ω] [MeasurableSpace F] [MeasurableSpace E]
    [StandardBorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → E) (Y : Ω → F) (hX : Measurable X) (hY : Measurable Y)
    (K : Kernel F E) [IsMarkovKernel K]
    (hJoint : P.map (fun ω => (Y ω, X ω)) = (P.map Y) ⊗ₘ K) :
    IndepFun X Y P ↔ K =ᵐ[P.map Y] Kernel.const F (P.map X) := by
  have hCompProd : (P.map Y) ⊗ₘ K = (P.map Y) ⊗ₘ Kernel.const F (P.map X) ↔
      K =ᵐ[P.map Y] Kernel.const F (P.map X) := Kernel.compProd_eq_iff
  constructor
  · intro hIndep
    apply hCompProd.mp
    rw [← hJoint, hIndep.symm.map_prod_eq_prod_map_map hY.aemeasurable hX.aemeasurable,
      Measure.compProd_const]
  · intro hKernel
    have hFactor := hCompProd.mpr hKernel
    have hJointProd : P.map (fun ω => (Y ω, X ω)) = (P.map Y).prod (P.map X) := by
      calc
        _ = (P.map Y) ⊗ₘ K := hJoint
        _ = (P.map Y) ⊗ₘ Kernel.const F (P.map X) := hFactor
        _ = (P.map Y).prod (P.map X) := Measure.compProd_const
    exact ((indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable hX.aemeasurable).mpr hJointProd).symm

end ProSto.Conditioning
