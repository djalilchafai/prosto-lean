import ProSto.Brownian.ItoSourceDeterministicWienerDensity

/-! Original-space equality of the actual deterministic dyadic sums and
accepted Wiener integral, derived from primitive zero-start filtered BM.
No scalar Gaussian-process or Wiener-identification contract is an input. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}

theorem sourceItoFromZeroBrownian (hB : IsSourceFilteredBrownian d P F B) :
    IsSourceFilteredBrownianFromStart d P F B :=
  ⟨hB.adapted,hB.continuous_ae,hB.increment_law,hB.increment_indep⟩

def sourceItoDeterministicDyadicElement (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (T : ℝ≥0) (m : ℕ) (c : ℕ → ℝ) : ItoSourceDyadicElement P F T where
  level := m
  coefficient := fun i _ => c i
  measurable := fun _ => measurable_const
  memLp := fun i => memLp_const (c i)

theorem sourceItoDeterministicDyadicElement_wiener (hB : IsSourceFilteredBrownian d P F B) (j : Fin d)
    (T : ℝ≥0) (m : ℕ) (c : ℕ → ℝ) :
    let hscalar := hB.isEnglishSourceBrownian.zeroStart_coordinate_isBrownianReal hB.zero_ae j
    sourceWienerIntegral P (fun t ω => B t ω j) hscalar
      (sourceItoDeterministicTimeVector (sourceItoDeterministicDyadicStep T m c)
        (sourceItoDeterministicDyadicStep_cadlag T m c) T)=
      (sourceItoDeterministicDyadicElement P F T m c).integralLp (sourceItoFromZeroBrownian hB) j := by
  let hs := hB.isEnglishSourceBrownian.zeroStart_coordinate_isBrownianReal hB.zero_ae j
  change sourceWienerIntegral P (fun t ω => B t ω j) hs _=_
  rw [sourceItoDeterministicDyadicStep_timeVector]
  apply Lp.ext
  have hw := sourceWienerIntegral_actual_step_formula P (fun t ω => B t ω j) hs
    (Finset.range (2^m)) c (itoSourceDyadicGrid T m) (fun i => itoSourceDyadicGrid T m (i+1))
      (fun i _ => itoSourceDyadicGrid_monotone T m (Nat.le_succ i))
  have hi := ((sourceItoDeterministicDyadicElement P F T m c).sum_memLp (sourceItoFromZeroBrownian hB) j).coeFn_toLp
  change ((sourceItoDeterministicDyadicElement P F T m c).integralLp
    (sourceItoFromZeroBrownian hB) j : Ω → ℝ) =ᵐ[P]
      (sourceItoDeterministicDyadicElement P F T m c).sum (B := B) j at hi
  filter_upwards [hw,hi] with ω hw hi
  change sourceWienerIntegral P (fun t ω => B t ω j) hs (sourceItoDeterministicDyadicWiener T m c) ω=_
  unfold sourceItoDeterministicDyadicWiener
  rw [hw,hi]
  rfl

end
end ProSto.Brownian
