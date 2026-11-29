import ProSto.Brownian.ItoSourceDeterministicDyadicIntegral

/-! Completed Wiener identification on the actual deterministic càdlàg
source domain. The ordinary finite-horizon function is represented in the
accepted Wiener Hilbert space and both completed integrals arise from the
same actual deterministic dyadic sums on the original Brownian space.
No desired approximation, Gaussianity or identification contract is input. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section

/-- The completed finite-horizon source Itô integral of a deterministic
càdlàg integrand is exactly the accepted Wiener integral of its actual
finite-horizon time function, on the same original probability space. -/
theorem sourceIto_deterministic_cadlag_Wiener
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsSourceFilteredBrownian d P F B) (j : Fin d)
    (h : ℝ≥0 → ℝ) (hc : IsCadlag h) (T : ℝ≥0) :
    let hscalar := hB.isEnglishSourceBrownian.zeroStart_coordinate_isBrownianReal hB.zero_ae j
    sourceItoIntegralLp (sourceItoFromZeroBrownian hB) j (sourceItoDeterministicProcess h)
      (sourceItoDeterministicProcess_adapted F h) (sourceItoDeterministicProcess_cadlag P h hc) T
      (sourceItoDeterministicProcess_finite_energy P h hc T)=
        sourceWienerIntegral P (fun t ω => B t ω j) hscalar (sourceItoDeterministicTimeVector h hc T) := by
  classical
  let hS := sourceItoFromZeroBrownian hB
  let hscalar := hB.isEnglishSourceBrownian.zeroStart_coordinate_isBrownianReal hB.zero_ae j
  let HD : ℝ≥0 → Ω → ℝ := sourceItoDeterministicProcess h
  let hD := sourceItoDeterministicProcess_adapted F h
  let hDc := sourceItoDeterministicProcess_cadlag P h hc
  let hDE := sourceItoDeterministicProcess_finite_energy P h hc T
  change sourceItoIntegralLp hS j HD hD hDc T hDE=
    sourceWienerIntegral P (fun t ω => B t ω j) hscalar (sourceItoDeterministicTimeVector h hc T)
  obtain ⟨q,hqV,hqD⟩ := sourceItoDeterministicWiener_approximation P F h hc T
  let c (n : ℕ) := sourceItoDeterministicDyadicCoefficient h T (q n) n
  let a (n : ℕ) := sourceItoDeterministicDyadicElement P F T (q n) (c n)
  have hL := (itoSourceExpectedEnergy_iff_memLp P HD
    (fun t => (hD t).mono (F.le t) le_rfl) hDc T).mp hDE
  let L := hL.toLp (fun p : ℝ × Ω => HD (Real.toNNReal p.1) p.2)
  have ht : Tendsto (fun n => (a n).timeLp) atTop (𝓝 L) := by
    apply tendsto_iff_edist_tendsto_0.mpr
    have he (n : ℕ) : edist (a n).timeLp L=eLpNorm (fun p : ℝ × Ω =>
        itoSourceDyadicElementary (itoSourceClippedProcess (sourceItoDeterministicProcess h) (n : ℝ≥0))
          T (q n) p.1 p.2-sourceItoDeterministicProcess h (Real.toNNReal p.1) p.2) 2
            (itoSourceTimeProbability P T) := by
      change edist ((a n).integrand_memLp.toLp (a n).integrand)
        (hL.toLp (fun p : ℝ × Ω => HD (Real.toNNReal p.1) p.2))=_
      rw [Lp.edist_toLp_toLp]
      congr 1
    simpa only [he] using hqD
  have hW : Tendsto (fun n => (a n).integralLp hS j) atTop
      (𝓝 (sourceWienerIntegral P (fun t ω => B t ω j) hscalar (sourceItoDeterministicTimeVector h hc T))) := by
    have hh := (sourceWienerIntegral P (fun t ω => B t ω j) hscalar).continuous.tendsto
      (sourceItoDeterministicTimeVector h hc T) |>.comp hqV
    have he (n : ℕ) : sourceWienerIntegral P (fun t ω => B t ω j) hscalar
        (sourceItoDeterministicTimeVector (sourceItoDeterministicDyadicStep T (q n) (c n))
          (sourceItoDeterministicDyadicStep_cadlag T (q n) (c n)) T)=(a n).integralLp hS j :=
      sourceItoDeterministicDyadicElement_wiener hB j T (q n) (c n)
    have hfun : (fun n => sourceWienerIntegral P (fun t ω => B t ω j) hscalar
        (sourceItoDeterministicTimeVector (sourceItoDeterministicDyadicStep T (q n) (c n))
          (sourceItoDeterministicDyadicStep_cadlag T (q n) (c n)) T))=
        (fun n => (a n).integralLp hS j) := funext he
    change Tendsto (fun n => sourceWienerIntegral P (fun t ω => B t ω j) hscalar
        (sourceItoDeterministicTimeVector (sourceItoDeterministicDyadicStep T (q n) (c n))
          (sourceItoDeterministicDyadicStep_cadlag T (q n) (c n)) T)) atTop _ at hh
    rw [hfun] at hh
    exact hh
  exact (sourceItoIntegralLp_unique hS j HD hD hDc T hDE a L _ hL.coeFn_toLp ht hW).symm

end
end ProSto.Brownian
