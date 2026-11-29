import ProSto.Markov.SourceUniformReturnMomentMixing
import ProSto.Markov.SourceMeetingMomentRate

/-! The uniform exponential return-moment interpretation of the archived rate comparison. -/
open MeasureTheory Filter ProSto.Appendices
open scoped ENNReal NNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E]

theorem uniform_exponential_returns_give_geometric_mixing (K : E → E → ℝ) (hn : ∀ x y,0≤K x y)
    (hr : ∀ x,∑' y,K x y=1) (hi : RealKernelIrreducible K) (z : E)
    (aper : sourceKernelPeriod K z = 1) (μ : Measure E) [IsProbabilityMeasure μ]
    (inv : InvariantENNWeight (realKernelENN K) (fun x => μ {x})) (c : ℝ≥0) (hc : 0<c) :
    let Q := realKernelENN K
    let rows := sourcePeriodENN_rows K hn hr
    let W := extendedMeetingCost (fun n => (((c+1:ℝ≥0):ℝ≥0∞)^n))
    let M := ⨆ x, ∫⁻ ω, W (actualPositiveHitTime x ω) ∂(canonicalSourceLawFrom Q rows x).measure
    M ≠ ⊤ → Finite E ∧ ∃ r : ℕ, 0<r ∧ ∃ ρ : ℝ, 0<ρ ∧ ρ<1 ∧
      ∀ ν : Measure E, IsProbabilityMeasure ν → ∀ n,
        sourceTotalVariation (sourceKernelLawMeasure Q ν n) μ ≤ ρ^(n/r) := by
  intro Q rows W M hM
  have cn : (c:ℝ≥0∞)≠0 := by exact_mod_cast hc.ne'
  have scale (x : E) (ω : ℕ → E) : (c:ℝ≥0∞)*optionNatToENNReal (actualFirstReturn x ω) ≤ W (actualPositiveHitTime x ω) := by
    cases e : actualFirstReturn x ω with
    | none => simp [actualPositiveHitTime,e,W,extendedMeetingCost]
    | some n =>
      change _ ≤ extendedMeetingCost _ (actualPositiveHitTime x ω)
      rw [show actualPositiveHitTime x ω = (n:WithTop ℕ) by simp [actualPositiveHitTime,e]]
      change (c:ℝ≥0∞)*(n:ℝ≥0∞) ≤ (((c+1:ℝ≥0):ℝ≥0∞)^n)
      have h := Real.mul_add_one_le_add_one_pow (show 0≤(c:ℝ) from c.prop) n
      exact_mod_cast (by linarith : (c:ℝ)*n ≤ ((c:ℝ)+1)^n)
  have bound (x) : canonicalMeanReturnTime Q rows x ≤ (c:ℝ≥0∞)⁻¹*M := by
    have l : (c:ℝ≥0∞)*canonicalMeanReturnTime Q rows x ≤ M := by
      rw [canonicalMeanReturnTime,←lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      refine (lintegral_mono (scale x)).trans ?_
      exact le_iSup (fun y : E => ∫⁻ ω, W (actualPositiveHitTime y ω) ∂(canonicalSourceLawFrom Q rows y).measure) x
    simpa only [←mul_assoc,ENNReal.inv_mul_cancel cn ENNReal.coe_ne_top,one_mul] using mul_le_mul_right l (c:ℝ≥0∞)⁻¹
  have fin : uniformReturnMoment Q rows 1 ≠ ⊤ := by
    apply ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr cn) hM)
    unfold uniformReturnMoment
    apply iSup_le
    intro x
    simpa only [pow_one,canonicalMeanReturnTime] using bound x
  have finite := (uniform_return_moment_implies_polynomial_mixing K hn hr hi z aper μ inv 1 (by decide) fin).1
  refine ⟨finite,?_⟩
  letI := Fintype.ofFinite E
  obtain ⟨r,hp,ρ,hρ,hρ',_,rates⟩ := cv_aper_exp_fini_full_source_theorem K hn hr hi z aper
  exact ⟨r,hp,ρ,hρ,hρ',(rates μ inferInstance inv).1⟩
end ProSto.Markov
