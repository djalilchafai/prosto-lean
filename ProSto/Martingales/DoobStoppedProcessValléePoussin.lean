import ProSto.Martingales.DoobStoppedProcessConditionalJensen
import ProSto.Martingales.DoobStoppedProcess
import Mathlib.Probability.Martingale.OptionalSampling

/-!
# Uniform integrability of a stopped uniformly integrable martingale

Source: `ch-martingales.tex`, lines 623–626. The course first identifies
`M_{n∧T}` with the conditional expectation of `M_n` on the stopped-time
σ-field, then invokes conditional Jensen and the de la Vallée–Poussin
criterion. The stopped-time σ-field is Mathlib's `IsStoppingTime.measurableSpace`;
the identity below is obtained from its optional-sampling theorem rather than
left as an assumption.

The stopped-time identity is derived from Mathlib's optional-sampling theorem.
The final conclusion uses the source's tail-integral criterion for uniform
integrability. The convex superlinear potential certificate is supplied as an
explicit Vallée–Poussin input.
-/

open MeasureTheory
open scoped ENNReal
set_option linter.style.haveILetI false

namespace ProSto.Martingales


/-! The σ-field at the bounded stopped time `n ∧ T`. -/
@[instance_reducible]
noncomputable def stoppedTimeSigma
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (T : Ω → ℕ)
    (hT : ∀ n, MeasurableSet[ℱ n] {ω | T ω ≤ n}) (n : ℕ) : MeasurableSpace Ω :=
  ((isStoppingTime_const ℱ n).min
    (show IsStoppingTime ℱ (fun ω => (T ω : WithTop ℕ)) from by
      intro k
      simpa using hT k)).measurableSpace

/-- Tail-integral formulation of uniform integrability for a real-valued
family, with absolute values as in the de la Vallée–Poussin criterion. -/
def HasVanishingRealTails {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Y : ι → Ω → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 ≤ R ∧
    ∀ i, ∫ ω, (if R ≤ |Y i ω| then |Y i ω| else 0) ∂μ ≤ ε

/-- Tail-integral characterization of uniform integrability for a real-valued
family, including integrability of every member. -/
def IsUniformlyIntegrableReal {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Y : ι → Ω → ℝ) : Prop :=
  (∀ i, Integrable (Y i) μ) ∧ HasVanishingRealTails μ Y

/-- The de la Vallée–Poussin argument from a common nonnegative potential
with superlinear growth and uniformly bounded integral. -/
theorem valleePoussin_moment_bound_has_vanishing_real_tails
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (Y : ι → Ω → ℝ) (φ : ℝ → ℝ) (C : ℝ)
    (hY : ∀ i, Measurable (Y i))
    (hφnonneg : ∀ x, 0 ≤ φ x)
    (hφint : ∀ i, Integrable (fun ω => φ (Y i ω)) μ)
    (hpotential : ∀ i, ∫ ω, φ (Y i ω) ∂μ ≤ C)
    (hC : 0 ≤ C)
    (hsuperlinear : ∀ c : ℝ, 0 < c → ∃ R : ℝ, 0 ≤ R ∧
      ∀ x : ℝ, R ≤ |x| → |x| ≤ c * φ x) :
    HasVanishingRealTails μ Y := by
  intro ε hε
  let c : ℝ := ε / (C + 1)
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨R, hRnonneg, hR⟩ := hsuperlinear c hc
  refine ⟨R, hRnonneg, ?_⟩
  intro i
  let tail : Ω → ℝ := fun ω => if R ≤ |Y i ω| then |Y i ω| else 0
  let bound : Ω → ℝ := fun ω => c * φ (Y i ω)
  have hboundInt : Integrable bound μ := (hφint i).const_mul c
  have htailMeas : Measurable tail := by
    dsimp [tail]
    exact Measurable.ite (measurableSet_le measurable_const ((hY i).abs))
      ((hY i).abs) measurable_const
  have htailNonneg : 0 ≤ᵐ[μ] tail :=
    Filter.Eventually.of_forall fun ω => by
      dsimp [tail]
      split_ifs <;> positivity
  have htailLe : tail ≤ᵐ[μ] bound := Filter.Eventually.of_forall fun ω => by
    dsimp [tail, bound]
    by_cases hω : R ≤ |Y i ω|
    · simpa [hω] using hR (Y i ω) hω
    · simpa [hω] using mul_nonneg hc.le (hφnonneg (Y i ω))
  have htailInt : Integrable tail μ := hboundInt.mono_nonneg
    htailMeas.aestronglyMeasurable htailNonneg htailLe
  have hscaled : (∫ ω, bound ω ∂μ) = c * ∫ ω, φ (Y i ω) ∂μ := by
    exact integral_const_mul c (fun ω => φ (Y i ω))
  calc
    ∫ ω, (if R ≤ |Y i ω| then |Y i ω| else 0) ∂μ = ∫ ω, tail ω ∂μ := by
      rfl
    _ ≤ ∫ ω, bound ω ∂μ := integral_mono_ae htailInt hboundInt htailLe
    _ = c * ∫ ω, φ (Y i ω) ∂μ := hscaled
    _ ≤ c * C := mul_le_mul_of_nonneg_left (hpotential i) hc.le
    _ ≤ ε := by
      dsimp [c]
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (by positivity : 0 < C + 1)).2
      nlinarith [hε, hC]

/-- The course identity `M_{n∧T} = E(M_n | ℱ_{n∧T})`. The stopping time is
represented as a finite-valued map, and embedded into `WithTop ℕ` for the
stopped-time σ-field. -/
theorem stoppedAt_ae_eq_condExp_at_stoppedTime
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ)
    (hM : Martingale M ℱ μ)
    (T : Ω → ℕ)
    (hT : ∀ n, MeasurableSet[ℱ n] {ω | T ω ≤ n})
    (n : ℕ) :
    (fun ω => stoppedAt M T n ω) =ᵐ[μ]
      μ[M n | stoppedTimeSigma ℱ T hT n] := by
  have hTtop : IsStoppingTime ℱ (fun ω => (T ω : WithTop ℕ)) := by
    intro k
    simpa using hT k
  let τ : Ω → WithTop ℕ := fun ω => min (n : WithTop ℕ) (T ω)
  have hτ : IsStoppingTime ℱ τ := by
    change IsStoppingTime ℱ (fun ω => min (n : WithTop ℕ) (T ω))
    exact (isStoppingTime_const ℱ n).min hTtop
  have hτ_le : ∀ ω, τ ω ≤ (n : WithTop ℕ) := fun ω => min_le_left _ _
  have hoptional := hM.stoppedValue_ae_eq_condExp_of_le_const hτ hτ_le
  have hleft : (fun ω => stoppedValue M τ ω) =ᵐ[μ]
      fun ω => stoppedAt M T n ω := by
    filter_upwards [] with ω
    change M (min (n : WithTop ℕ) (T ω)).untopA ω =
      M (min n (T ω)) ω
    by_cases h : T ω ≤ n
    · have hmin : min (n : WithTop ℕ) (T ω) = (T ω : WithTop ℕ) :=
        min_eq_right (WithTop.coe_le_coe.mpr h)
      rw [hmin]
      have hcoe : (T ω : WithTop ℕ).untopA = T ω := rfl
      rw [hcoe]
      simp [min_eq_right h]
    · have h' : n ≤ T ω := le_of_not_ge h
      have hmin : min (n : WithTop ℕ) (T ω) = (n : WithTop ℕ) :=
        min_eq_left (WithTop.coe_le_coe.mpr h')
      rw [hmin]
      have hcoe : (n : WithTop ℕ).untopA = n := rfl
      rw [hcoe]
      simp [min_eq_left h']
  change (fun ω => stoppedValue M τ ω) =ᵐ[μ]
      μ[M n | stoppedTimeSigma ℱ T hT n] at hoptional
  exact hleft.symm.trans hoptional

/-- The full stopped-process consequence of the course's conditional Jensen
argument. A common convex superlinear potential with bounded moments for the
original martingale gives vanishing first-moment tails for the stopped family.
The potential certificate is supplied explicitly, as in the Vallée–Poussin
criterion; the stopped-time identity and the transfer of its moments are
proved here. -/
theorem stoppedMartingale_has_vanishing_real_tails_of_valleePoussin
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ)
    (hM : Martingale M ℱ μ)
    (T : Ω → ℕ)
    (hT : ∀ n, MeasurableSet[ℱ n] {ω | T ω ≤ n})
    (φ : ℝ → ℝ) (C : ℝ)
    (hφconvex : ConvexOn ℝ Set.univ φ)
    (hφlower : LowerSemicontinuousOn φ Set.univ)
    (hφcont : Continuous φ)
    (hφnonneg : ∀ x, 0 ≤ φ x)
    (hφM : ∀ n, Integrable (fun ω => φ (M n ω)) μ)
    (hpotential : ∀ n, ∫ ω, φ (M n ω) ∂μ ≤ C)
    (hC : 0 ≤ C)
    (hsuperlinear : ∀ c : ℝ, 0 < c → ∃ R : ℝ, 0 ≤ R ∧
      ∀ x : ℝ, R ≤ |x| → |x| ≤ c * φ x) :
    IsUniformlyIntegrableReal μ (fun n ω => stoppedAt M T n ω) := by
  let G : ℕ → MeasurableSpace Ω := fun n => stoppedTimeSigma ℱ T hT n
  have hGle (n : ℕ) : G n ≤ mΩ := by
    dsimp [G, stoppedTimeSigma]
    exact ((isStoppingTime_const ℱ n).min
      (show IsStoppingTime ℱ (fun ω => (T ω : WithTop ℕ)) from by
        intro k
        simpa using hT k)).measurableSpace_le
  have hGsigma (n : ℕ) : SigmaFinite (μ.trim (hGle n)) := by
    letI : IsFiniteMeasure (μ.trim (hGle n)) := inferInstance
    infer_instance
  have hConditionalMoment := integral_valleePoussin_condExp_le
    (μ := μ) G hGle hGsigma M φ hφconvex hφlower hφcont hφnonneg
    (fun n => hM.integrable n) hφM
  have hStoppedMartingale :
      Martingale (fun n ω => stoppedAt M T n ω) ℱ μ :=
    stopped_martingale_of_stoppingTime μ ℱ M hM T hT
  have hStoppedMeasurable (n : ℕ) :
      Measurable (fun ω => stoppedAt M T n ω) := by
    exact (hStoppedMartingale.stronglyAdapted n).measurable.mono
      (ℱ.le n) le_rfl
  have hStoppedPotential (n : ℕ) :
      ∫ ω, φ (stoppedAt M T n ω) ∂μ ≤ C := by
    have hidentity := stoppedAt_ae_eq_condExp_at_stoppedTime μ ℱ M hM T hT n
    have hφidentity :
        (fun ω => φ (stoppedAt M T n ω)) =ᵐ[μ]
          (fun ω => φ (μ[M n | G n] ω)) :=
      hidentity.mono fun ω hω => congrArg φ hω
    calc
      ∫ ω, φ (stoppedAt M T n ω) ∂μ =
          ∫ ω, φ (μ[M n | G n] ω) ∂μ := integral_congr_ae hφidentity
      _ ≤ ∫ ω, φ (M n ω) ∂μ := hConditionalMoment n
      _ ≤ C := hpotential n
  refine ⟨fun n => hStoppedMartingale.integrable n, ?_⟩
  exact valleePoussin_moment_bound_has_vanishing_real_tails
    (μ := μ) (fun n ω => stoppedAt M T n ω) φ C hStoppedMeasurable
    hφnonneg (fun n => by
      letI : SigmaFinite (μ.trim (hGle n)) := hGsigma n
      have hidentity := stoppedAt_ae_eq_condExp_at_stoppedTime μ ℱ M hM T hT n
      have hφidentity :
          (fun ω => φ (stoppedAt M T n ω)) =ᵐ[μ]
            (fun ω => φ (μ[M n | G n] ω)) :=
        hidentity.mono fun ω hω => congrArg φ hω
      have hJensen := valleePoussin_condExp_ae_le G hGle hGsigma M φ
        hφconvex hφlower (fun k => hM.integrable k) hφM n
      have hRight : Integrable (fun ω => μ[fun ω => φ (M n ω) | G n] ω) μ :=
        integrable_condExp
      have hLeftMeas : AEStronglyMeasurable
          (fun ω => φ (μ[M n | G n] ω)) μ :=
        hφcont.comp_aestronglyMeasurable
          ((stronglyMeasurable_condExp.mono (hGle n)).aestronglyMeasurable)
      have hCondInt := hRight.mono_nonneg hLeftMeas
        (Filter.Eventually.of_forall fun ω => hφnonneg (μ[M n | G n] ω)) hJensen
      exact hCondInt.congr hφidentity.symm)
    hStoppedPotential hC hsuperlinear

end ProSto.Martingales
