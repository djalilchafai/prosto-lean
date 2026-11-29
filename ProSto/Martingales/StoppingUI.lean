import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# UI stopping theorem: the finite-time atoms

Source: `ch-martingales.tex:2346–2403`, inside the active `skipable` box.
The course first invokes `marfer` to write `M_n = E(M_∞ | ℱ_n)`, then tests
the stopped-value identity on each event `A ∩ {T=n}`. This file formalizes
that finite-atom step and the source's absolute-integral estimate, with the
closed-martingale representation exposed as an explicit interface because
`marfer` itself has not yet been formalized in this project.

The countable sum over all finite `n`, the `{T=∞}` atom, and assembly of the
whole conditional-expectation theorem remain the next steps.
-/

open MeasureTheory

namespace ProSto.Martingales

/-- The terminal stopped value with the course's convention `M_T=M_∞` when
`T=∞`. -/
noncomputable def stoppingUIValue {Ω : Type*}
    (M : ℕ → Ω → ℝ) (Mlimit : Ω → ℝ) (T : Ω → WithTop ℕ) : Ω → ℝ :=
  fun ω => if T ω = ⊤ then Mlimit ω else M (WithTop.untopD 0 (T ω)) ω

/-- The identity on a finite atom of `T` follows by testing the conditional
expectation `M_n=E(M_∞|ℱ_n)` on `A∩{T=n}`. This is the finite-index summand in
the source's proof of `stoppingui`. -/
theorem stoppingUI_finiteAtom_setIntegral_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (Mlimit : Ω → ℝ)
    (T : Ω → WithTop ℕ) (hT : IsStoppingTime ℱ T)
    (A : Set Ω) (hA : MeasurableSet[hT.measurableSpace] A)
    (n : ℕ) (hMlimit : Integrable Mlimit μ)
    (hClosed : ∀ n, μ[Mlimit | ℱ n] =ᵐ[μ] M n) :
    ∫ ω in A ∩ {ω | T ω = n}, stoppingUIValue M Mlimit T ω ∂μ =
      ∫ ω in A ∩ {ω | T ω = n}, Mlimit ω ∂μ := by
  let B : Set Ω := A ∩ {ω | T ω = n}
  have hBStopping : MeasurableSet[hT.measurableSpace] B := by
    exact hA.inter (hT.measurableSet_eq' n)
  have hB : MeasurableSet[ℱ n] B := by
    simpa [B] using (hT.measurableSet_inter_eq_iff A n).mp hBStopping
  have hBambient : MeasurableSet B := (ℱ.le n) B hB
  have hStopped (ω : Ω) (hω : ω ∈ B) :
      stoppingUIValue M Mlimit T ω = M n ω := by
    have hTn : T ω = n := hω.2
    simp only [stoppingUIValue, hTn]
    change M (WithTop.untopD 0 (n : WithTop ℕ)) ω = M n ω
    rfl
  calc
    ∫ ω in B, stoppingUIValue M Mlimit T ω ∂μ = ∫ ω in B, M n ω ∂μ := by
      apply setIntegral_congr_ae hBambient
      filter_upwards with ω hω
      exact hStopped ω hω
    _ = ∫ ω in B, μ[Mlimit | ℱ n] ω ∂μ := by
      apply setIntegral_congr_ae hBambient
      filter_upwards [hClosed n] with ω hω hBω
      exact hω.symm
    _ = ∫ ω in B, Mlimit ω ∂μ := setIntegral_condExp (ℱ.le n) hMlimit hB

/-- The absolute-integral estimate on a finite stopping-time atom is the
source's conditional Jensen bound before summing the atoms by Tonelli. -/
theorem stoppingUI_finiteAtom_absIntegral_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (Mlimit : Ω → ℝ)
    (T : Ω → WithTop ℕ) (hT : IsStoppingTime ℱ T)
    (A : Set Ω) (hA : MeasurableSet[hT.measurableSpace] A)
    (n : ℕ)
    (hClosed : ∀ n, μ[Mlimit | ℱ n] =ᵐ[μ] M n) :
    ∫ ω in A ∩ {ω | T ω = n}, |M n ω| ∂μ ≤
      ∫ ω in A ∩ {ω | T ω = n}, |Mlimit ω| ∂μ := by
  let B : Set Ω := A ∩ {ω | T ω = n}
  have hBStopping : MeasurableSet[hT.measurableSpace] B := by
    exact hA.inter (hT.measurableSet_eq' n)
  have hB : MeasurableSet[ℱ n] B := by
    simpa [B] using (hT.measurableSet_inter_eq_iff A n).mp hBStopping
  have hBambient : MeasurableSet B := (ℱ.le n) B hB
  have hEq : ∀ᵐ ω ∂μ, |M n ω| = |μ[Mlimit | ℱ n] ω| := by
    filter_upwards [hClosed n] with ω hω
    rw [← hω]
  calc
    ∫ ω in B, |M n ω| ∂μ = ∫ ω in B, |μ[Mlimit | ℱ n] ω| ∂μ := by
      apply setIntegral_congr_ae hBambient
      filter_upwards [hEq] with ω hω hBω
      exact hω
    _ ≤ ∫ ω in B, |Mlimit ω| ∂μ := setIntegral_abs_condExp_le hB Mlimit

end ProSto.Martingales
