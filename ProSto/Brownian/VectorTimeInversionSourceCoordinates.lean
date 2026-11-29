import ProSto.Brownian.EnglishBrownianInitialGaussian
import ProSto.Brownian.TimeInversionComplete

/-! Source French414–419 and bmt938–955: primitive zero-start vector Brownian
inputs give actual scalar Brownian coordinates and joint Gaussianity on the
same original probability space, without assumptions about desired moments. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian
variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ}

theorem IsEnglishSourceBrownian.zeroStart_hasLaw
    (hB : IsEnglishSourceBrownian d P B) (h0 : ∀ᵐ ω ∂P, B 0 ω=0) (t : ℝ≥0) :
    HasLaw (B t) (sourceBrownianGaussian d t) P := by
  have hh := hB.increment_law 0 t bot_le
  simp only [tsub_zero] at hh
  apply hh.congr
  filter_upwards [h0] with ω hω
  simp [hω]

theorem IsEnglishSourceBrownian.zeroStart_isGaussianProcess
    (hB : IsEnglishSourceBrownian d P B) (h0 : ∀ᵐ ω ∂P, B 0 ω=0) :
    IsGaussianProcess B P :=
  hB.hasIndepIncrements.isGaussianProcess (fun t => (hB.zeroStart_hasLaw h0 t).hasGaussianLaw) h0

theorem IsEnglishSourceBrownian.zeroStart_jointCoordinatesGaussian
    (hB : IsEnglishSourceBrownian d P B) (h0 : ∀ᵐ ω ∂P, B 0 ω=0) :
    IsGaussianProcess (fun p : Fin d × ℝ≥0 => fun ω => B p.2 ω p.1) P := by
  apply (hB.zeroStart_isGaussianProcess h0).of_isGaussianProcess
  intro p
  classical
  let I : Finset ℝ≥0 := {p.2}
  let L : (I → Fin d → ℝ) →L[ℝ] ℝ :=
    { toFun := fun x => x ⟨p.2,by simp [I]⟩ p.1
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl }
  exact ⟨I,L,fun ω => rfl⟩

theorem IsEnglishSourceBrownian.zeroStart_coordinate_isBrownianReal
    (hB : IsEnglishSourceBrownian d P B) (h0 : ∀ᵐ ω ∂P, B 0 ω=0) (i : Fin d) :
    IsBrownianReal (fun t ω => B t ω i) P := by
  have hl (t : ℝ≥0) : HasLaw (fun ω => B t ω i) (gaussianReal 0 t) P :=
    ((measurePreserving_eval (fun _ : Fin d => gaussianReal 0 t) i).hasLaw).comp
      (hB.zeroStart_hasLaw h0 t)
  have hi : HasIndepIncrements (fun t ω => B t ω i) P := by
    intro n u hu
    exact (hB.hasIndepIncrements n u hu).comp (fun _ => fun x : Fin d → ℝ => x i)
      (fun _ => measurable_pi_apply i)
  refine ⟨hi.isPreBrownianReal_of_hasLaw hl,?_⟩
  filter_upwards [hB.continuous_ae] with ω hω
  exact (continuous_apply i).comp hω

end ProSto.Brownian
