import ProSto.Brownian.KolmogorovGlobalModification
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! Source `kolcon`: the pathwise Hölder constants can be chosen as actual
measurable random variables, using the countable dense-pair supremum. -/
open MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal NNReal Topology
noncomputable section
namespace ProSto.Brownian

variable {T E : Type*} [MetricSpace T] [MetricSpace E]

def kolconDenseHolderSup (S : Set T) (γ : ℝ) (f : T → E) : ℝ≥0∞ :=
  ⨆ s : S, ⨆ t : S, edist (f s) (f t) / edist (s : T) (t : T)^γ

theorem kolconDenseHolderSup_le (S : Set T) (γ : ℝ) (hγ : 0 < γ)
    (f : T → E) (C : ℝ≥0) (hC : HolderWith C γ.toNNReal f) :
    kolconDenseHolderSup S γ f ≤ C := by
  apply iSup_le
  intro s
  apply iSup_le
  intro t
  have hh := hC s t
  rw [Real.coe_toNNReal _ hγ.le] at hh
  by_cases hd : edist (s : T) (t : T) = 0
  · have heq : (s : T) = t := edist_eq_zero.mp hd
    simp only [heq, edist_self, ENNReal.zero_rpow_of_pos hγ, ENNReal.zero_div, zero_le]
  · exact (ENNReal.div_le_iff (by positivity) (by finiteness)).mpr hh

/-- The supremum over a dense set controls every pair by continuity. -/
theorem kolconDenseHolderSup_controls (S : Set T) (hS : Dense S) (γ : ℝ) (hγ : 0 < γ)
    (f : T → E) (hf : Continuous f) (hK : kolconDenseHolderSup S γ f ≠ ∞) :
    HolderWith (kolconDenseHolderSup S γ f).toNNReal γ.toNNReal f := by
  let K := kolconDenseHolderSup S γ f
  have hclosed : IsClosed {z : T × T | edist (f z.1) (f z.2) ≤ K*edist z.1 z.2^γ} := by
    apply isClosed_le ((hf.comp continuous_fst).edist (hf.comp continuous_snd))
    exact (ENNReal.continuous_const_mul hK).comp
      (ENNReal.continuous_rpow_const.comp (continuous_fst.edist continuous_snd))
  have hsubset : S ×ˢ S ⊆ {z : T × T | edist (f z.1) (f z.2) ≤ K*edist z.1 z.2^γ} := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    change edist (f s) (f t) ≤ K*edist s t^γ
    have hh : edist (f s) (f t)/edist s t^γ ≤ K :=
      le_iSup_of_le (⟨s, hs⟩ : S) (le_iSup_of_le (⟨t, ht⟩ : S) le_rfl)
    by_cases hd : edist s t = 0
    · have heq : s=t := edist_eq_zero.mp hd
      simp only [heq, edist_self, ENNReal.zero_rpow_of_pos hγ, mul_zero, le_refl]
    · exact (ENNReal.div_le_iff (by positivity) (by finiteness)).mp hh
  have hAll := closure_minimal hsubset hclosed
  intro s t
  rw [ENNReal.coe_toNNReal hK, Real.coe_toNNReal _ hγ.le]
  exact hAll ((hS.prod hS) (s,t))

/-- Actual measurable random Hölder constants for continuous versions. -/
theorem kolcon_measurable_holder_constant
    {Ω : Type*} [MeasurableSpace Ω] [SeparableSpace T]
    (P : Measure Ω) (Y : T → Ω → E) (γ : ℝ) (hγ : 0 < γ)
    (hYc : ∀ ω, Continuous (fun t => Y t ω))
    (hDm : ∀ s t, AEMeasurable (fun ω => edist (Y s ω) (Y t ω)) P)
    (hHolder : ∀ᵐ ω ∂P, ∃ C : ℝ≥0, HolderWith C γ.toNNReal (fun t => Y t ω)) :
    ∃ C : Ω → ℝ≥0, Measurable C ∧
      ∀ᵐ ω ∂P, HolderWith (C ω) γ.toNNReal (fun t => Y t ω) := by
  obtain ⟨S, hSc, hSd⟩ := exists_countable_dense T
  have : Countable S := hSc.to_subtype
  let K : Ω → ℝ≥0∞ := fun ω => kolconDenseHolderSup S γ (fun t => Y t ω)
  have hKm : AEMeasurable K P := by
    apply AEMeasurable.iSup
    intro s
    apply AEMeasurable.iSup
    intro t
    exact (hDm s t).div_const _
  let C : Ω → ℝ≥0 := fun ω => (hKm.mk K ω).toNNReal
  refine ⟨C, hKm.measurable_mk.ennreal_toNNReal, ?_⟩
  filter_upwards [hHolder, hKm.ae_eq_mk] with ω hω hEq
  obtain ⟨C0, hC0⟩ := hω
  have hK : K ω ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top (kolconDenseHolderSup_le S γ hγ _ C0 hC0)
  have hh := kolconDenseHolderSup_controls S hSd γ hγ (fun t => Y t ω) (hYc ω) hK
  simpa only [C, ← hEq] using hh

end ProSto.Brownian
