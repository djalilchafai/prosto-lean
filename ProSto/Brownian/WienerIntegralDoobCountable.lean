import ProSto.Brownian.WienerIntegralDoobFiniteSets
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! Monotone convergence from finite-grid Doob to countably many times.
The finite-grid embedding is proved in the preceding module. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
noncomputable section
namespace ProSto.Brownian

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ) (hM : Martingale M ℱ P)

include hM in
theorem sourceWiener_countable_time_doob {ι : Type*} [Countable ι]
    (T : ℝ≥0) (t : ι → ℝ≥0) (ht : ∀ i,t i ≤ T) (h2 : ∀ t,MemLp (M t) 2 P) :
    ∫⁻ ω,⨆ i,ENNReal.ofReal ((M (t i) ω)^2) ∂P ≤
      ENNReal.ofReal (4 * ∫ ω,(M T ω)^2 ∂P) := by
  classical
  let F : Finset ι → Ω → ℝ≥0∞ := fun s ω => ⨆ i ∈ s,ENNReal.ofReal ((M (t i) ω)^2)
  have hm : ∀ s,AEMeasurable (F s) P := by
    intro s
    exact (Measurable.iSup (fun i => Measurable.iSup (fun (_hi : i ∈ s) => (ENNReal.measurable_ofReal.comp
      (((hM.stronglyMeasurable (t i)).mono (ℱ.le _)).measurable.pow_const 2))))).aemeasurable
  have hd : Directed (fun f g : Ω → ℝ≥0∞ => f ≤ g) F := by
    intro s u
    refine ⟨s∪u,?_,?_⟩ <;> intro ω <;> apply iSup_le <;> intro i <;> apply iSup_le <;> intro hi
    · exact le_iSup_of_le i (le_iSup_of_le (Finset.mem_union_left _ hi) le_rfl)
    · exact le_iSup_of_le i (le_iSup_of_le (Finset.mem_union_right _ hi) le_rfl)
  have hb (s : Finset ι) : ∫⁻ ω,F s ω ∂P ≤ ENNReal.ofReal (4 * ∫ ω,(M T ω)^2 ∂P) := by
    have hh := sourceWiener_finite_time_doob P ℱ M hM T (s.image t)
      (fun u hu => by obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu;exact ht i) h2
    have he (ω : Ω) : F s ω = ⨆ u : s.image t,ENNReal.ofReal ((M u ω)^2) := by
      simp only [F,iSup_subtype,Finset.iSup_finset_image]
    simpa only [he] using hh
  calc
    _ = ∫⁻ ω,⨆ s : Finset ι,F s ω ∂P := by congr 1;funext ω;exact iSup_eq_iSup_finset _
    _ = ⨆ s : Finset ι,∫⁻ ω,F s ω ∂P := lintegral_iSup_directed hm hd
    _ ≤ _ := iSup_le hb

end ProSto.Brownian
