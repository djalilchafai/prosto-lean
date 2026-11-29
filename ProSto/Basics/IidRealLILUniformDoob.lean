import ProSto.Brownian.WienerIntegralDoobCountable

/-! Countably many unbounded times in Doob's L2 inequality, from a genuine
uniform second-moment bound. Finite time sets have a finite supremum horizon;
directed monotone convergence removes the finite set.
-/

open MeasureTheory ProbabilityTheory Set Filter ProSto.Brownian
open scoped NNReal ENNReal Topology

noncomputable section
namespace ProSto.Basics

theorem iidRealLIL_uniform_countable_doob {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (M : ℝ≥0 → Ω → ℝ) (hM : Martingale M F P) (h2 : ∀ t, MemLp (M t) 2 P)
    (C : ℝ) (hb : ∀ t, (∫ ω, (M t ω)^2 ∂P) ≤ C)
    {ι : Type*} [Countable ι] (t : ι → ℝ≥0) :
    (∫⁻ ω, ⨆ i, ENNReal.ofReal ((M (t i) ω)^2) ∂P) ≤ ENNReal.ofReal (4*C) := by
  classical
  let H : Finset ι → Ω → ℝ≥0∞ := fun s ω => ⨆ i ∈ s, ENNReal.ofReal ((M (t i) ω)^2)
  have hm (s : Finset ι) : AEMeasurable (H s) P := by
    exact (Measurable.iSup fun i => Measurable.iSup fun (_ : i ∈ s) =>
      ENNReal.measurable_ofReal.comp
        ((((hM.stronglyMeasurable (t i)).mono (F.le _)).measurable).pow_const 2)).aemeasurable
  have hd : Directed (fun f g : Ω → ℝ≥0∞ => f ≤ g) H := by
    intro s u
    refine ⟨s ∪ u, ?_, ?_⟩ <;> intro ω <;> apply iSup_le <;> intro i <;>
      apply iSup_le <;> intro hi
    · exact le_iSup_of_le i (le_iSup_of_le (Finset.mem_union_left _ hi) le_rfl)
    · exact le_iSup_of_le i (le_iSup_of_le (Finset.mem_union_right _ hi) le_rfl)
  have hbound (s : Finset ι) : (∫⁻ ω, H s ω ∂P) ≤ ENNReal.ofReal (4*C) := by
    let T : ℝ≥0 := s.sup t
    have hh := sourceWiener_finite_time_doob P F M hM T (s.image t)
      (fun u hu => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
        exact Finset.le_sup hi) h2
    have he (ω : Ω) : H s ω = ⨆ u : s.image t, ENNReal.ofReal ((M u ω)^2) := by
      simp only [H, iSup_subtype, Finset.iSup_finset_image]
    have hh' : (∫⁻ ω, H s ω ∂P) ≤ ENNReal.ofReal (4 * ∫ ω, (M T ω)^2 ∂P) := by
      simpa only [he] using hh
    exact hh'.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hb T) (by norm_num)))
  calc
    _ = ∫⁻ ω, ⨆ s : Finset ι, H s ω ∂P := by
      congr 1
      funext ω
      exact iSup_eq_iSup_finset _
    _ = ⨆ s : Finset ι, ∫⁻ ω, H s ω ∂P := lintegral_iSup_directed hm hd
    _ ≤ _ := iSup_le hbound

end ProSto.Basics
