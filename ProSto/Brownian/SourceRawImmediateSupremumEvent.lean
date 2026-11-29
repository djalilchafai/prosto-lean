import ProSto.Brownian.BrownianRawNondegenerateBoundary
import ProSto.Brownian.SourceImmediateSignOscillations
import ProSto.Brownian.EnglishHittingTimeRawBoundary

/-! Almost-sure continuity does not make the literal event defined using
all real-time suprema measurable. A null component has measurable single
coordinates and spikes accumulating at zero on a non-Borel set. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

private def smallTimeSpike (H : Set ℝ≥0) (t x : ℝ≥0) : Fin 1 → ℝ := by
  classical
  exact fun _ => if x ∈ H ∧ ∃ k : ℕ, t⁻¹ = x+k+1 then 1 else 0

private theorem smallTimeSpike_measurable (H : Set ℝ≥0) (t : ℝ≥0) : Measurable (smallTimeSpike H t) := by
  let A := {x : ℝ≥0 | x ∈ H ∧ ∃ k : ℕ, t⁻¹ = x+k+1}
  have hA : A.Countable := (countable_range (fun k : ℕ => (t⁻¹-1)-k)).mono fun x hx => by
    obtain ⟨k,hk⟩ := hx.2
    exact ⟨k,by simp [hk]⟩
  exact Measurable.of_eval fun _ => Measurable.ite hA.measurableSet measurable_const measurable_const

private theorem smallTimeSpike_sup (H : Set ℝ≥0) (x : ℝ≥0) (n : ℕ) :
    (0 < pathSupremum (B := fun t y => smallTimeSpike H t y 0) (bmpropTime n) x) ↔ x ∈ H := by
  classical
  let t := bmpropTime n
  by_cases hx : x ∈ H
  · simp only [hx,iff_true]
    obtain ⟨k,hk⟩ := exists_nat_gt t⁻¹
    let v : ℝ≥0 := x+k+1
    have hv : t⁻¹ ≤ v := hk.le.trans ((le_add_self).trans (le_add_of_nonneg_right zero_le))
    have hs : v⁻¹ ≤ t := by
      rw [← inv_inv t]
      exact inv_anti₀ (inv_pos.mpr (bmpropTime_pos n)) hv
    have h1 : smallTimeSpike H v⁻¹ x 0 = 1 := by
      simp [smallTimeSpike, hx, show ∃ j : ℕ, v = x+j+1 from ⟨k,rfl⟩]
    have hb : BddAbove ((fun u => smallTimeSpike H u x 0) '' Icc 0 t) := by
      refine ⟨1,?_⟩
      rintro y ⟨u,hu,rfl⟩
      simp only [smallTimeSpike]; split_ifs <;> norm_num
    have hsup := le_csSup hb (mem_image_of_mem (fun u => smallTimeSpike H u x 0) (show v⁻¹ ∈ Icc 0 t from ⟨zero_le,hs⟩))
    rw [h1] at hsup
    exact zero_lt_one.trans_le hsup
  · have he : ((fun u => smallTimeSpike H u x 0) '' Icc 0 t) = {0} := by
      ext y
      simp [smallTimeSpike,hx, nonempty_Icc.mpr (show (0 : ℝ≥0) ≤ t from zero_le)]
    change (0 < sSup ((fun u => smallTimeSpike H u x 0) '' Icc 0 t)) ↔ _
    simp [he,hx]

theorem raw_immediate_supremum_not_measurable :
    ∃ B : ℝ≥0 → RawNondegenerateBoundary.Sample → Fin 1 → ℝ,
      IsSourceFilteredBrownian 1 RawNondegenerateBoundary.P RawNondegenerateBoundary.F B ∧
      RawNondegenerateBoundary.P (⋂ n, bmpropRawSupremumEvent (B := fun t ω => B t ω 0) n) = 1 ∧
      ¬MeasurableSet (⋂ n, bmpropRawSupremumEvent (B := fun t ω => B t ω 0) n) := by
  obtain ⟨H,hH⟩ := RawStoppingBoundary.exists_nonmeasurable_nnreal
  let B := brownianNullComponentProcess (sourceWienerEvaluation 1) (smallTimeSpike H)
  have hb : IsSourceFilteredBrownian 1 RawNondegenerateBoundary.P RawNondegenerateBoundary.F B :=
    brownianNullComponent_isBrownian (sourceWienerMeasure 1) (sourceWienerFiltration 1)
      (sourceWienerEvaluation 1) (sourceWiener_canonical_Brownian 1)
      (fun w => w.continuous) (smallTimeSpike H) (smallTimeSpike_measurable H)
  refine ⟨B,hb,(hb.isFrenchSourceBrownian.immediate_sign_oscillations hb.zero_ae).1,?_⟩
  intro h
  apply hH
  have he : Sum.inr ⁻¹' (⋂ n, bmpropRawSupremumEvent (B := fun t ω => B t ω 0) n) = H := by
    ext x
    simp only [mem_preimage, mem_iInter]
    change (∀ n, 0 < pathSupremum (B := fun t y => smallTimeSpike H t y 0) (bmpropTime n) x) ↔ _
    simp [smallTimeSpike_sup]
  exact he ▸ h.preimage measurable_inr

end ProSto.Brownian
