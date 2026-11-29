import ProSto.Martingales.MandelbrotCascadeAtomSaturation

/-! Finite-support consequences of saturation, for the cascade law kernel. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Martingales

theorem cascadeAtomAverageLaw_finite_support (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (S : Set ℝ) (hS : S.Finite) (hν : ∀ᵐ x ∂ν, x ∈ S) :
    ∃ T : Set ℝ, T.Finite ∧ ∀ᵐ x ∂cascadeAtomAverageLaw ν, x ∈ T := by
  let T := (fun z : ℝ × ℝ => (z.1+z.2)/2) '' (S ×ˢ S)
  have hT : T.Finite := (hS.prod hS).image _
  refine ⟨T,hT,?_⟩
  unfold cascadeAtomAverageLaw
  apply (ae_map_iff (by fun_prop) hT.measurableSet).mpr
  apply (Measure.ae_prod_iff_ae_ae (hT.measurableSet.preimage (by fun_prop))).mpr
  filter_upwards [hν] with x hx
  filter_upwards [hν] with y hy
  exact ⟨(x,y),⟨hx,hy⟩,rfl⟩

theorem cascadeAtomBounds_top_atom_of_finite_support (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (S : Set ℝ) (hS : S.Finite) (hμ : ∀ᵐ x ∂μ, x ∈ S) :
    ∃ b : ℝ, μ {b} ≠ 0 ∧ ∀ᵐ x ∂μ, x ≤ b := by
  classical
  let T := {x : ℝ | x ∈ S ∧ μ {x} ≠ 0}
  have hT : T.Finite := hS.subset (fun x hx => hx.1)
  letI := hS.fintype
  have hnull (a : S) : ∀ᵐ x ∂μ, μ {a.val}=0 → x≠a.val := by
    by_cases ha : μ {a.val}=0
    · have hh : ∀ᵐ x ∂μ, x≠a.val := by
        rw [ae_iff]
        simpa using ha
      exact hh.mono (fun x hx _ => hx)
    · exact Filter.Eventually.of_forall (fun x h => (ha h).elim)
  have hAE : ∀ᵐ x ∂μ, x ∈ T := by
    filter_upwards [hμ,ae_all_iff.mpr hnull] with x hx hall
    exact ⟨hx,fun hz => hall ⟨x,hx⟩ hz rfl⟩
  obtain ⟨a,ha⟩ := hAE.exists
  obtain ⟨b,hb,hmax⟩ := hT.toFinset.exists_max_image (fun x : ℝ => x)
    ⟨a,hT.mem_toFinset.mpr ha⟩
  refine ⟨b,(hT.mem_toFinset.mp hb).2,?_⟩
  exact hAE.mono (fun x hx => hmax x (hT.mem_toFinset.mpr hx))

theorem cascadeAtomBounds_top_atom_of_smoothing_atom (ν μ : Measure ℝ)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hν : ∀ᵐ w ∂ν, 0<w)
    (hfix : μ=cascadeAtomAverageLaw (cascadeAtomProductLaw ν μ))
    (ha : ∃ a : ℝ, μ {a}≠0) :
    ∃ b : ℝ, μ {b}≠0 ∧ ∀ᵐ x ∂μ, x≤b := by
  obtain ⟨a,ha,hmax⟩ := cascadeAtomBounds_exists_maximal_atom μ ha
  obtain ⟨S,hS,hAE⟩ := cascadeAtomAverageLaw_finite_support_of_saturation
    (cascadeAtomProductLaw ν μ) (μ {a}) ha (measure_ne_top μ {a})
    (cascadeAtomProductLaw_singleton_le ν μ hν _ hmax) a (by rw [← hfix])
  obtain ⟨T,hT,hTae⟩ := cascadeAtomAverageLaw_finite_support _ S hS hAE
  rw [← hfix] at hTae
  exact cascadeAtomBounds_top_atom_of_finite_support μ T hT hTae

end ProSto.Martingales
