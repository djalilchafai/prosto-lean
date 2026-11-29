import ProSto.Conditioning.ArchivedConditionalRationalCDFVersions

/-! Dirac repair of a common exceptional set in the conditional CDF construction,
`ch-conditionnement.tex`, lines 1071–1073. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Conditioning

/-- Change the entire rational section at y if y belongs to N. -/
def sourceDiracRepair {F : Type*} (f : F → ℚ → ℝ) (N : Set F) (z₀ : ℝ) (y : F) : ℚ → ℝ := by
  classical
  exact if y ∈ N then sourcePointMassRationalCDF z₀ else f y

/-- The repair works on any common measurable null set outside which the
rational sections have the CDF properties. Versions agree simultaneously
as functions of q, and the repaired CDF has the stated properties for every y. -/
theorem source_dirac_repair_on_exception
    {F : Type*} [MeasurableSpace F] (ν : Measure F) (f : F → ℚ → ℝ)
    (hf : Measurable f) (N : Set F) (hN : MeasurableSet N) (hzero : ν N = 0)
    (hgood : ∀ y ∉ N, IsRatStieltjesPoint f y) (z₀ : ℝ) :
    let g := sourceDiracRepair f N z₀
    IsMeasurableRatCDF g ∧ g =ᵐ[ν] f ∧
      (∀ y ∈ N, ∀ q : ℚ, g y q = if z₀ ≤ (q:ℝ) then 1 else 0) ∧
      (∀ y ∉ N, g y = f y) := by
  intro g
  classical
  have hreg (y : F) : IsRatStieltjesPoint g y :=
    IsRatStieltjesPoint.ite (fun a : F => a ∈ N)
      (fun _ => sourcePointMassRationalCDF_isRatStieltjesPoint z₀ y) (hgood y)
  have heq (y : F) (hy : y ∉ N) : g y = f y := by
    simp [g, sourceDiracRepair,hy]
  refine ⟨⟨hreg,Measurable.ite hN measurable_const hf⟩,?_,?_,heq⟩
  · filter_upwards [show ∀ᵐ y ∂ν, y ∉ N from ae_iff.mpr (by simpa using hzero)] with y hy
    exact heq y hy
  · intro y hy q
    simp [g, sourceDiracRepair,hy,sourcePointMassRationalCDF]

/-- On the original probability space there are actual versions and one
common null set to which the repair applies. Its integral on every measurable
base event retains the original half-line probability. -/
theorem source_original_conditional_cdf_dirac_fallback
    {Ω F : Type*} [MeasurableSpace Ω] [MeasurableSpace F]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → F) (Z : Ω → ℝ)
    (hY : Measurable Y) (hZ : Measurable Z) (z₀ : ℝ) :
    let ν := P.map Y
    let ρ := P.map (fun ω => (Y ω, Z ω))
    ∃ (f : F → ℚ → ℝ) (N : Set F), Measurable f ∧ MeasurableSet N ∧ ν N = 0 ∧
      let g := sourceDiracRepair f N z₀
      IsMeasurableRatCDF g ∧ g =ᵐ[ν] f ∧
      (∀ y ∈ N, ∀ q : ℚ, g y q = if z₀ ≤ (q:ℝ) then 1 else 0) ∧
      (∀ y ∉ N, g y = f y ∧ ∀ q : ℚ,
        ENNReal.ofReal (g y q) = (jointRationalHalfLineSubmeasure ρ q).rnDeriv ν y) ∧
      ∀ (q : ℚ) (B : Set F), MeasurableSet B →
        (P {ω | Y ω ∈ B ∧ Z ω ≤ (q : ℝ)}).toReal = ∫ y in B, g y q ∂ν := by
  intro ν ρ
  obtain ⟨f,N,hf,hN,hzero,_,hI,hprop⟩ :=
    source_archived_rational_cdf_versions_single_exception P Y Z hY hZ
  have hh := source_dirac_repair_on_exception ν f hf N hN hzero
    (fun y hy => (hprop y hy).1) z₀
  obtain ⟨hreg,heq,hinside,houtside⟩ := hh
  refine ⟨f,N,hf,hN,hzero,hreg,heq,hinside,?_,?_⟩
  · intro y hy
    exact ⟨houtside y hy, fun q => by rw [houtside y hy]; exact (hprop y hy).2 q⟩
  · intro q B hB
    rw [hI q B hB]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (s := B) heq] with y hy
    exact (congrFun hy q).symm

end ProSto.Conditioning
