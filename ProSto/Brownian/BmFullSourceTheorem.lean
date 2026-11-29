import ProSto.Brownian.BmSourceExistenceSubcritical
import ProSto.Brownian.BmArbitrarySubcriticalHolder
import ProSto.Brownian.RegbmFullSourceTheorem

/-! The full source bm endpoint, closing the deferred critical exclusion via
LLIMB/regbm, together with the accepted actual Hilbert-series construction.
The higher-moment argument is also supplied for arbitrary Brownian processes.
-/
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem bm_full_source_regularity {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0→Ω→ℝ)
    (hm : ∀t,Measurable (B t)) (hi : HasIndepIncrements B P)
    (hl : ∀s t : ℝ≥0,s≤t→HasLaw (fun ω=>B t ω-B s ω) (gaussianReal 0 (t-s)) P)
    (hc : ∀ᵐ ω ∂P,Continuous (fun t=>B t ω)) :
    ∀ᵐ ω ∂P,
      (∀T:ℝ≥0,∀γ:ℝ,0<γ→γ<1/2→∃C:ℝ≥0,∀s t:ℝ≥0,s≤T→t≤T→
        edist (B s ω) (B t ω)≤C*edist s t^γ) ∧
      (∀S:Set ℝ≥0,S.OrdConnected→(∃a∈S,∃b∈S,a<b)→∀C:ℝ≥0,
        ¬HolderOnWith C (1/2) (fun t=>B t ω) S) := by
  filter_upwards [bm_arbitrary_initial_all_subcritical_holder P B hm hi hl hc,
    regbm_no_half_holder_any_interval P B hm hi hl hc] with ω hsub hcrit
  exact ⟨hsub,hcrit⟩

/-- Actual scalar existence with all subcritical exponents and the excluded
critical exponent on every nontrivial interval, on the same sample space. -/
theorem bm_source_scalar_exists_full :
    IsBrownianReal brownianSourceScalarModel preBrownianNormalProduct ∧
      (∀ᵐ ω ∂preBrownianNormalProduct,
        (∀T:ℝ≥0,∀γ:ℝ,0<γ→γ<1/2→∃C:ℝ≥0,∀s t:ℝ≥0,s≤T→t≤T→
          edist (brownianSourceScalarModel s ω) (brownianSourceScalarModel t ω)≤C*edist s t^γ) ∧
        (∀S:Set ℝ≥0,S.OrdConnected→(∃a∈S,∃b∈S,a<b)→∀C:ℝ≥0,
          ¬HolderOnWith C (1/2) (fun t=>brownianSourceScalarModel t ω) S)) := by
  refine ⟨brownianSourceScalarModel_isBrownian,?_⟩
  have hB := brownianSourceScalarModel_isBrownian
  apply bm_full_source_regularity _ _ brownianSourceScalarModel_measurable
    hB.toIsPreBrownianReal.hasIndepIncrements _ hB.cont
  intro s t hst
  have hdist : nndist (t:ℝ) (s:ℝ)=t-s := by
    apply NNReal.eq
    simp only [coe_nndist,Real.dist_eq]
    rw [abs_of_nonneg (sub_nonneg.mpr (show (s:ℝ)≤t from hst)),NNReal.coe_sub hst]
  convert hB.toIsPreBrownianReal.hasLaw_sub t s using 1
  congr 1
  exact hdist.symm

/-- All finite-dimensional source Brownian models are actual constructions;
the scalar model has exactly the regularity claimed by bm. -/
theorem bm_full_source (d:ℕ) :
    (∃P:Measure (BrownianSourceVectorSample d),IsProbabilityMeasure P ∧
      ∃F:Filtration ℝ≥0 (inferInstance:MeasurableSpace (BrownianSourceVectorSample d)),
      ∃B:ℝ≥0→BrownianSourceVectorSample d→Fin d→ℝ,IsSourceFilteredBrownian d P F B) ∧
    IsBrownianReal brownianSourceScalarModel preBrownianNormalProduct ∧
      (∀ᵐ ω ∂preBrownianNormalProduct,
        (∀T:ℝ≥0,∀γ:ℝ,0<γ→γ<1/2→∃C:ℝ≥0,∀s t:ℝ≥0,s≤T→t≤T→
          edist (brownianSourceScalarModel s ω) (brownianSourceScalarModel t ω)≤C*edist s t^γ) ∧
        (∀S:Set ℝ≥0,S.OrdConnected→(∃a∈S,∃b∈S,a<b)→∀C:ℝ≥0,
          ¬HolderOnWith C (1/2) (fun t=>brownianSourceScalarModel t ω) S)) :=
  ⟨bm_source_all_dimensions_exist d,bm_source_scalar_exists_full⟩
end ProSto.Brownian
