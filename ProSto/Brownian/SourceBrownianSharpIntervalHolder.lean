import ProSto.Brownian.BmFullSourceTheorem

/-! The exact range of positive Hölder exponents on every bounded interval
with two distinct points, all on the same Brownian event. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian

/-- Every exponent at least one half is excluded on every nontrivial interval,
also for open and unbounded intervals. -/
theorem brownian_no_holder_any_nontrivial_interval {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hm : ∀ t, Measurable (B t)) (hi : HasIndepIncrements B P)
    (hl : ∀ s t : ℝ≥0, s ≤ t → HasLaw (fun ω => B t ω-B s ω) (gaussianReal 0 (t-s)) P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω)) :
    ∀ᵐ ω ∂P, ∀ S : Set ℝ≥0, S.OrdConnected → (∃ a ∈ S, ∃ b ∈ S, a < b) →
      ∀ γ : ℝ≥0, 1/2 ≤ γ → ∀ C, ¬HolderOnWith C γ (fun t => B t ω) S := by
  filter_upwards [regbm_no_holderOnWith_ge_half P B hm hi hl hc] with ω hw
  rintro S hS ⟨a,ha,b,hb,hab⟩ γ hg C hC
  exact hw a b hab γ hg C (hC.mono (hS.out ha hb))

/-- For the given original scalar Brownian process, on one full event the
Hölder exponents on every bounded nontrivial interval are exactly the
positive exponents below one half. Endpoints may or may not belong to the interval. -/
theorem brownian_sharp_holder_every_bounded_interval {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hm : ∀ t, Measurable (B t)) (hi : HasIndepIncrements B P)
    (hl : ∀ s t : ℝ≥0, s ≤ t → HasLaw (fun ω => B t ω-B s ω) (gaussianReal 0 (t-s)) P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω)) :
    ∀ᵐ ω ∂P, ∀ S : Set ℝ≥0, S.OrdConnected → BddAbove S →
      (∃ a ∈ S, ∃ b ∈ S, a < b) → ∀ γ : ℝ≥0, 0 < γ →
      ((∃ C : ℝ≥0, HolderOnWith C γ (fun t => B t ω) S) ↔ γ < 1/2) := by
  filter_upwards [bm_arbitrary_initial_all_subcritical_holder P B hm hi hl hc,
    brownian_no_holder_any_nontrivial_interval P B hm hi hl hc] with ω hsub hcrit
  rintro S hS ⟨T,hT⟩ ⟨a,ha,b,hb,hab⟩ γ hγ
  constructor
  · rintro ⟨C,hC⟩
    by_contra! hg
    exact hcrit S hS ⟨a,ha,b,hb,hab⟩ γ hg C hC
  · intro hg
    have hpos : 0 < (γ:ℝ) := by exact_mod_cast hγ
    have hhalf : (γ:ℝ) < 1/2 := by exact_mod_cast hg
    obtain ⟨C,hC⟩ := hsub T γ hpos hhalf
    exact ⟨C,fun s hs t ht => hC s t (hT hs) (hT ht)⟩

/-- Existence at both types of state space and sharp regularity of the
constructed scalar observation, with no Brownian model supplied as data. -/
theorem source_brownian_existence_and_sharp_holder (d : ℕ) :
    (∃ P : Measure (BrownianSourceVectorSample d), IsProbabilityMeasure P ∧
      ∃ F : Filtration ℝ≥0 (inferInstance : MeasurableSpace (BrownianSourceVectorSample d)),
      ∃ B : ℝ≥0 → BrownianSourceVectorSample d → Fin d → ℝ, IsSourceFilteredBrownian d P F B) ∧
    IsBrownianReal brownianSourceScalarModel preBrownianNormalProduct ∧
    (∀ᵐ ω ∂preBrownianNormalProduct, ∀ S : Set ℝ≥0, S.OrdConnected → BddAbove S →
      (∃ a ∈ S, ∃ b ∈ S, a < b) → ∀ γ : ℝ≥0, 0 < γ →
      ((∃ C : ℝ≥0, HolderOnWith C γ (fun t => brownianSourceScalarModel t ω) S) ↔ γ < 1/2)) := by
  have hB := brownianSourceScalarModel_isBrownian
  refine ⟨bm_source_all_dimensions_exist d,hB,
    brownian_sharp_holder_every_bounded_interval _ _ brownianSourceScalarModel_measurable
      hB.toIsPreBrownianReal.hasIndepIncrements (fun s t hst => ?_) hB.cont⟩
  have hdist : nndist (t:ℝ) (s:ℝ) = t-s := by
    apply NNReal.eq
    simp only [coe_nndist,Real.dist_eq]
    rw [abs_of_nonneg (sub_nonneg.mpr (show (s:ℝ)≤t from hst)),NNReal.coe_sub hst]
  convert hB.toIsPreBrownianReal.hasLaw_sub t s using 1
  congr 1
  exact hdist.symm

end ProSto.Brownian
