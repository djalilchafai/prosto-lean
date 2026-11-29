import ProSto.Martingales.RecruitmentActualRanks

/-! Actual iid atomless observations have no ties on one probability-one
event; this is derived rather than supplied as a source rank-law contract. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Martingales

theorem recruitment_atomless_product_diagonal (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    (μ.prod μ) {p : ℝ × ℝ | p.1=p.2}=0 := by
  have hs : MeasurableSet {p : ℝ × ℝ | p.1=p.2} := isClosed_eq continuous_fst continuous_snd |>.measurableSet
  rw [Measure.prod_apply hs]
  have he (x : ℝ) : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1=p.2} = {x} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff, eq_comm]
  simp only [he, measure_singleton, lintegral_zero]

theorem recruitment_iid_no_ties_ae
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (Z : Fin N → Ω → ℝ) (hZ : ∀ i, Measurable (Z i))
    (hl : ∀ i, HasLaw (Z i) μ P) (hi : iIndepFun Z P) :
    ∀ᵐ ω ∂P, Function.Injective (fun i => Z i ω) := by
  have hp (i j : Fin N) : ∀ᵐ ω ∂P, Z i ω=Z j ω → i=j := by
    by_cases hij : i=j
    · exact Filter.Eventually.of_forall fun _ _ => hij
    have hs : MeasurableSet {p : ℝ × ℝ | p.1=p.2} := isClosed_eq continuous_fst continuous_snd |>.measurableSet
    have hpair := (hi.indepFun hij).hasLaw_prod (hl i) (hl j)
    have hz := recruitment_atomless_product_diagonal μ
    rw [← hpair.map_eq, Measure.map_apply ((hZ i).prodMk (hZ j)) hs] at hz
    change P {ω | Z i ω=Z j ω}=0 at hz
    have hn : ∀ᵐ ω ∂P, Z i ω ≠ Z j ω := by
      rw [ae_iff]
      simpa only [not_not] using hz
    filter_upwards [hn] with ω hω
    exact fun he => False.elim (hω he)
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (hp i))] with ω hω
  exact hω

end ProSto.Martingales
