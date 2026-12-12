import ProSto.Martingales.RecruitmentExchangeableRankAtoms
import ProSto.Martingales.RecruitmentPermutationCode
import Mathlib.MeasureTheory.Constructions.Pi

/-! Actual iid atomless scores induce the product of uniform relative-rank
laws. Neither uniformity nor independence of the ranks is a hypothesis. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Martingales

theorem recruitment_actual_code_on_permutation {Ω : Type*} {N : ℕ}
    (Z : Fin N → Ω → ℝ) (ω : Ω) (hinj : Function.Injective (fun i => Z i ω))
    (σ : Equiv.Perm (Fin N)) (hσ : ω ∈ recruitmentPermutationEvent Z σ) :
    (fun i => recruitmentRelativeRank Z i ω)=recruitmentPermutationCode σ := by
  funext i
  apply Fin.ext
  change (Finset.univ.filter (fun j : Fin i.val => Z i ω < Z ⟨j.val,j.isLt.trans i.isLt⟩ ω)).card =
    (Finset.univ.filter (fun j : Fin i.val => σ ⟨j.val,j.isLt.trans i.isLt⟩ < σ i)).card
  congr 1
  apply Finset.filter_congr
  intro j _
  rw [← hσ _, ← hσ _, recruitment_absolute_rank_comparison Z ω hinj]

private instance recruitment_uniformOfFinset_univ_probability (n : ℕ) :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin (n+1)))) := by
  constructor
  rw [Measure.uniformOfFinset_apply]
  simp
  refine ENNReal.div_self ?_ ?_ <;> simp

def recruitmentRankProduct (N : ℕ) : Measure (∀ i : Fin N, Fin (i.val+1)) :=
  Measure.pi (fun i => Measure.uniformOfFinset (Finset.univ : Finset (Fin (i.val+1))))

instance recruitmentRankProduct_probability (N : ℕ) : IsProbabilityMeasure (recruitmentRankProduct N) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi _))

theorem recruitmentRankProduct_singleton {N : ℕ} (a : ∀ i : Fin N, Fin (i.val+1)) :
    recruitmentRankProduct N {a}=(N.factorial : ℝ≥0∞)⁻¹ := by
  classical
  change Measure.pi _ {a} = _
  rw [Measure.pi_singleton]
  simp only [Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _), Finset.card_univ]
  rw [← ENNReal.prod_inv_distrib (fun i _ j _ _ => Or.inr (by simp))]
  congr 1
  have hc := recruitment_rank_code_card N
  rw [Fintype.card_pi] at hc
  exact_mod_cast hc

theorem recruitment_relative_rank_joint_law
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (Z : Fin N → Ω → ℝ) (hZ : ∀ i, Measurable (Z i))
    (hl : ∀ i, HasLaw (Z i) μ P) (hi : iIndepFun Z P) :
    HasLaw (fun ω i => recruitmentRelativeRank Z i ω) (recruitmentRankProduct N) P := by
  classical
  have hm : Measurable (fun ω i => recruitmentRelativeRank Z i ω) :=
    measurable_pi_iff.mpr (fun i => recruitmentRelativeRank_measurable Z hZ i)
  refine ⟨hm.aemeasurable, Measure.ext_of_singleton (fun a => ?_)⟩
  rw [Measure.map_apply hm (measurableSet_singleton a), recruitmentRankProduct_singleton]
  obtain ⟨σ,rfl⟩ := (recruitmentPermutationCode_bijective N).surjective a
  have he : (fun ω i => recruitmentRelativeRank Z i ω) ⁻¹' {recruitmentPermutationCode σ}
      =ᵐ[P] recruitmentPermutationEvent Z σ := by
    filter_upwards [recruitment_iid_no_ties_ae P μ Z hZ hl hi] with ω hω
    change ((fun i => recruitmentRelativeRank Z i ω)=recruitmentPermutationCode σ) ↔ _
    constructor
    · intro ha
      let τ := recruitmentOrderPermutation Z ω hω
      have hτ : ω ∈ recruitmentPermutationEvent Z τ := fun _ => rfl
      have hcode := recruitment_actual_code_on_permutation Z ω hω τ hτ
      have hτσ := recruitmentPermutationCode_injective N (hcode.symm.trans ha)
      simpa only [hτσ] using hτ
    · exact recruitment_actual_code_on_permutation Z ω hω σ
  rw [measure_congr he]
  exact recruitment_permutation_atom_probability P μ Z hZ hl hi σ

theorem recruitment_relative_rank_marginal_law
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (Z : Fin N → Ω → ℝ) (hZ : ∀ i, Measurable (Z i))
    (hl : ∀ i, HasLaw (Z i) μ P) (hi : iIndepFun Z P) (i : Fin N) :
    HasLaw (recruitmentRelativeRank Z i) (Measure.uniformOfFinset (Finset.univ : Finset (Fin (i.val+1)))) P := by
  exact (measurePreserving_eval (fun j : Fin N =>
    Measure.uniformOfFinset (Finset.univ : Finset (Fin (j.val+1)))) i).comp_hasLaw
      (recruitment_relative_rank_joint_law P μ Z hZ hl hi)

theorem recruitment_relative_rank_independent
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (Z : Fin N → Ω → ℝ) (hZ : ∀ i, Measurable (Z i))
    (hl : ∀ i, HasLaw (Z i) μ P) (hi : iIndepFun Z P) :
    iIndepFun (recruitmentRelativeRank Z) P := by
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun i =>
    (recruitmentRelativeRank_measurable Z hZ i).aemeasurable)).mpr
  rw [(recruitment_relative_rank_joint_law P μ Z hZ hl hi).map_eq]
  exact congrArg Measure.pi (funext (fun i =>
    (recruitment_relative_rank_marginal_law P μ Z hZ hl hi i).map_eq.symm))

end ProSto.Martingales
