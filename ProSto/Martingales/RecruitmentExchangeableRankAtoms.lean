import ProSto.Martingales.RecruitmentNoTies
import ProSto.Martingales.RecruitmentRankMeasurability
import ProSto.Martingales.RecruitmentOrderPermutation

/-! Uniform actual absolute rank permutations, derived from iid continuous
scores by exchangeability and the probability-one no-ties partition. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Martingales

theorem recruitmentAbsoluteRankZero_reindex {Ω : Type*} {N : ℕ}
    (Z : Fin N → Ω → ℝ) (e : Equiv.Perm (Fin N)) (ω : Ω) (i : Fin N) :
    recruitmentAbsoluteRankZero (fun j ω => Z (e j) ω) i ω = recruitmentAbsoluteRankZero Z (e i) ω := by
  classical
  simpa only [recruitmentAbsoluteRankZero, Finset.card_eq_sum_ones, Finset.sum_filter] using
    Equiv.sum_comp e (fun j => if Z (e i) ω < Z j ω then (1 : ℕ) else 0)

theorem recruitmentAbsoluteRank_reindex {Ω : Type*} {N : ℕ}
    (Z : Fin N → Ω → ℝ) (e : Equiv.Perm (Fin N)) (ω : Ω) (i : Fin N) :
    recruitmentAbsoluteRank (fun j ω => Z (e j) ω) i ω = recruitmentAbsoluteRank Z (e i) ω :=
  Fin.ext (recruitmentAbsoluteRankZero_reindex Z e ω i)

def recruitmentPermutationEvent {Ω : Type*} {N : ℕ}
    (Z : Fin N → Ω → ℝ) (σ : Equiv.Perm (Fin N)) : Set Ω :=
  {ω | ∀ i, recruitmentAbsoluteRank Z i ω=σ i}

theorem recruitmentPermutationEvent_measurable
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (Z : Fin N → Ω → ℝ)
    (hZ : ∀ i, Measurable (Z i)) (σ : Equiv.Perm (Fin N)) : MeasurableSet (recruitmentPermutationEvent Z σ) := by
  have he : recruitmentPermutationEvent Z σ = ⋂ i : Fin N, {ω | recruitmentAbsoluteRank Z i ω=σ i} := by
    ext ω
    simp [recruitmentPermutationEvent]
  rw [he]
  exact MeasurableSet.iInter (fun i => measurableSet_eq_fun (recruitmentAbsoluteRank_measurable Z hZ i) measurable_const)

theorem recruitment_permutation_atoms_equal
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) (Z : Fin N → Ω → ℝ) (hZ : ∀ i, Measurable (Z i))
    (hl : ∀ i, HasLaw (Z i) μ P) (hi : iIndepFun Z P) (σ : Equiv.Perm (Fin N)) :
    P (recruitmentPermutationEvent Z σ)=P (recruitmentPermutationEvent Z (Equiv.refl _)) := by
  classical
  let e := σ.symm
  have heq (i j : Fin N) : IdentDistrib (Z i) (Z j) P P :=
    ⟨(hl i).aemeasurable,(hl j).aemeasurable,(hl i).map_eq.trans (hl j).map_eq.symm⟩
  let rankObs := fun (x : Fin N → ℝ) (i : Fin N) => recruitmentAbsoluteRank (fun j (y : Fin N → ℝ) => y j) i x
  have hm : Measurable rankObs := measurable_pi_iff.mpr
    (fun i => recruitmentAbsoluteRank_measurable _ (fun j => measurable_pi_apply j) i)
  have hc := (iidSource_finite_exchangeability Z hZ hi heq e).comp hm
  have h := hc.measure_mem_eq (measurableSet_singleton (id : Fin N → Fin N))
  change P {ω | (fun i => recruitmentAbsoluteRank Z i ω)=id} =
    P {ω | (fun i => recruitmentAbsoluteRank (fun j ω => Z (e j) ω) i ω)=id} at h
  have hleft : {ω | (fun i => recruitmentAbsoluteRank Z i ω)=id} =
      recruitmentPermutationEvent Z (Equiv.refl _) := by
    ext ω
    simp [recruitmentPermutationEvent, funext_iff]
  have hright : {ω | (fun i => recruitmentAbsoluteRank (fun j ω => Z (e j) ω) i ω)=id} =
      recruitmentPermutationEvent Z σ := by
    ext ω
    constructor
    · intro hω i
      have hh := congrFun hω (σ i)
      simpa only [recruitmentAbsoluteRank_reindex, e, Equiv.symm_apply_apply, id_eq] using hh
    · intro hω
      funext i
      rw [recruitmentAbsoluteRank_reindex, hω (e i)]
      exact σ.apply_symm_apply i
  rw [hleft, hright] at h
  exact h.symm

theorem recruitment_permutation_atom_probability
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (Z : Fin N → Ω → ℝ) (hZ : ∀ i, Measurable (Z i))
    (hl : ∀ i, HasLaw (Z i) μ P) (hi : iIndepFun Z P) (σ : Equiv.Perm (Fin N)) :
    P (recruitmentPermutationEvent Z σ)=(N.factorial : ℝ≥0∞)⁻¹ := by
  classical
  let E := recruitmentPermutationEvent Z
  have hd : Pairwise (Function.onFun Disjoint E) := by
    intro σ τ hστ
    apply Set.disjoint_left.mpr
    intro ω hσ hτ
    apply hστ
    exact Equiv.ext (fun i => (hσ i).symm.trans (hτ i))
  have hu : P (⋃ σ, E σ)=1 := by
    have hae : (⋃ σ, E σ) =ᵐ[P] Set.univ := by
      filter_upwards [recruitment_iid_no_ties_ae P μ Z hZ hl hi] with ω hω
      have hm : ω ∈ ⋃ σ, E σ := Set.mem_iUnion.mpr ⟨recruitmentOrderPermutation Z ω hω, fun _ => rfl⟩
      simp [hm]
    rw [measure_congr hae, measure_univ]
  rw [measure_iUnion hd (recruitmentPermutationEvent_measurable Z hZ)] at hu
  have he (τ : Equiv.Perm (Fin N)) : P (E τ)=P (E (Equiv.refl _)) :=
    recruitment_permutation_atoms_equal P μ Z hZ hl hi τ
  simp only [he, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hu
  have hc : (Fintype.card (Equiv.Perm (Fin N)) : ℝ≥0∞) ≠ 0 := by simp
  have h := congrArg (fun x : ℝ≥0∞ => (Fintype.card (Equiv.Perm (Fin N)) : ℝ≥0∞)⁻¹*x) hu
  simp only [← mul_assoc, ENNReal.inv_mul_cancel hc (by simp), one_mul, mul_one] at h
  rw [he]
  simpa only [Fintype.card_perm, Fintype.card_fin] using h

end ProSto.Martingales
