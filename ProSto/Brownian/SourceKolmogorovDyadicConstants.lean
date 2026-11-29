import ProSto.Brownian.SourceKolmogorovDyadicTail
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Order.IsLUB

/-! The random finite-prefix maximum and the one-event reduction to a countable
increasing sequence of exponents for the actual original dyadic increments. -/
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
noncomputable section
namespace ProSto.Brownian

/-- The normalized dyadic norm used in the finite exceptional prefix. -/
def kolmogorovScaledEdge {Ω E : Type*} [NormedAddCommGroup E] (X : ℝ≥0 → Ω → E)
    (γ : ℝ) (n : ℕ) (i : Fin (2^n)) (ω : Ω) : ℝ≥0 :=
  ⟨(2 : ℝ)^(γ*n) * kolmogorovEdgeNorm X n i ω, by dsimp [kolmogorovEdgeNorm]; positivity⟩

/-- The inclusive finite prefix, including level N as in the source footnote. -/
def kolmogorovPrefixMaximum {Ω E : Type*} [NormedAddCommGroup E] (X : ℝ≥0 → Ω → E)
    (γ : ℝ) (ω : Ω) (N : ℕ) : ℝ≥0 :=
  max 1 ((Finset.range (N+1)).sup (fun n => Finset.univ.sup (fun i => kolmogorovScaledEdge X γ n i ω)))

/-- For each subcritical exponent the coefficient is a measurable random variable.
On a measurable full event it equals the actual finite maximum in the footnote. -/
theorem kolmogorov_measurable_edge_maximum {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → E)
    (p ε c γ : ℝ) (hp : 0 < p) (hγ : γ < ε/p) (hM : ∀ s t : ℝ≥0,
      Integrable (fun ω => ‖X s ω-X t ω‖^p) P ∧
      (∫ ω, ‖X s ω-X t ω‖^p ∂P) ≤ c * |(s : ℝ)-(t : ℝ)|^(1+ε)) :
    ∃ (A : Set Ω) (C : Ω → ℝ≥0), MeasurableSet A ∧ P A = 1 ∧ Measurable C ∧
    ∀ ω ∈ A, (∃ N : ℕ, (∀ n ≥ N, ∀ i, kolmogorovEdgeNorm X n i ω ≤ (2 : ℝ)^(-γ*n)) ∧
        C ω = kolmogorovPrefixMaximum X γ ω N) ∧
      ∀ n i, kolmogorovEdgeNorm X n i ω ≤ (C ω : ℝ)*(2 : ℝ)^(-γ*n) := by
  let z := kolmogorovScaledEdge X γ
  have hz (n i) : AEMeasurable (fun ω => (z n i ω : ℝ≥0∞)) P := by
    let D := kolmogorovEdgeNorm X n i
    have hd : AEMeasurable (fun ω => D ω^p) P := (hM _ _).1.aestronglyMeasurable.aemeasurable
    have hh := (Real.continuous_rpow_const (one_div_nonneg.mpr hp.le)).measurable.comp_aemeasurable hd
    have hnorm : AEMeasurable D P := by
      change AEMeasurable (fun ω => ‖X _ ω - X _ ω‖) P
      simpa only [Function.comp_def, D, kolmogorovEdgeNorm, ← Real.rpow_mul (norm_nonneg _),
        mul_one_div_cancel hp.ne', Real.rpow_one] using hh
    have heq (ω : Ω) : ENNReal.ofReal ((2:ℝ)^(γ*n) * D ω) = (z n i ω : ℝ≥0∞) := by
      change ENNReal.ofReal ((z n i ω : ℝ≥0) : ℝ) = _
      exact ENNReal.ofReal_coe_nnreal
    simpa only [Function.comp_def, heq] using
      ENNReal.measurable_ofReal.comp_aemeasurable (hnorm.const_mul ((2:ℝ)^(γ*n)))
  let Z (n i) := (hz n i).mk _
  have he : ∀ᵐ ω ∂P, ∀ n i, Z n i ω = (z n i ω : ℝ≥0∞) :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun i => (hz n i).ae_eq_mk.symm
  let M (ω : Ω) := max 1 (⨆ n, ⨆ i, Z n i ω)
  let C (ω : Ω) := (M ω).toNNReal
  have hCm : Measurable C :=
    (measurable_const.max (Measurable.iSup fun n => Measurable.iSup
      fun i => (hz n i).measurable_mk)).ennreal_toNNReal
  obtain ⟨A, hAm, hA, hGood⟩ := (kolmogorov_source_summable_bad_levels P X p ε c γ hp hγ hM).2
  obtain ⟨B, hBsub, hBm, hBz⟩ := exists_measurable_superset_of_null (ae_iff.mp he)
  have hFull : ∀ᵐ ω ∂P, ω ∈ A ∩ Bᶜ :=
    by
      have ha : ∀ᵐ ω ∂P, ω ∈ A := (mem_ae_iff_prob_eq_one hAm).mpr hA
      have hb : ∀ᵐ ω ∂P, ω ∈ Bᶜ := ae_iff.mpr (by simpa using hBz)
      exact ha.and hb
  refine ⟨A ∩ Bᶜ, C, hAm.inter hBm.compl, (mem_ae_iff_prob_eq_one (hAm.inter hBm.compl)).mp hFull,
    hCm, fun ω hω => ?_⟩
  have hw : ∀ n i, Z n i ω = (z n i ω : ℝ≥0∞) := by
    by_contra h
    exact hω.2 (hBsub h)
  obtain ⟨N, hN⟩ := hGood ω hω.1
  let K := kolmogorovPrefixMaximum X γ ω N
  have hK : 1 ≤ K := le_max_left _ _
  have heq (n : ℕ) : (2 : ℝ)^(-γ*n) = ((2 : ℝ)^(γ*n))⁻¹ := by
    rw [← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    ring
  have hn (n : ℕ) (i : Fin (2^n)) : z n i ω ≤ K := by
    by_cases h : n ≤ N
    · exact ((Finset.le_sup (f := fun i => z n i ω) (Finset.mem_univ i)).trans
        (Finset.le_sup (f := fun n => Finset.univ.sup (fun i => z n i ω))
          (Finset.mem_range.mpr (by omega : n < N+1)))).trans (le_max_right _ _)
    · apply le_trans _ hK
      change (2 : ℝ)^(γ*n) * kolmogorovEdgeNorm X n i ω ≤ 1
      have hh := hN n (by omega) i
      rw [heq] at hh
      exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (mul_inv_cancel₀ (by positivity))
  have hzM (n i) : (z n i ω : ℝ≥0∞) ≤ M ω := by
    rw [← hw n i]
    apply le_trans _ (le_max_right _ _)
    exact le_iSup_of_le n (le_iSup_of_le i le_rfl)
  have hmK : M ω = K := by
    apply le_antisymm
    · apply max_le (by exact_mod_cast hK)
      exact iSup_le fun n => iSup_le fun i => (hw n i).symm ▸ ENNReal.coe_le_coe.mpr (hn n i)
    · dsimp only [K, kolmogorovPrefixMaximum]
      rw [ENNReal.coe_max, ENNReal.coe_one]
      apply max_le (le_max_left _ _)
      rw [ENNReal.coe_finset_sup]
      apply Finset.sup_le
      intro n _
      rw [ENNReal.coe_finset_sup]
      exact Finset.sup_le fun i _ => hzM n i
  have hCK : C ω = K := by simp [C, hmK]
  refine ⟨⟨N,hN,hCK⟩, fun n i => ?_⟩
  rw [hCK, heq, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact (mul_comm _ _).trans_le (show (z n i ω : ℝ) ≤ K from hn n i)

/-- Intersect the full events for an increasing sequence γᵣ tending to ε/p.
On that single intersection all subcritical exponents control the original dyadic edges. -/
theorem kolmogorov_dyadic_common_event {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → E)
    (p ε c : ℝ) (hp : 0 < p) (hε : 0 < ε) (hM : ∀ s t : ℝ≥0,
      Integrable (fun ω => ‖X s ω-X t ω‖^p) P ∧
      (∫ ω, ‖X s ω-X t ω‖^p ∂P) ≤ c * |(s : ℝ)-(t : ℝ)|^(1+ε)) :
    ∃ (u : ℕ → ℝ) (A : ℕ → Set Ω) (C : ℕ → Ω → ℝ≥0),
      StrictMono u ∧ (∀ r, u r ∈ Ioo 0 (ε/p)) ∧ Tendsto u atTop (𝓝 (ε/p)) ∧
      (∀ r, MeasurableSet (A r) ∧ P (A r) = 1 ∧ Measurable (C r) ∧
        ∀ ω ∈ A r, ∀ n i, kolmogorovEdgeNorm X n i ω ≤ C r ω * (2 : ℝ)^(-u r*n)) ∧
      MeasurableSet (⋂ r, A r) ∧ P (⋂ r, A r) = 1 ∧
      ∀ γ : ℝ, 0 < γ → γ < ε/p → ∃ r, γ < u r ∧
        ∀ ω ∈ ⋂ j, A j, ∀ n i, kolmogorovEdgeNorm X n i ω ≤ C r ω * (2 : ℝ)^(-γ*n) := by
  obtain ⟨u, hmono, hu, hlim⟩ := exists_seq_strictMono_tendsto' (div_pos hε hp)
  choose A C hAm hA hCm hEdge using fun r =>
    kolmogorov_measurable_edge_maximum P X p ε c (u r) hp (hu r).2 hM
  have hmeas := MeasurableSet.iInter hAm
  have hfull : ∀ᵐ ω ∂P, ω ∈ ⋂ r, A r := by
    simpa only [mem_iInter] using
      (ae_all_iff.mpr (fun r => (mem_ae_iff_prob_eq_one (hAm r)).mpr (hA r)) :
        ∀ᵐ ω ∂P, ∀ r, ω ∈ A r)
  refine ⟨u, A, C, hmono, hu, hlim, fun r => ⟨hAm r, hA r, hCm r, fun ω hω => (hEdge r ω hω).2⟩,
    hmeas, (mem_ae_iff_prob_eq_one hmeas).mp hfull, ?_⟩
  intro γ _ hγ
  obtain ⟨r, hr⟩ := (hlim.eventually_const_lt hγ).exists
  refine ⟨r, hr, fun ω hω n i => ((hEdge r ω (mem_iInter.mp hω r)).2 n i).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (C r ω).property
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  exact mul_le_mul_of_nonneg_right (neg_le_neg hr.le) (Nat.cast_nonneg n)

end ProSto.Brownian
