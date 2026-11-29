import ProSto.Brownian.ItoSourceCompletedCrossHorizonIsometry

/-! A deterministic right-continuous horizon cutoff stays in the actual
adapted càdlàg domain. Its completed integral at any larger horizon is
identified with the original integral at the cutoff horizon. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ}

def sourceItoCutoff (H : ℝ≥0 → Ω → ℝ) (S : ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if t < S then H t ω else 0

lemma sourceItoCutoff_adapted (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H) (S : ℝ≥0) :
    Adapted F (sourceItoCutoff H S) := by
  intro t
  change Measurable[F t] (fun ω => if t < S then H t ω else 0)
  by_cases ht : t < S
  · simpa only [sourceItoCutoff,ite_eq_left ht] using hH t
  · simpa only [sourceItoCutoff,ite_eq_right ht] using (measurable_const : Measurable[F t] (fun _ : Ω => (0 : ℝ)))

lemma sourceItoCutoff_cadlag (H : ℝ≥0 → Ω → ℝ)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) (S : ℝ≥0) :
    ∀ᵐ ω ∂P, IsCadlag (fun t => sourceItoCutoff H S t ω) := by
  filter_upwards [hc] with ω hω
  have hs := itoSourceIcoCell_cadlag (show (0 : ℝ≥0) ≤ S from bot_le) (1 : ℝ)
  have he : (fun t => sourceItoCutoff H S t ω) =
      (fun t => H t ω) * (fun t : ℝ≥0 => if t ∈ Ico 0 S then (1 : ℝ) else 0) := by
    funext t
    by_cases ht : t < S <;> simp [sourceItoCutoff,mem_Ico,ht]
  rw [he]
  exact hω.mul hs

lemma sourceItoCutoff_horizon_ae (H : ℝ≥0 → Ω → ℝ) {S T : ℝ≥0} (hST : S ≤ T) :
    sourceItoHorizonIntegrand (sourceItoCutoff H S) T =ᵐ[(volume : Measure ℝ).prod P]
      sourceItoHorizonIntegrand H S := by
  have hne := (Measure.quasiMeasurePreserving_fst
    (μ := (volume : Measure ℝ)) (ν := P)).ae ((volume : Measure ℝ).ae_ne (S : ℝ))
  filter_upwards [hne] with p hp
  by_cases hr : 0 < p.1
  · have he : (Real.toNNReal p.1 : ℝ) = p.1 := Real.coe_toNNReal _ hr.le
    have hlt : Real.toNNReal p.1 < S ↔ p.1 < (S : ℝ) := by
      exact_mod_cast (show (Real.toNNReal p.1 : ℝ) < (S : ℝ) ↔ p.1 < (S : ℝ) by rw [he])
    by_cases hs : p.1 < (S : ℝ)
    · have ht : p.1 ≤ (T : ℝ) := hs.le.trans hST
      simp only [sourceItoHorizonIntegrand,Set.indicator_of_mem
        (show p∈Ioc (0 : ℝ) (T : ℝ) ×ˢ (univ : Set Ω) from ⟨⟨hr,ht⟩,mem_univ _⟩),
        Set.indicator_of_mem (show p∈Ioc (0 : ℝ) (S : ℝ) ×ˢ (univ : Set Ω) from ⟨⟨hr,hs.le⟩,mem_univ _⟩),
        sourceItoCutoff,ite_eq_left (hlt.mpr hs)]
    · have hns : ¬ p.1 ≤ (S : ℝ) := by intro h; exact hs (lt_of_le_of_ne h hp)
      have hright : p ∉ Ioc (0 : ℝ) (S : ℝ) ×ˢ (univ : Set Ω) := fun h => hns h.1.2
      change (Ioc (0 : ℝ) (T : ℝ) ×ˢ univ).indicator
        (fun p : ℝ × Ω => sourceItoCutoff H S (Real.toNNReal p.1) p.2) p =
        (Ioc (0 : ℝ) (S : ℝ) ×ˢ univ).indicator (fun p : ℝ × Ω => H (Real.toNNReal p.1) p.2) p
      rw [Set.indicator_of_notMem hright]
      change sourceItoHorizonIntegrand (sourceItoCutoff H S) T p = 0
      by_cases ht : p ∈ Ioc (0 : ℝ) (T : ℝ) ×ˢ (univ : Set Ω)
      · simp only [sourceItoHorizonIntegrand,Set.indicator_of_mem ht,sourceItoCutoff,ite_eq_right (fun h => hs (hlt.mp h))]
      · exact Set.indicator_of_notMem ht _
  · have hnt : ∀ U : ℝ≥0, p ∉ Ioc (0 : ℝ) (U : ℝ) ×ˢ (univ : Set Ω) := fun U h => hr h.1.1
    simp only [sourceItoHorizonIntegrand,Set.indicator_of_notMem (hnt T),Set.indicator_of_notMem (hnt S)]

lemma sourceItoCutoff_expectedEnergy_finite (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) {S T : ℝ≥0} (hST : S ≤ T)
    (hE : itoSourceExpectedEnergy P H S < ∞) :
    itoSourceExpectedEnergy P (sourceItoCutoff H S) T < ∞ := by
  have hHm (t : ℝ≥0) : Measurable (H t) := (hH t).mono (F.le t) le_rfl
  have hK := sourceItoCutoff_adapted H hH S
  have hKm (t : ℝ≥0) : Measurable (sourceItoCutoff H S t) := (hK t).mono (F.le t) le_rfl
  apply (itoSourceExpectedEnergy_iff_memLp P _ hKm (sourceItoCutoff_cadlag H hc S) T).mpr
  apply (sourceItoHorizonIntegrand_memLp_iff _ T).mp
  exact (sourceItoHorizonIntegrand_memLp H hHm hc S hE).ae_eq (sourceItoCutoff_horizon_ae H hST).symm

/-- Actual completed horizon compatibility, with no finite energy beyond S
required for the original process H. -/
theorem sourceItoIntegralLp_cutoff {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) {S T : ℝ≥0} (hST : S ≤ T)
    (hE : itoSourceExpectedEnergy P H S < ∞) :
    sourceItoIntegralLp hB j (sourceItoCutoff H S) (sourceItoCutoff_adapted H hH S)
      (sourceItoCutoff_cadlag H hc S) T (sourceItoCutoff_expectedEnergy_finite H hH hc hST hE) =
    sourceItoIntegralLp hB j H hH hc S hE :=
  sourceItoIntegralLp_cross_horizon_ae_congr hB j _ (sourceItoCutoff_adapted H hH S)
    (sourceItoCutoff_cadlag H hc S) (sourceItoCutoff_expectedEnergy_finite H hH hc hST hE)
    H hH hc hE (sourceItoCutoff_horizon_ae H hST)

end
end ProSto.Brownian
