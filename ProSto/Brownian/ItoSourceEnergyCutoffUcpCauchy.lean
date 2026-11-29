import ProSto.Brownian.ItoSourceEnergyCutoffMaximalFamily
import Mathlib.MeasureTheory.Measure.Continuity

/-! Vanishing actual energy tails turn the derived localized-integral
maximal estimate into compact-time Cauchy convergence in probability.
This is not yet an untruncated integral or an assumed UCP contract. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section

lemma itoSource_finite_ennreal_tail_tendsto_zero
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ≥0∞) (hX : Measurable X) (hfin : ∀ᵐ ω ∂P, X ω < ∞) :
    Tendsto (fun n : ℕ => P {ω | ((n+1 : ℕ) : ℝ≥0∞) ≤ X ω}) atTop (𝓝 0) := by
  let E (n : ℕ) := {ω | ((n+1 : ℕ) : ℝ≥0∞) ≤ X ω}
  have hE (n : ℕ) : MeasurableSet (E n) := measurableSet_le measurable_const hX
  have hanti : Antitone E := by
    intro n m hnm ω hω
    change ((n+1 : ℕ) : ℝ≥0∞) ≤ X ω
    exact (show ((n+1 : ℕ) : ℝ≥0∞) ≤ ((m+1 : ℕ) : ℝ≥0∞) by exact_mod_cast (by omega : n+1 ≤ m+1)).trans hω
  have hzero : P {ω | X ω=∞}=0 := by
    have hn : ∀ᵐ ω ∂P, X ω ≠ ∞ := hfin.mono (fun ω hω => hω.ne)
    simpa only [not_not] using ae_iff.mp hn
  have hsub : (⋂ n : ℕ, E n) ⊆ {ω | X ω=∞} := by
    intro ω hω
    by_contra hn
    obtain ⟨n,hnat⟩ := ENNReal.exists_nat_gt hn
    have he := mem_iInter.mp hω n
    have hstep : (n : ℝ≥0∞) ≤ ((n+1 : ℕ) : ℝ≥0∞) := by exact_mod_cast (Nat.le_succ n)
    exact (hnat.trans_le hstep).not_ge he
  have hi : P (⋂ n : ℕ, E n)=0 := measure_mono_null hsub hzero
  have hh := tendsto_measure_iInter_atTop (fun n => (hE n).nullMeasurableSet) hanti
    ⟨0,measure_ne_top P (E 0)⟩
  simpa only [hi,Function.comp_def,E] using hh

lemma sourceItoLocalEnergy_tail_tendsto_zero
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) (R : ℝ≥0) :
    Tendsto (fun n : ℕ => P {ω | ((n+1 : ℕ) : ℝ≥0∞) ≤ sourceItoLocalEnergy H R ω}) atTop (𝓝 0) :=
  itoSource_finite_ennreal_tail_tendsto_zero P _
    ((sourceItoLocalEnergy_adapted F H hH R).mono (F.le R) le_rfl)
    ((sourceItoLocalEnergy_source_ae P H hc).mono (fun ω hω => (hω R).2))

lemma itoSource_cutoff_family_ucp_cauchy
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) (M : ℕ → ℝ≥0 → Ω → ℝ)
    (hbound : ∀ (m n : ℕ) (ε b : ℝ), 0 < ε → 0 < b → ∀ R : ℝ≥0,
      P {ω | ε ≤ pathSupremum (B := fun t ω => |M m t ω-M n t ω|) R ω} ≤
        ENNReal.ofReal (b/(ε^2))+P {ω | min ((m+1 : ℕ) : ℝ≥0∞) ((n+1 : ℕ) : ℝ≥0∞) ≤ sourceItoLocalEnergy H R ω}) :
    ∀ (R : ℝ≥0) (ε δ : ℝ), 0 < ε → 0 < δ → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
      P {ω | ε ≤ pathSupremum (B := fun t ω => |M m t ω-M n t ω|) R ω} < ENNReal.ofReal δ := by
  intro R ε δ hε hδ
  have hTail := sourceItoLocalEnergy_tail_tendsto_zero P F H hH hc R
  have hevent : ∀ᶠ n : ℕ in atTop,
      P {ω | ((n+1 : ℕ) : ℝ≥0∞) ≤ sourceItoLocalEnergy H R ω} < ENNReal.ofReal (δ/2) :=
    hTail.eventually (eventually_lt_nhds (ENNReal.ofReal_pos.mpr (by positivity : 0 < δ/2)))
  obtain ⟨N,hN⟩ := eventually_atTop.mp hevent
  refine ⟨N,?_⟩
  intro m n hm hn
  have hmn : ((N+1 : ℕ) : ℝ≥0∞) ≤ min ((m+1 : ℕ) : ℝ≥0∞) ((n+1 : ℕ) : ℝ≥0∞) :=
    le_min (by exact_mod_cast (by omega : N+1 ≤ m+1)) (by exact_mod_cast (by omega : N+1 ≤ n+1))
  have hTail' : P {ω | min ((m+1 : ℕ) : ℝ≥0∞) ((n+1 : ℕ) : ℝ≥0∞) ≤ sourceItoLocalEnergy H R ω} <
      ENNReal.ofReal (δ/2) :=
    (measure_mono (fun ω hω => hmn.trans hω)).trans_lt (hN N le_rfl)
  have hb : 0 < δ*ε^2/4 := by positivity
  have hratio : (δ*ε^2/4)/(ε^2)=δ/4 := by field_simp
  have hmain := hbound m n ε (δ*ε^2/4) hε hb R
  rw [hratio] at hmain
  have hsum : ENNReal.ofReal (δ/4)+ENNReal.ofReal (δ/2)<ENNReal.ofReal δ := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (ENNReal.ofReal_lt_ofReal_iff hδ).mpr (by linarith)
  exact (hmain.trans (add_le_add le_rfl hTail'.le)).trans_lt hsum

theorem sourceIto_energy_cutoff_ucp_cauchy_family_exists
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) :
    ∃ M : ℕ → ℝ≥0 → Ω → ℝ,
      (∀ n, StronglyAdapted F (M n) ∧ Martingale (M n) F P ∧
        (∀ᵐ ω ∂P, Continuous (fun t => M n t ω)) ∧ (∀ t, MemLp (M n t) 2 P) ∧
        (∀ ω, M n 0 ω=0) ∧
        (∀ t, M n t =ᵐ[P] (sourceItoIntegralLp hB j (sourceItoEnergyCutoffSequence H n)
          (sourceItoEnergyCutoffSequence_adapted F H hH n) (sourceItoEnergyCutoffSequence_cadlag P H hc n) t
          (sourceItoEnergyCutoffSequence_finiteEnergy P F H hH hc n t) : Ω → ℝ))) ∧
      ∀ (R : ℝ≥0) (ε δ : ℝ), 0 < ε → 0 < δ → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
        P {ω | ε ≤ pathSupremum (B := fun t ω => |M m t ω-M n t ω|) R ω} < ENNReal.ofReal δ := by
  obtain ⟨M,hM,hbound⟩ := sourceIto_energy_cutoff_maximal_family_exists hB j H hH hc
  refine ⟨M,hM,?_⟩
  exact itoSource_cutoff_family_ucp_cauchy P F H hH hc M hbound

end
end ProSto.Brownian
