import ProSto.Brownian.ItoSourceGrowingContinuousGluing

/-! A single actual all-time source Itô process on the original filtered
space for locally finite expected energy. This global L2 domain remains
distinct from the wider pathwise-local domain requiring localization. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section

theorem sourceIto_global_finite_energy_continuous_martingale_exists
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω))
    (hE : ItoSourceLocallyFiniteExpectedEnergy P H) :
    ∃ G : ℝ≥0 → Ω → ℝ,
      StronglyAdapted F G ∧ Martingale G F P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => G t ω)) ∧ (∀ t, MemLp (G t) 2 P) ∧
      (∀ ω, G 0 ω=0) ∧ (∀ t, (∫ ω, G t ω ∂P)=0) ∧
      (∀ t, G t =ᵐ[P] (sourceItoIntegralLp hB j H hH hc t (hE t) : Ω → ℝ)) ∧
      (∀ t, (∫ ω, (G t ω)^2 ∂P)=∫ p : ℝ × Ω,
        (H (Real.toNNReal p.1) p.2)^2 ∂itoSourceTimeProbability P t) := by
  have hw (n : ℕ) := sourceIto_finite_energy_horizon_consistent_martingale_exists hB j H hH hc
    ((n : ℝ≥0)+1) (hE _)
  choose R X hA hM hC h2 h0 hVal hPath using hw
  have hOverlap (m n : ℕ) : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      t ≤ min ((m : ℝ≥0)+1) ((n : ℝ≥0)+1) → R m t ω=R n t ω := by
    apply itoSource_continuous_overlap P (R m) (R n) _ (hC m) (hC n)
    intro t ht
    have htm : t ≤ (m : ℝ≥0)+1 := ht.trans (min_le_left _ _)
    have htn : t ≤ (n : ℝ≥0)+1 := ht.trans (min_le_right _ _)
    exact (hVal m t htm).trans (hVal n t htn).symm
  obtain ⟨G,hGA,hGC,hAgree,hG0⟩ := itoSource_growing_continuous_gluing P F R hA hC hOverlap
  have hGR (n : ℕ) (t : ℝ≥0) (ht : t ≤ (n : ℝ≥0)+1) : G t =ᵐ[P] R n t :=
    hAgree.mono (fun ω hω => hω n t ht)
  have hGt (t : ℝ≥0) : G t =ᵐ[P] (sourceItoIntegralLp hB j H hH hc t (hE t) : Ω → ℝ) := by
    obtain ⟨n,hn⟩ := exists_nat_ge t
    have ht : t ≤ (n : ℝ≥0)+1 := hn.trans (le_add_of_nonneg_right bot_le)
    exact (hGR n t ht).trans (hVal n t ht)
  have hG2 (t : ℝ≥0) : MemLp (G t) 2 P :=
    MemLp.ae_eq (hf_Lp := Lp.memLp (sourceItoIntegralLp hB j H hH hc t (hE t))) (hGt t).symm
  have hGM : Martingale G F P := by
    refine ⟨hGA,?_⟩
    intro s t hst
    obtain ⟨n,hn⟩ := exists_nat_ge t
    have ht : t ≤ (n : ℝ≥0)+1 := hn.trans (le_add_of_nonneg_right bot_le)
    have hs := hst.trans ht
    exact (condExp_congr_ae (hGR n t ht)).trans ((hM n).2 s t hst |>.trans (hGR n s hs).symm)
  have hz (ω : Ω) : G 0 ω=0 := hG0 ω (fun n => h0 n ω)
  have hmean (t : ℝ≥0) : (∫ ω, G t ω ∂P)=0 := by
    have hh := hGM.2 0 t bot_le
    have hzero : G 0=(fun _ : Ω => (0 : ℝ)) := funext hz
    rw [hzero] at hh
    calc
      _ = ∫ ω, P[G t | F 0] ω ∂P := (integral_condExp (F.le 0)).symm
      _ = 0 := by rw [integral_congr_ae hh]; simp
  have hvar (t : ℝ≥0) : (∫ ω, (G t ω)^2 ∂P)=∫ p : ℝ × Ω,
      (H (Real.toNNReal p.1) p.2)^2 ∂itoSourceTimeProbability P t := by
    calc
      _ = ∫ ω, ((sourceItoIntegralLp hB j H hH hc t (hE t) : Lp ℝ 2 P) ω)^2 ∂P :=
        integral_congr_ae ((hGt t).fun_comp (fun x : ℝ => x^2))
      _ = _ := sourceItoIntegralLp_isometry hB j H hH hc t (hE t)
  exact ⟨G,hGA,hGM,hGC,hG2,hz,hmean,hGt,hvar⟩

end
end ProSto.Brownian
