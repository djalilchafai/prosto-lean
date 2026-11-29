import ProSto.Brownian.ItoSourceQuadraticMaximalAE

/-! Zero quadratic energy on an event forces the actual continuous
martingale path to vanish there, outside a null set. The event need not
belong to the initial sigma field. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section

lemma itoSource_quadratic_zero_energy_crossing_null
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M A : ℝ≥0 → Ω → ℝ)
    (hM : Martingale M F P) (hA : StronglyAdapted F A)
    (hQ : Martingale (fun t ω => (M t ω)^2-A t ω) F P)
    (hMC : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (hAC : ∀ᵐ ω ∂P, Continuous (fun t => A t ω))
    (hMono : ∀ᵐ ω ∂P, Monotone (fun t => A t ω))
    (hM0 : ∀ ω, M 0 ω=0) (hA0 : ∀ ω, A 0 ω=0)
    (C : Set Ω) (R : ℝ≥0) (hC : ∀ ω ∈ C, A R ω=0)
    {ε : ℝ} (hε : 0 < ε) :
    P {ω | ω ∈ C ∧ ε ≤ pathSupremum (B := fun t ω => |M t ω|) R ω}=0 := by
  obtain ⟨M',A',hM',hA',hQ',hMC',hAC',hMono',h0,hAgree⟩ :=
    itoSource_null_augmented_continuous_pair P F M A hM hA hQ hMC hAC hMono hM0 hA0
  have hb (b : ℝ) (hpos : 0 < b) :
      P {ω | ω ∈ C ∧ ε ≤ pathSupremum (B := fun t ω => |M t ω|) R ω} ≤
        ENNReal.ofReal (b/(ε^2)) := by
    have hsub : {ω | ω ∈ C ∧ ε ≤ pathSupremum (B := fun t ω => |M t ω|) R ω} ≤ᵐ[P]
        {ω | ε ≤ pathSupremum (B := fun t ω => |M' t ω|) R ω ∧ A' R ω < b} := by
      filter_upwards [hAgree] with ω hω
      intro hh
      have he : (fun t : ℝ≥0 => |M' t ω|)=(fun t => |M t ω|) :=
        funext (fun t => congrArg abs (hω t).1)
      have hs : pathSupremum (B := fun t ω => |M' t ω|) R ω=
          pathSupremum (B := fun t ω => |M t ω|) R ω := by
        unfold pathSupremum
        rw [he]
      refine ⟨hs.symm ▸ hh.2,?_⟩
      rw [(hω R).2,hC ω hh.1]
      exact hpos
    exact (measure_mono_ae hsub).trans
      (itoSource_continuous_quadratic_before_energy_bound P (brownianNullAugmentedFiltration P F)
        M' A' hM' hA' hQ' hMC' hAC' hMono' (fun ω => (h0 ω).1) (fun ω => (h0 ω).2) hε hpos R)
  have ht : Tendsto (fun n : ℕ => ENNReal.ofReal ((1/((n : ℝ)+1))/(ε^2))) atTop (𝓝 0) := by
    have hreal := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const (ε^2)
    simpa only [Function.comp_def,one_div,zero_div,ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
  apply le_antisymm _ bot_le
  exact ge_of_tendsto ht (Filter.Eventually.of_forall (fun n => hb (1/((n : ℝ)+1)) (by positivity)))

lemma itoSource_quadratic_zero_energy_locality
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M A : ℝ≥0 → Ω → ℝ)
    (hM : Martingale M F P) (hA : StronglyAdapted F A)
    (hQ : Martingale (fun t ω => (M t ω)^2-A t ω) F P)
    (hMC : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (hAC : ∀ᵐ ω ∂P, Continuous (fun t => A t ω))
    (hMono : ∀ᵐ ω ∂P, Monotone (fun t => A t ω))
    (hM0 : ∀ ω, M 0 ω=0) (hA0 : ∀ ω, A 0 ω=0)
    (C : Set Ω) (R : ℝ≥0) (hC : ∀ ω ∈ C, A R ω=0) :
    ∀ᵐ ω ∂P, ω ∈ C → ∀ t : ℝ≥0, t ≤ R → M t ω=0 := by
  have hn (n : ℕ) : ∀ᵐ ω ∂P,
      ¬ (ω ∈ C ∧ 1/((n : ℝ)+1) ≤ pathSupremum (B := fun t ω => |M t ω|) R ω) := by
    rw [ae_iff]
    simpa only [not_not] using itoSource_quadratic_zero_energy_crossing_null P F M A
      hM hA hQ hMC hAC hMono hM0 hA0 C R hC (ε := 1/((n : ℝ)+1)) (by positivity)
  have hall := ae_all_iff.mpr hn
  filter_upwards [hall,hMC] with ω hω hc hmem t ht
  have hs : pathSupremum (B := fun t ω => |M t ω|) R ω ≤ 0 :=
    ge_of_tendsto tendsto_one_div_add_atTop_nhds_zero_nat
      (Eventually.of_forall (fun n => (not_le.mp (fun hh => hω n ⟨hmem,hh⟩)).le))
  have hcomp : IsCompact ((fun s => |M s ω|) '' Icc (0 : ℝ≥0) R) :=
    isCompact_Icc.image hc.abs
  have hle : |M t ω| ≤ pathSupremum (B := fun t ω => |M t ω|) R ω :=
    le_csSup hcomp.bddAbove ⟨t,⟨bot_le,ht⟩,rfl⟩
  exact abs_eq_zero.mp (le_antisymm (hle.trans hs) (abs_nonneg _))

end
end ProSto.Brownian
