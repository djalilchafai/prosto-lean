import ProSto.Basics.StableLevyIndependentGroups
import ProSto.Brownian.DonskerIidBlockLaw
import ProSto.Poisson.InsuranceCompoundPoissonConditionalCharacteristic

/-! Joint Fourier factors for actual disjoint blocks of an iid mark
array. All independence and fixed-block laws follow from the primitive
mark array; no random-count or compound-Poisson target law is assumed. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Basics

theorem stableLevy_ordered_nat_blocks_disjoint {k : ℕ} (c : Fin (k+1) → ℕ) (hc : Monotone c) :
    Pairwise (fun i j : Fin k => Disjoint (Finset.Ico (c i.castSucc) (c i.succ))
      (Finset.Ico (c j.castSucc) (c j.succ))) := by
  have hforward (i j : Fin k) (hij : i < j) :
      Disjoint (Finset.Ico (c i.castSucc) (c i.succ)) (Finset.Ico (c j.castSucc) (c j.succ)) := by
    apply Finset.disjoint_left.mpr
    intro m hm hn
    have hi := Finset.mem_Ico.mp hm
    have hj := Finset.mem_Ico.mp hn
    have hle : c i.succ ≤ c j.castSucc := hc (show i.succ ≤ j.castSucc from Nat.succ_le_iff.mpr hij)
    omega
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hforward i j hlt
  · exact (hforward j i hgt).symm

theorem stableLevy_iid_fixed_mark_blocks_fourier {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (X i))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hi : iIndepFun X P) (hl : ∀ i, HasLaw (X i) μ P)
    {k : ℕ} (c : Fin (k+1) → ℕ) (hc : Monotone c) (θ : Fin k → ℝ) :
    (∫ ω, ∏ j : Fin k, Complex.exp ((((∑ i ∈ Finset.Ico (c j.castSucc) (c j.succ), X i ω)*θ j : ℝ) : ℂ)*Complex.I) ∂P) =
      ∏ j : Fin k, charFun μ (θ j)^(c j.succ-c j.castSucc) := by
  let B : Fin k → Ω → ℝ := fun j ω => ∑ i ∈ Finset.Ico (c j.castSucc) (c j.succ), X i ω
  have hBm (j : Fin k) : Measurable (B j) := Finset.measurable_sum _ (fun i _ => hm i)
  have hBi : iIndepFun B P := stableLevy_disjoint_sums_independent P X hm hi _ (stableLevy_ordered_nat_blocks_disjoint c hc)
  have he := hBi.integral_fun_prod_comp (fun j => (hBm j).aemeasurable)
    (f := fun j (x : ℝ) => Complex.exp (((x*θ j : ℝ) : ℂ)*Complex.I)) (fun j => by fun_prop)
  change (∫ ω, ∏ j : Fin k, Complex.exp (((B j ω*θ j : ℝ) : ℂ)*Complex.I) ∂P) = _
  rw [he]
  apply Finset.prod_congr rfl
  intro j hj
  have hident (i : ℕ) : IdentDistrib (X i) (X 0) P P := (hl i).identDistrib (hl 0)
  have hshift := (ProSto.Brownian.donsker_iid_shift_sum_identDistrib P X hm hi hident
    (c j.castSucc) (c j.succ-c j.castSucc)).comp
      (u := fun x : ℝ => Complex.exp (((x*θ j : ℝ) : ℂ)*Complex.I)) (by fun_prop)
  have hEq : (∫ ω, Complex.exp (((B j ω*θ j : ℝ) : ℂ)*Complex.I) ∂P) =
      (∫ ω, Complex.exp ((((∑ i ∈ Finset.range (c j.succ-c j.castSucc), X i ω)*θ j : ℝ) : ℂ)*Complex.I) ∂P) := by
    have hh := hshift.integral_eq
    simp only [Function.comp_def] at hh
    simpa only [B,Finset.sum_Ico_eq_sum_range] using hh
  rw [hEq]
  have hfixed := ProSto.Poisson.insuranceIidFixedSum_characteristic P X hm hi hident
    (c j.succ-c j.castSucc) (θ j)
  rw [(hl 0).map_eq] at hfixed
  simpa only [Complex.ofReal_mul] using hfixed

end ProSto.Basics
