import ProSto.Martingales.SimpleWalkIncrementFiltration
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Martingale.Basic

/-! A derived bounded multiplicative martingale for actual independent
real inputs. Its Fourier specialization will provide finite-grid bounds
for path regularization; no martingale contract is assumed. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology BigOperators NNReal
noncomputable section
namespace ProSto.Basics
open ProSto.Martingales

def stableLevyIndependentProduct {Ω : Type*} (X : ℕ → Ω → ℝ)
    (g : ℕ → ℝ → ℂ) (n : ℕ) (ω : Ω) : ℂ := ∏ j : Fin n, g j.val (X j.val ω)

theorem stableLevyIndependentProduct_succ {Ω : Type*} (X : ℕ → Ω → ℝ)
    (g : ℕ → ℝ → ℂ) (n : ℕ) (ω : Ω) :
    stableLevyIndependentProduct X g (n+1) ω = stableLevyIndependentProduct X g n ω*g n (X n ω) := by
  simp only [stableLevyIndependentProduct,Fin.prod_univ_castSucc,Fin.val_castSucc,Fin.val_last]

theorem stableLevyIndependentProduct_adapted {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (X n))
    (g : ℕ → ℝ → ℂ) (hg : ∀ n, Measurable (g n)) :
    StronglyAdapted (simpleWalkIncrementFiltration X hm) (stableLevyIndependentProduct X g) := by
  intro n
  have hH : Measurable[simpleWalkIncrementFiltration X hm n] (simpleWalkIncrementHistory X n) := by
    change Measurable[simpleWalkPastSigma (simpleWalkIncrementHistory X n)] _
    rw [simpleWalkPastSigma_eq_comap]
    exact comap_measurable _
  apply Measurable.stronglyMeasurable
  change Measurable[simpleWalkIncrementFiltration X hm n]
    (fun ω => ∏ j : Fin n, g j.val (simpleWalkIncrementHistory X n ω j))
  exact Finset.measurable_prod _ (fun j _ => (hg j.val).comp ((measurable_pi_apply j).comp hH))

theorem stableLevyIndependentProduct_integrable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (X n))
    (g : ℕ → ℝ → ℂ) (hg : ∀ n, Measurable (g n))
    (C : ℕ → ℝ≥0) (hC : ∀ n x, ‖g n x‖ ≤ C n) (n : ℕ) :
    Integrable (stableLevyIndependentProduct X g n) P := by
  have ha := stableLevyIndependentProduct_adapted X hm g hg n
  apply (integrable_const (∏ j : Fin n, (C j.val : ℝ))).mono'
    ((ha.mono (Filtration.le _ _)).aestronglyMeasurable)
  filter_upwards [] with ω
  change ‖∏ j : Fin n, g j.val (X j.val ω)‖ ≤ _
  rw [Complex.norm_prod]
  exact Finset.prod_le_prod₀ (fun j _ => norm_nonneg _)
    (fun j _ => hC j.val (X j.val ω))

theorem stableLevy_independent_product_martingale {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (X n))
    (hi : iIndepFun X P) (g : ℕ → ℝ → ℂ) (hg : ∀ n, Measurable (g n))
    (C : ℕ → ℝ≥0) (hC : ∀ n x, ‖g n x‖ ≤ C n)
    (hmean : ∀ n, (∫ ω, g n (X n ω) ∂P) = 1) :
    Martingale (stableLevyIndependentProduct X g) (simpleWalkIncrementFiltration X hm) P := by
  have ha := stableLevyIndependentProduct_adapted X hm g hg
  apply martingale_of_setIntegral_eq_succ ha
    (stableLevyIndependentProduct_integrable P X hm g hg C hC)
  intro n A hA
  have hind := simpleWalkIncrement_independent_past P X hm hi n
  have hf : Measurable[(borel ℝ).comap (X n)] (fun ω => g n (X n ω)) := by
    exact (hg n).comp (by simpa only [BorelSpace.measurable_eq] using (comap_measurable (X n)))
  have hF : Measurable[simpleWalkIncrementFiltration X hm n]
      (A.indicator (stableLevyIndependentProduct X g n)) := (ha n).measurable.indicator hA
  have hfun : IndepFun (fun ω => g n (X n ω)) (A.indicator (stableLevyIndependentProduct X g n)) P :=
    (IndepFun_iff_Indep _ _ _).mpr (indep_of_indep_of_le hind hf.comap_le hF.comap_le)
  have he := hfun.integral_mul_eq_mul_integral
    (((hg n).comp (hm n)).aestronglyMeasurable)
    ((hF.mono (Filtration.le _ _) le_rfl).aestronglyMeasurable)
  rw [hmean n,one_mul] at he
  rw [← integral_indicator (Filtration.le _ _ _ hA)]
  rw [← he,← integral_indicator (Filtration.le _ _ _ hA)]
  congr 1
  funext ω
  by_cases hω : ω ∈ A
  · simp only [Pi.mul_apply,Set.indicator_of_mem hω,stableLevyIndependentProduct_succ]
    exact mul_comm _ _
  · simp only [Pi.mul_apply,Set.indicator_of_notMem hω,mul_zero]

end ProSto.Basics
