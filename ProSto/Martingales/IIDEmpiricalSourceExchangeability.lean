import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! Source `marenviid`, ch-martingales.tex:2510–2548: independence and equal
marginal laws imply finite-block exchangeability. The joint law of a summand
and the block sum therefore does not depend on the summand. -/
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace ProSto.Martingales

theorem iidSource_finite_exchangeability
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [Fintype ι] (Z : ι → Ω → ℝ) (hm : ∀ i, Measurable (Z i))
    (hi : iIndepFun Z μ) (heq : ∀ i j, IdentDistrib (Z i) (Z j) μ μ)
    (e : Equiv.Perm ι) :
    IdentDistrib (fun ω i => Z i ω) (fun ω i => Z (e i) ω) μ μ := by
  refine ⟨(measurable_pi_iff.mpr hm).aemeasurable,
    (measurable_pi_iff.mpr (fun i => hm (e i))).aemeasurable, ?_⟩
  rw [hi.map_fun_eq_pi_map (fun i => (hm i).aemeasurable),
    (hi.precomp e.injective).map_fun_eq_pi_map (fun i => (hm (e i)).aemeasurable)]
  congr 1
  funext i
  exact (heq i (e i)).map_eq

theorem iidSource_summand_sum_identDistrib
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [Fintype ι] [DecidableEq ι] (Z : ι → Ω → ℝ) (hm : ∀ i, Measurable (Z i))
    (hi : iIndepFun Z μ) (heq : ∀ i j, IdentDistrib (Z i) (Z j) μ μ) (i j : ι) :
    IdentDistrib (fun ω => (Z i ω, ∑ k, Z k ω))
      (fun ω => (Z j ω, ∑ k, Z k ω)) μ μ := by
  have h := iidSource_finite_exchangeability Z hm hi heq (Equiv.swap i j)
  have hc := h.comp (show Measurable (fun u : ι → ℝ => (u i, ∑ k, u k)) from
    (measurable_pi_apply i).prodMk (Finset.measurable_sum _ fun k _ => measurable_pi_apply k))
  convert hc using 1
  · rfl
  · funext ω
    dsimp only [Function.comp_def]
    rw [Equiv.swap_apply_left]
    congr 1
    exact (Equiv.sum_comp (Equiv.swap i j) (fun k => Z k ω)).symm

/-- Exchangeability gives the source (**) equality of conditional summands. -/
theorem iidSource_condExp_summand_sum
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype ι] [DecidableEq ι] (Z : ι → Ω → ℝ) (hm : ∀ i, Measurable (Z i))
    (hint : ∀ i, Integrable (Z i) μ) (hi : iIndepFun Z μ)
    (heq : ∀ i j, IdentDistrib (Z i) (Z j) μ μ) (i j : ι) :
    μ[Z i | MeasurableSpace.comap (fun ω => ∑ k, Z k ω) inferInstance] =ᵐ[μ]
      μ[Z j | MeasurableSpace.comap (fun ω => ∑ k, Z k ω) inferInstance] := by
  let S : Ω→ℝ := fun ω=>∑ k, Z k ω
  let G := MeasurableSpace.comap S inferInstance
  let : MeasurableSpace Ω := mΩ
  have hS : Measurable S := Finset.measurable_sum _ fun k _=>hm k
  have hG : G≤mΩ := hS.comap_le
  have hjoint := iidSource_summand_sum_identDistrib Z hm hi heq i j
  apply (ae_eq_condExp_of_forall_setIntegral_eq hG (hint i)
    (fun _ _ _=>integrable_condExp.integrableOn) ?_
    stronglyMeasurable_condExp.aestronglyMeasurable).symm
  intro A hA _
  rw [setIntegral_condExp hG (hint j) hA]
  obtain ⟨B,hB,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
  let C : Set (ℝ×ℝ) := Prod.snd ⁻¹' B
  have hC : MeasurableSet C := measurable_snd hB
  have hc := hjoint.comp (measurable_fst.indicator hC)
  have he : (∫ ω, (S ⁻¹' B).indicator (Z i) ω ∂μ) =
      ∫ ω, (S ⁻¹' B).indicator (Z j) ω ∂μ := by
    convert hc.integral_eq using 1
    · apply integral_congr_ae
      filter_upwards with ω
      rfl
    · apply integral_congr_ae
      filter_upwards with ω
      rfl
  rw [integral_indicator (hS hB), integral_indicator (hS hB)] at he
  exact he.symm

end ProSto.Martingales
