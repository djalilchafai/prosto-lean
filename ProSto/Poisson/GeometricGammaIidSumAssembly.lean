import ProSto.Poisson.GammaIidSumLaw
import ProSto.Poisson.GeometricGammaMixture
import Mathlib.Probability.Independence.Process.Basic

/-!
# Geometric sum of i.i.d. exponential variables

Source: `ch-poisson.tex`, Lemma `mix-gam-negbin`, proof lines 1376–1381.
The proof follows the displayed density-mixture argument: the i.i.d.
exponential convolution gives Gamma laws for each fixed partial sum, and the
geometric mixing lemma then identifies the selected sum as exponential.
The geometric variable in this module counts failures, so the selected sum
contains one more exponential variable, matching the source's
`Geo_{N*}` indexing.
-/

open MeasureTheory ProbabilityTheory

namespace ProSto.Poisson

private def expPartialSum {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  fun ω => ∑ i ∈ Finset.range n, X i ω

private theorem measurable_of_countable_partition
    {Ω κ : Type*} (m : MeasurableSpace Ω) [Countable κ]
    (fiber : κ → Set Ω) (hFiberMeas : ∀ i, MeasurableSet[m] (fiber i))
    (hCover : (⋃ i, fiber i) = Set.univ) (value : κ → Ω → ℝ)
    (hValueMeas : ∀ i, Measurable[m] (value i)) (g : Ω → ℝ)
    (hConst : ∀ i ω, ω ∈ fiber i → g ω = value i ω) : Measurable[m] g := by
  classical
  apply measurable_of_isOpen
  intro s hs
  have hPreimage : g ⁻¹' s = ⋃ i, fiber i ∩ (value i) ⁻¹' s := by
    ext ω
    constructor
    · intro hω
      have hω' : ω ∈ ⋃ i, fiber i := by rw [hCover]; simp
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hω'
      refine Set.mem_iUnion.mpr ⟨i, ⟨hi, ?_⟩⟩
      change value i ω ∈ s
      rw [← hConst i ω hi]
      exact hω
    · intro hω
      obtain ⟨i, hi, hs⟩ := Set.mem_iUnion.mp hω
      change g ω ∈ s
      rw [hConst i ω hi]
      exact hs
  rw [hPreimage]
  exact MeasurableSet.iUnion
    (fun i => (hFiberMeas i).inter (hValueMeas i hs.measurableSet))

/-- A geometric number of independent rate-`rate` exponential variables has
the exponential law with rate `p * rate`. This assembles the source's Gamma
convolution and geometric density mixture in their written order. -/
theorem hasLaw_geometric_sum_iid_exponentials
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (Y : Ω → ℕ) (p : unitInterval) (rate : ℝ)
    (hp : p ≠ 0) (hrate : 0 < rate)
    (hXindep : iIndepFun X μ)
    (hXlaw : ∀ i, HasLaw (X i) (expMeasure rate) μ)
    (hXmeas : ∀ i, Measurable (X i))
    (hYlaw : HasLaw Y (geometricMeasure p) μ)
    (hYindep : Y ⟂ᵢ[μ] fun ω => fun i => X i ω)
    (hYmeas : Measurable Y) :
    HasLaw (fun ω => expPartialSum X (Y ω + 1) ω)
      (expMeasure ((p : ℝ) * rate)) μ := by
  have hSlaw (n : ℕ) : HasLaw (expPartialSum X (n + 1))
      (gammaMeasure ((n : ℝ) + 1) rate) μ := by
    change HasLaw (fun ω => ∑ i ∈ Finset.range (n + 1), X i ω)
      (gammaMeasure ((n : ℝ) + 1) rate) μ
    exact hasLaw_partialSum_exp_iid μ X rate hrate hXindep hXlaw n
  have hSmeas (n : ℕ) : Measurable (expPartialSum X (n + 1)) := by
    unfold expPartialSum
    exact Finset.measurable_sum _ fun i hi => hXmeas i
  have hYS (n : ℕ) : Y ⟂ᵢ[μ] expPartialSum X (n + 1) := by
    have hsumMap : Measurable (fun f : ℕ → ℝ =>
        ∑ i ∈ Finset.range (n + 1), f i) := by
      fun_prop
    have hcomp := hYindep.comp measurable_id hsumMap
    change Y ⟂ᵢ[μ] expPartialSum X (n + 1)
    exact hcomp
  have hFiberMeas (n : ℕ) : MeasurableSet {ω | Y ω = n} :=
    (measurableSet_singleton n).preimage hYmeas
  have hFibersCover : (⋃ n : ℕ, {ω | Y ω = n}) = Set.univ := by
    ext ω
    simp
  have hSelectedMeas : Measurable (fun ω => expPartialSum X (Y ω + 1) ω) :=
    measurable_of_countable_partition ‹MeasurableSpace Ω›
      (fun n => {ω | Y ω = n}) hFiberMeas hFibersCover
      (fun n ω => expPartialSum X (n + 1) ω)
      hSmeas
      (fun ω => expPartialSum X (Y ω + 1) ω)
      (by
        intro n ω hω
        have hYn : Y ω = n := by simpa using hω
        simp [expPartialSum, hYn])
  have hYmeas' : Measurable Y := hYmeas
  have hSelectedMeas' : Measurable (fun ω => expPartialSum X (Y ω + 1) ω) :=
    hSelectedMeas
  have hresult := hasLaw_selected_gamma_sum μ p rate hrate hp
    Y (fun n => expPartialSum X (n + 1)) hYlaw hSlaw hYS hYmeas' hSmeas
    hSelectedMeas'
  simpa [expMeasure] using hresult

end ProSto.Poisson
