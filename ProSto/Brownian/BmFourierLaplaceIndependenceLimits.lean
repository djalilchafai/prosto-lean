import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! A finite-family encoding bridge: independence survives AE continuous
limits, so strict source grids also cover repeated or nonzero-start grids. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace ProSto.Brownian

theorem source_charFunDual_tendsto_of_ae
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → E) (Y : Ω → E)
    (hX : ∀ n, Measurable (X n)) (hY : Measurable Y)
    (hc : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω))) (L : StrongDual ℝ E) :
    Tendsto (fun n => charFunDual (P.map (X n)) L) atTop (𝓝 (charFunDual (P.map Y) L)) := by
  have hd := tendstoInDistribution_of_ae_tendsto (fun n => (hX n).aemeasurable) hY.aemeasurable hc
  have hs := (hd.continuous_comp L.continuous).tendsto_charFun (1 : ℝ)
  have he (n : ℕ) : charFunDual (P.map (X n)) L = charFun (P.map (L ∘ X n)) 1 := by
    rw [charFunDual_eq_charFun_map_one, Measure.map_map L.measurable (hX n)]
  have hy : charFunDual (P.map Y) L = charFun (P.map (L ∘ Y)) 1 := by
    rw [charFunDual_eq_charFun_map_one, Measure.map_map L.measurable hY]
  simpa only [he, hy] using hs

theorem source_iIndepFun_of_ae_tendsto
    {Ω J V : Type*} [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → J → Ω → V) (Y : J → Ω → V)
    (hX : ∀ n i, Measurable (X n i)) (hY : ∀ i, Measurable (Y i))
    (hi : ∀ n, iIndepFun (X n) P)
    (hc : ∀ᵐ ω ∂P, ∀ i, Tendsto (fun n => X n i ω) atTop (𝓝 (Y i ω))) :
    iIndepFun Y P := by
  apply (iIndepFun_iff_charFunDual_pi (fun i => (hY i).aemeasurable)).mpr
  intro L
  have hj := source_charFunDual_tendsto_of_ae P (fun n ω i => X n i ω) (fun ω i => Y i ω)
    (fun n => measurable_pi_iff.mpr (hX n)) (measurable_pi_iff.mpr hY)
    (hc.mono (fun ω hω => tendsto_pi_nhds.mpr hω)) L
  have hp := tendsto_finsetProd (Finset.univ : Finset J) (fun i _ =>
    source_charFunDual_tendsto_of_ae P (fun n => X n i) (Y i) (fun n => hX n i) (hY i)
      (hc.mono (fun ω hω => hω i)) (L.comp (ContinuousLinearMap.single ℝ (fun _ : J => V) i)))
  have he (n : ℕ) := (iIndepFun_iff_charFunDual_pi (fun i => (hX n i).aemeasurable)).mp (hi n) L
  exact tendsto_nhds_unique (by simpa only [he] using hj) hp

end ProSto.Brownian
