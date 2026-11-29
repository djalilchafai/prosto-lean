import ProSto.Poisson.GeometricGammaIidSumAssembly
import ProSto.Poisson.SourcePoissonCountingMap

/-! Literal positive-geometric version of `mix-gam-negbin`, lines1370–1395.
The original independent positive count is converted to failure-count indexing
only internally. Its positivity is derived almost surely from its law, without
an additional pointwise assumption. The consumed proof follows the printed
Gamma convolution and geometric density-mixture argument. -/
open MeasureTheory ProbabilityTheory
namespace ProSto.Poisson
noncomputable section

theorem mix_gam_negbin_full_source
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (X i) (expMeasure rate) P) (hind : iIndepFun X P)
    (Y : Ω → ℕ) (hY : Measurable Y) (p : unitInterval) (hp : p ≠ 0)
    (hYlaw : HasLaw Y ((geometricMeasure p).map Nat.succ) P)
    (hYX : IndepFun Y (fun ω i => X i ω) P) :
    HasLaw (fun ω => sourcePoissonArrival (fun i => X i ω) (Y ω))
      (expMeasure ((p : ℝ)*rate)) P := by
  let Z : Ω → ℕ := fun ω => Nat.pred (Y ω)
  have hZ : Measurable Z := (measurable_of_countable Nat.pred).comp hY
  have hZlaw : HasLaw Z (geometricMeasure p) P := by
    refine ⟨hZ.aemeasurable, ?_⟩
    change P.map (Nat.pred ∘ Y) = geometricMeasure p
    rw [← Measure.map_map (measurable_of_countable Nat.pred) hY,
      hYlaw.map_eq, Measure.map_map (measurable_of_countable Nat.pred)
        (measurable_of_countable Nat.succ)]
    simp only [Function.comp_def, Nat.pred_succ]
    exact Measure.map_id
  have hZindep : IndepFun Z (fun ω i => X i ω) P :=
    hYX.comp (measurable_of_countable Nat.pred) measurable_id
  have hsum := hasLaw_geometric_sum_iid_exponentials P X Z p rate hp hr
    hind hlaw hX hZlaw hZindep hZ
  have hpos : ∀ᵐ ω ∂P, 0 < Y ω := by
    apply (hYlaw.ae_iff (by fun_prop)).mpr
    rw [ae_map_iff (measurable_of_countable Nat.succ).aemeasurable
      (Set.to_countable _).measurableSet]
    exact Filter.Eventually.of_forall (fun n => Nat.succ_pos n)
  apply hsum.congr
  filter_upwards [hpos] with ω hω
  change (∑ i ∈ Finset.range (Y ω), X i ω) =
    ∑ i ∈ Finset.range (Nat.pred (Y ω)+1), X i ω
  rw [show Nat.pred (Y ω)+1 = Y ω from by
    simpa only [Nat.succ_eq_add_one] using Nat.succ_pred_eq_of_pos hω]

end
end ProSto.Poisson
