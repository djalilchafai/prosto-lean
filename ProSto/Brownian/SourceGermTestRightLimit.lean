import ProSto.Brownian.SourceGermMultitimeDominatedLimit
import ProSto.Brownian.SourceShiftedVectorGermIndependence
import ProSto.Brownian.FrenchExpectationMonotoneClass

/-! The complete right-hand limit of the factored integrals in the
Blumenthal proof, for the original coordinates at strictly positive times. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology BoundedContinuousFunction
namespace ProSto.Brownian

theorem germ_test_factored_right_limit {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    {k : ℕ} (times : Fin (k+1) ↪o {s : ℝ≥0 // 0 < s}) (A : Set Ω)
    (hA : MeasurableSet[bmpropF0plusAll (Filtration.natural B (fun t => (hm t).stronglyMeasurable))] A)
    (f : (Fin (k+1) → ℝ) →ᵇ ℝ) :
    let V := fun (ε : ℝ≥0) ω i => B (times i).1 ω - B ε ω
    let Z := fun ω i => B (times i).1 ω
    (∀ ε, 0 < ε → ε < (times 0).1 →
      (∫ ω in A, f (V ε ω) ∂P) = P.real A * ∫ ω, f (V ε ω) ∂P) ∧
    Tendsto (fun ε => P.real A * ∫ ω, f (V ε ω) ∂P) (𝓝[>] 0)
      (𝓝 (∫ ω in A, f (Z ω) ∂P)) ∧
    (∫ ω in A, f (Z ω) ∂P) = P.real A * ∫ ω, f (Z ω) ∂P := by
  let F := Filtration.natural B (fun t => (hm t).stronglyMeasurable)
  let V := fun (ε : ℝ≥0) ω (i : Fin (k+1)) => B (times i).1 ω - B ε ω
  let Z := fun ω (i : Fin (k+1)) => B (times i).1 ω
  have hmeas : MeasurableSet A := F.le 1 _ ((MeasurableSpace.measurableSet_iInf.mp hA) ⟨1,by norm_num⟩)
  have hmV (ε : ℝ≥0) : Measurable (V ε) := Measurable.of_eval fun i => (hm _).sub (hm ε)
  have hh (ε : ℝ≥0) (he : 0 < ε) (hl : ε < (times 0).1) :
      (∫ ω in A, f (V ε ω) ∂P) = P.real A * ∫ ω, f (V ε ω) ∂P := by
    have hi := (brownian_shiftedVector_indep_natural_and_germ hB.toIsPreBrownianReal hm
      (fun i => (times i).1) ε he (fun i => hl.le.trans (times.monotone (Fin.zero_le i)))).2
    have hc : Measurable[bmpropF0plusAll F] (A.indicator (fun _ => (1:ℝ))) :=
      measurable_const.indicator hA
    have hv : IndepFun (V ε) (A.indicator (fun _ => (1:ℝ))) P :=
      indep_of_indep_of_le_right hi hc.comap_le
    exact (frenchExpectation_of_indep hmeas (f.continuous.measurable.comp (hmV ε))
      ⟨‖f‖,fun ω => f.norm_coe_le_norm _⟩ (hv.comp f.continuous.measurable measurable_id)).2.2
  have hz : ∀ᵐ ω ∂P, Tendsto (fun t => B t ω) (𝓝[>] 0) (𝓝 0) := hB.tendsto_nhds_zero.mono (fun ω h => h.mono_left nhdsWithin_le_nhds)
  have hL (D : Set Ω) := tendsto_shifted_multitime_setIntegral hm hz
    (fun i => (times i).1) D f f.continuous ‖f‖ (fun x => f.norm_coe_le_norm x)
  have hE : (fun ε => ∫ ω in A, f (V ε ω) ∂P) =ᶠ[𝓝[>] 0]
      fun ε => P.real A * ∫ ω, f (V ε ω) ∂P := by
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (times 0).2).filter_mono nhdsWithin_le_nhds] with ε hε hsmall
    exact hh ε hε hsmall
  have hlim := (hL A).congr' hE
  have hwhole : Tendsto (fun ε => P.real A * ∫ ω, f (V ε ω) ∂P) (𝓝[>] 0)
      (𝓝 (P.real A * ∫ ω, f (Z ω) ∂P)) := by simpa [V,Z] using (hL univ).const_mul (P.real A)
  exact ⟨hh,hlim,tendsto_nhds_unique hlim hwhole⟩

end ProSto.Brownian
