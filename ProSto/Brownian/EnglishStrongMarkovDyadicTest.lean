import ProSto.Brownian.BmStrongMarkovAECompanion

/-! The conditional-expectation and dominated-convergence displays in the
English strong Markov proof, evaluated on the original filtered space. -/
open MeasureTheory ProbabilityTheory Set Filter ProSto.Poisson
open scoped ENNReal NNReal Topology Function
noncomputable section
namespace ProSto.Brownian

theorem english_stopped_shift_test_dominated_limit {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {d m : ℕ} (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (B : ℝ≥0 → Ω → Fin d → ℝ) (hB : IsSourceFilteredBrownian d P F B)
    (T : Ω → ℝ≥0∞) (hT : IsStoppingTime F T) (u : Fin m → ℝ≥0)
    (φ : (Fin m → Fin d → ℝ) → ℝ) (hφ : Continuous φ) (C : ℝ) (hb : ∀ p, ‖φ p‖ ≤ C)
    (A : Set Ω) :
    Tendsto (fun n => ∫ ω in A, φ (fun i => sourceBrownianStoppedShift B (poissonStoppingDyadic T n) ω (u i)) ∂P)
      atTop (𝓝 (∫ ω in A, φ (fun i => sourceBrownianStoppedShift B T ω (u i)) ∂P)) := by
  have hm (t : ℝ≥0) := (hB.adapted t).mono (F.le t) le_rfl
  apply tendsto_integral_of_dominated_convergence (fun _ => C) _ (integrable_const _) _
  · filter_upwards [ae_restrict_of_ae hB.continuous_ae] with ω hω
    exact hφ.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr fun i =>
      sourceBrownianStoppedShift_dyadic_tendsto B T ω hω (u i))
  · intro n
    have hY := sourceBrownianStoppedFuture_dyadic_measurable B hm T hT.measurable' n
    exact (hφ.measurable.comp (Measurable.of_eval fun i =>
      ((measurable_pi_apply (u i)).comp hY).sub ((measurable_pi_apply 0).comp hY))).aestronglyMeasurable
  · exact fun n => Eventually.of_forall fun ω => hb _

/-- Every sum in the dyadic-grid display converges, including the sum whose
summands are conditional expectations on the deterministic right-edge past.
Cells index the positive grid values; the unused zero grid point has no mass. -/
theorem english_stopped_shift_dyadic_conditional_sums {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {d m : ℕ} (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (B : ℝ≥0 → Ω → Fin d → ℝ) (hB : IsSourceFilteredBrownian d P F B)
    (T : Ω → ℝ≥0∞) (hT : IsStoppingTime F T) (A : Set Ω)
    (hA : MeasurableSet[sourcePoissonStoppingSigma F T hT] A) (n : ℕ) (u : Fin m → ℝ≥0)
    (φ : (Fin m → Fin d → ℝ) → ℝ) (hφ : Measurable φ) (C : ℝ) (hb : ∀ p, ‖φ p‖ ≤ C) :
    let H := A ∩ {ω | T ω < ∞}
    let cell := fun k => A ∩ poissonStoppingDyadicCell T n k
    let r := fun k => poissonDyadicTime n (k+1)
    let X := fun k ω => φ (fun i => B (r k+u i) ω - B (r k) ω)
    let y := ∫ ω, φ (fun i => B (u i) ω) ∂P
    let Z := fun ω => φ (fun i => sourceBrownianStoppedShift B (poissonStoppingDyadic T n) ω (u i))
    HasSum (fun k => ∫ ω in cell k, X k ω ∂P) (∫ ω in H, Z ω ∂P) ∧
    (∀ k, (∫ ω in cell k, X k ω ∂P) = ∫ ω in cell k, (P[X k | F (r k)]) ω ∂P) ∧
    (∀ k, (∫ ω in cell k, (P[X k | F (r k)]) ω ∂P) = P.real (cell k) * y) ∧
    HasSum (fun k => P.real (cell k) * y) (P.real H * y) ∧
    (∫ ω in H, Z ω ∂P) = P.real H * y := by
  classical
  let H := A ∩ {ω | T ω < ∞}
  let cell := fun k => A ∩ poissonStoppingDyadicCell T n k
  let r := fun k => poissonDyadicTime n (k+1)
  let g := fun p : ℝ≥0 → Fin d → ℝ => φ (fun i => p (u i))
  let X := fun k ω => g (sourceBrownianDeterministicShift B (r k) ω)
  let L := fun ω t => B t ω
  let y := ∫ ω, g (L ω) ∂P
  let Z := fun ω => g (sourceBrownianStoppedShift B (poissonStoppingDyadic T n) ω)
  have hm (t : ℝ≥0) := (hB.adapted t).mono (F.le t) le_rfl
  have hg : Measurable g := hφ.comp (Measurable.of_eval fun i => measurable_pi_apply _)
  have hL : Measurable L := Measurable.of_eval hm
  have hd (s : ℝ≥0) : Measurable (sourceBrownianDeterministicShift B s) :=
    Measurable.of_eval fun u => (hm _).sub (hm _)
  have hX (k : ℕ) : Integrable (X k) P := Integrable.of_bound
    ((hg.comp (hd _)).aestronglyMeasurable) C (Eventually.of_forall fun _ => hb _)
  have hY := sourceBrownianStoppedFuture_dyadic_measurable B hm T hT.measurable' n
  have hZ : Integrable Z P := Integrable.of_bound ((hg.comp (Measurable.of_eval fun t =>
    ((measurable_pi_apply t).comp hY).sub ((measurable_pi_apply 0).comp hY))).aestronglyMeasurable)
    C (Eventually.of_forall fun _ => hb _)
  have hc (k : ℕ) : MeasurableSet[F (r k)] (cell k) := poissonStoppingDyadicCell_past F T hT A hA n k
  have hc' (k : ℕ) : MeasurableSet (cell k) := F.le _ _ (hc k)
  have hdis : Pairwise (Function.onFun Disjoint cell) := fun i j hij =>
    (poissonStoppingDyadicCell_disjoint T n hij).mono inter_subset_right inter_subset_right
  have hpart : (⋃ k, cell k) = H := by
    dsimp [cell,H]
    rw [← inter_iUnion,poissonStoppingDyadicCell_union]
  have hsum := hasSum_integral_iUnion hc' hdis (hZ.integrableOn (s := ⋃ k, cell k))
  rw [hpart] at hsum
  have hxz (k : ℕ) : (∫ ω in cell k, Z ω ∂P) = ∫ ω in cell k, X k ω ∂P := by
    apply setIntegral_congr_fun (hc' k)
    intro ω hω
    have he := poissonStoppingDyadic_on_cell T n k ω hω.2
    simp [Z,X,g,sourceBrownianStoppedShift,sourceBrownianStoppedValue,sourceBrownianStoppedFuture,
      sourceBrownianDeterministicShift,he,r]
  simp_rw [hxz] at hsum
  have hcond (k : ℕ) := (setIntegral_condExp (F.le _) (hX k) (hc k)).symm
  have hpath : sourceBrownianDeterministicShift B 0 =ᵐ[P] L :=
    hB.zero_ae.mono fun ω h => by funext u; simp [sourceBrownianDeterministicShift,L,h]
  have hmass (k : ℕ) : (∫ ω in cell k, X k ω ∂P) = P.real (cell k) * y := by
    have he := filtered_stationary_weak_restricted_shift P F B hB.adapted (sourceBrownianGaussian d)
      hB.increment_indep_le hB.increment_law_le (r k) (cell k) (hc k)
    rw [Measure.map_congr hpath] at he
    have h := congrArg (fun μ : Measure (ℝ≥0 → Fin d → ℝ) => ∫ z, g z ∂μ) he
    simpa only [integral_map (hd _).aemeasurable hg.aestronglyMeasurable,integral_smul_measure,
      integral_map hL.aemeasurable hg.aestronglyMeasurable,smul_eq_mul,X,y,measureReal_def] using h
  have hcst := hasSum_integral_iUnion hc' hdis ((integrable_const (μ := P) y).integrableOn (s := ⋃ k, cell k))
  simp only [hpart,setIntegral_const,smul_eq_mul] at hcst
  refine ⟨hsum,hcond,fun k => (hcond k).symm.trans (hmass k),hcst,?_⟩
  simp_rw [hmass] at hsum
  exact hsum.unique hcst

/-- With T almost surely finite, the dyadic expectations on the original
past event itself converge to the actual stopped expectation, and their
common value is the probability of A times the unshifted expectation. -/
theorem english_stopped_shift_ae_finite_grid_integrals {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {d m : ℕ} (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (B : ℝ≥0 → Ω → Fin d → ℝ) (hB : IsSourceFilteredBrownian d P F B)
    (T : Ω → ℝ≥0∞) (hT : IsStoppingTime F T) (hfin : ∀ᵐ ω ∂P, T ω < ∞)
    (A : Set Ω) (hA : MeasurableSet[sourcePoissonStoppingSigma F T hT] A)
    (u : Fin m → ℝ≥0) (φ : (Fin m → Fin d → ℝ) → ℝ) (hφ : Continuous φ)
    (C : ℝ) (hb : ∀ p, ‖φ p‖ ≤ C) :
    let Z := fun S ω => φ (fun i => sourceBrownianStoppedShift B S ω (u i))
    let y := P.real A * ∫ ω, φ (fun i => B (u i) ω) ∂P
    (∀ n, (∫ ω in A, Z (poissonStoppingDyadic T n) ω ∂P) = y) ∧
    Tendsto (fun n => ∫ ω in A, Z (poissonStoppingDyadic T n) ω ∂P)
      atTop (𝓝 (∫ ω in A, Z T ω ∂P)) ∧ (∫ ω in A, Z T ω ∂P) = y := by
  have he : A ∩ {ω | T ω < ∞} =ᵐ[P] A := by
    filter_upwards [hfin] with ω hω
    simp [hω]
  have hd := english_stopped_shift_test_dominated_limit P F B hB T hT u φ hφ C hb A
  have hgrid (n : ℕ) := (english_stopped_shift_dyadic_conditional_sums P F B hB T hT A hA n u φ
    hφ.measurable C hb).2.2.2.2
  simp only [Measure.restrict_congr_set he,measureReal_def,measure_congr he] at hgrid
  refine ⟨hgrid,hd,tendsto_nhds_unique hd ?_⟩
  simp_rw [hgrid]
  exact tendsto_const_nhds

end ProSto.Brownian
