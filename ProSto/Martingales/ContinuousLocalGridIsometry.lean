import ProSto.Martingales.ContinuousLocalGridTransform

/-! Genuine finite predictable-grid isometry, by conditional orthogonality
of the actual increments. This is derived from primitive martingale,
measurability and boundedness hypotheses, not an isometry contract. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}

lemma continuousLocal_grid_cross_zero (hM : Martingale M F P)
    (a : ℕ → ℝ≥0) (ha : Monotone a) (H : ℕ → Ω → ℝ)
    (hH : ∀ i, StronglyMeasurable[F (a i)] (H i)) (K L : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hbM : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ K) (hbH : ∀ᵐ ω ∂P, ∀ i, |H i ω| ≤ L) (N : ℕ) :
    Integrable (fun ω => continuousLocal_gridTransform M a H N ω*continuousLocal_gridTerm M a H N ω) P ∧
    (∫ ω, continuousLocal_gridTransform M a H N ω*continuousLocal_gridTerm M a H N ω ∂P)=0 := by
  let W := continuousLocal_gridTransform M a H N
  let C : Ω → ℝ := fun ω => W ω*H N ω
  let D : Ω → ℝ := fun ω => M (a (N+1)) ω-M (a N) ω
  have hw := continuousLocal_gridTransform_memLp hM a ha H hH K L hK hL hbM hbH N
  have ht := continuousLocal_gridTerm_memLp hM a ha H hH K L hK hL hbM hbH N
  have hi := hw.integrable_mul ht
  have hc : StronglyMeasurable[F (a N)] C :=
    (continuousLocal_gridTransform_measurable hM a ha H hH N).mul (hH N)
  have hd : Integrable D P := (hM.integrable _).sub (hM.integrable _)
  have hiCD : Integrable (fun ω => C ω*D ω) P := by
    convert hi using 1
    funext ω
    dsimp [C,D,W,continuousLocal_gridTerm]
    ring
  have hpull := condExp_mul_of_stronglyMeasurable_left hc hiCD hd
  have hd0 := continuousLocal_gridIncrement_condExp hM a ha N
  have he : (∫ ω, C ω*D ω ∂P)=0 := by
    calc
      _ = ∫ ω, P[(fun ω => C ω*D ω) | F (a N)] ω ∂P :=
        (integral_condExp (F.le (a N))).symm
      _ = ∫ ω, C ω*P[D | F (a N)] ω ∂P := integral_congr_ae hpull
      _ = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [hd0] with ω hω
        change C ω*P[D | F (a N)] ω=0
        rw [hω]
        simp
  refine ⟨hi,?_⟩
  convert he using 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro ω
  dsimp [C,D,W,continuousLocal_gridTerm]
  ring

/-- Every bounded predictable finite grid sum has the actual sum of its
increment energies as second moment. Original increments need not be
independent or Gaussian. -/
theorem continuousLocal_grid_isometry (hM : Martingale M F P)
    (a : ℕ → ℝ≥0) (ha : Monotone a) (H : ℕ → Ω → ℝ)
    (hH : ∀ i, StronglyMeasurable[F (a i)] (H i)) (K L : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hbM : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ K) (hbH : ∀ᵐ ω ∂P, ∀ i, |H i ω| ≤ L) (N : ℕ) :
    (∫ ω, (continuousLocal_gridTransform M a H N ω)^2 ∂P)=
      ∑ i ∈ Finset.range N, ∫ ω, (continuousLocal_gridTerm M a H i ω)^2 ∂P := by
  have hw := continuousLocal_gridTransform_memLp hM a ha H hH K L hK hL hbM hbH
  have ht := continuousLocal_gridTerm_memLp hM a ha H hH K L hK hL hbM hbH
  induction N with
  | zero => simp [continuousLocal_gridTransform]
  | succ N ih =>
    have hcross := continuousLocal_grid_cross_zero hM a ha H hH K L hK hL hbM hbH N
    have he : (fun ω => (continuousLocal_gridTransform M a H (N+1) ω)^2)=
        (fun ω => (continuousLocal_gridTransform M a H N ω)^2+
          2*(continuousLocal_gridTransform M a H N ω*continuousLocal_gridTerm M a H N ω)+
          (continuousLocal_gridTerm M a H N ω)^2) := by
      funext ω
      simp only [continuousLocal_gridTransform,Finset.sum_range_succ]
      ring
    rw [he]
    erw [integral_add ((hw N).integrable_sq.add (hcross.1.const_mul 2)) (ht N).integrable_sq,
      integral_add (hw N).integrable_sq (hcross.1.const_mul 2),integral_const_mul,hcross.2,ih]
    simp [Finset.sum_range_succ]

end
end ProSto.Martingales
