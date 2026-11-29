import ProSto.Martingales.ContinuousLocalSimpleLeftSums
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! Finite actual predictable grid sums for arbitrary bounded true
martingales. Adaptation, moment membership and conditional centered increments
are derived directly from the original filtration and primitive bounds. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

def continuousLocal_gridTerm {Ω : Type*} (M : ℝ≥0 → Ω → ℝ) (a : ℕ → ℝ≥0)
    (H : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) : ℝ := H i ω*(M (a (i+1)) ω-M (a i) ω)

def continuousLocal_gridTransform {Ω : Type*} (M : ℝ≥0 → Ω → ℝ) (a : ℕ → ℝ≥0)
    (H : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range N, continuousLocal_gridTerm M a H i ω

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}

lemma continuousLocal_gridTerm_measurable (hM : Martingale M F P)
    (a : ℕ → ℝ≥0) (ha : Monotone a) (H : ℕ → Ω → ℝ)
    (hH : ∀ i, StronglyMeasurable[F (a i)] (H i)) (i : ℕ) :
    StronglyMeasurable[F (a (i+1))] (continuousLocal_gridTerm M a H i) :=
  ((hH i).mono (F.mono (ha (Nat.le_succ i)))).mul
    ((hM.stronglyMeasurable _).sub ((hM.stronglyMeasurable _).mono (F.mono (ha (Nat.le_succ i)))))

lemma continuousLocal_gridTransform_measurable (hM : Martingale M F P)
    (a : ℕ → ℝ≥0) (ha : Monotone a) (H : ℕ → Ω → ℝ)
    (hH : ∀ i, StronglyMeasurable[F (a i)] (H i)) (N : ℕ) :
    StronglyMeasurable[F (a N)] (continuousLocal_gridTransform M a H N) := by
  induction N with
  | zero =>
    convert (stronglyMeasurable_const : StronglyMeasurable[F (a 0)] (fun _ : Ω => (0 : ℝ))) using 1
    funext ω
    simp [continuousLocal_gridTransform]
  | succ N ih =>
    convert (ih.mono (F.mono (ha (Nat.le_succ N)))).add
      (continuousLocal_gridTerm_measurable hM a ha H hH N) using 1
    funext ω
    simp [continuousLocal_gridTransform,Finset.sum_range_succ]

lemma continuousLocal_gridTerm_bound (M : ℝ≥0 → Ω → ℝ) (a : ℕ → ℝ≥0)
    (H : ℕ → Ω → ℝ) (K L : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (ω : Ω) (hM : ∀ t, |M t ω| ≤ K) (hH : ∀ i, |H i ω| ≤ L) (i : ℕ) :
    |continuousLocal_gridTerm M a H i ω| ≤ L*(2*K) := by
  unfold continuousLocal_gridTerm
  rw [abs_mul]
  have hdiff : |M (a (i+1)) ω-M (a i) ω| ≤ 2*K :=
    (abs_sub _ _).trans (by linarith [hM (a (i+1)),hM (a i)])
  exact mul_le_mul (hH i) hdiff (abs_nonneg _) hL

lemma continuousLocal_gridTransform_bound (M : ℝ≥0 → Ω → ℝ) (a : ℕ → ℝ≥0)
    (H : ℕ → Ω → ℝ) (K L : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (ω : Ω) (hM : ∀ t, |M t ω| ≤ K) (hH : ∀ i, |H i ω| ≤ L) (N : ℕ) :
    |continuousLocal_gridTransform M a H N ω| ≤ (N : ℝ)*(L*(2*K)) := by
  unfold continuousLocal_gridTransform
  calc
    _ ≤ ∑ i ∈ Finset.range N, |continuousLocal_gridTerm M a H i ω| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range N, L*(2*K) := Finset.sum_le_sum
      (fun i hi => continuousLocal_gridTerm_bound M a H K L hK hL ω hM hH i)
    _ = _ := by simp

lemma continuousLocal_gridTerm_memLp (hM : Martingale M F P)
    (a : ℕ → ℝ≥0) (ha : Monotone a) (H : ℕ → Ω → ℝ)
    (hH : ∀ i, StronglyMeasurable[F (a i)] (H i)) (K L : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hbM : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ K) (hbH : ∀ᵐ ω ∂P, ∀ i, |H i ω| ≤ L) (i : ℕ) :
    MemLp (continuousLocal_gridTerm M a H i) 2 P := by
  apply MemLp.of_bound ((continuousLocal_gridTerm_measurable hM a ha H hH i).mono (F.le _)).aestronglyMeasurable (L*(2*K))
  filter_upwards [hbM,hbH] with ω hm hh
  rw [Real.norm_eq_abs]
  exact continuousLocal_gridTerm_bound M a H K L hK hL ω hm hh i

lemma continuousLocal_gridTransform_memLp (hM : Martingale M F P)
    (a : ℕ → ℝ≥0) (ha : Monotone a) (H : ℕ → Ω → ℝ)
    (hH : ∀ i, StronglyMeasurable[F (a i)] (H i)) (K L : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hbM : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ K) (hbH : ∀ᵐ ω ∂P, ∀ i, |H i ω| ≤ L) (N : ℕ) :
    MemLp (continuousLocal_gridTransform M a H N) 2 P := by
  apply MemLp.of_bound ((continuousLocal_gridTransform_measurable hM a ha H hH N).mono (F.le _)).aestronglyMeasurable ((N : ℝ)*(L*(2*K)))
  filter_upwards [hbM,hbH] with ω hm hh
  rw [Real.norm_eq_abs]
  exact continuousLocal_gridTransform_bound M a H K L hK hL ω hm hh N

lemma continuousLocal_gridIncrement_condExp (hM : Martingale M F P)
    (a : ℕ → ℝ≥0) (ha : Monotone a) (i : ℕ) :
    P[(fun ω => M (a (i+1)) ω-M (a i) ω) | F (a i)] =ᵐ[P] (fun _ => (0 : ℝ)) := by
  have hs := condExp_sub (hM.integrable (a (i+1))) (hM.integrable (a i)) (F (a i))
  have hc := condExp_of_stronglyMeasurable (F.le (a i)) (hM.stronglyMeasurable (a i)) (hM.integrable (a i))
  filter_upwards [hs,hM.condExp_ae_eq (ha (Nat.le_succ i))] with ω hsω hmω
  change P[M (a (i+1))-M (a i) | F (a i)] ω=0
  rw [hsω]
  change P[M (a (i+1)) | F (a i)] ω-P[M (a i) | F (a i)] ω=0
  rw [hmω,congrFun hc ω]
  ring

end
end ProSto.Martingales
