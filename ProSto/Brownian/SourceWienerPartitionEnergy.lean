import ProSto.Brownian.SourceWienerOrderedStepDensity
import ProSto.Brownian.WienerIntegralInnerIdentity

/-! Every term of the squared-increment computation of the Wiener
step-integral isometry on the original probability space. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace ProSto.Brownian

private lemma interval_gram {n : ℕ} (u : Fin (n+1) → ℝ≥0) (hu : StrictMono u) (i j : Fin n) :
    inner ℝ (sourceWienerInterval (u i.castSucc) (u i.succ))
      (sourceWienerInterval (u j.castSucc) (u j.succ)) =
      if i = j then ((u i.succ : ℝ) - u i.castSucc) else 0 := by
  have hm {a b : Fin (n+1)} (h : a ≤ b) : (u a : ℝ) ≤ u b := hu.monotone h
  rw [sourceWienerInterval_eq_time_sub (hu.monotone (Fin.castSucc_le_succ i)),
    sourceWienerInterval_eq_time_sub (hu.monotone (Fin.castSucc_le_succ j)),
    inner_sub_left, inner_sub_right, inner_sub_right]
  simp only [sourceWienerTimeVector_inner]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have h : i.succ ≤ j.castSucc := (show i.val + 1 ≤ j.val from hij)
    have h1 := hm h
    have h2 := hm (Fin.castSucc_le_succ i)
    have h3 := hm (Fin.castSucc_le_succ j)
    simp [hij.ne, min_eq_left (h1.trans h3), min_eq_left h1,
      min_eq_left (h2.trans (h1.trans h3)), min_eq_left (h2.trans h1)]
  · simp [min_eq_left (hm (Fin.castSucc_le_succ i)), min_eq_right (hm (Fin.castSucc_le_succ i))]
  · have h : j.succ ≤ i.castSucc := (show j.val + 1 ≤ i.val from hji)
    have h1 := hm h
    have h2 := hm (Fin.castSucc_le_succ j)
    have h3 := hm (Fin.castSucc_le_succ i)
    simp [hji.ne.symm, min_eq_right (h1.trans h3), min_eq_right h1,
      min_eq_right (h2.trans (h1.trans h3)), min_eq_right (h2.trans h1)]

theorem source_wiener_partition_energy {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) {n : ℕ} (u : Fin (n+1) → ℝ≥0)
    (hu : StrictMono u) (a : Fin n → ℝ) :
    let D := fun (i : Fin n) ω => B (u i.succ) ω - B (u i.castSucc) ω
    let f := sourceWienerPartitionIntegrand u a
    (∫ ω, (sourceWienerPartitionSum B u a ω)^2 ∂P) =
      ∑ i, ∑ j, ∫ ω, (a i * D i ω) * (a j * D j ω) ∂P ∧
    (∑ i, ∑ j, ∫ ω, (a i * D i ω) * (a j * D j ω) ∂P) =
      ∑ i, ∫ ω, (a i)^2 * (D i ω)^2 ∂P ∧
    (∑ i, ∫ ω, (a i)^2 * (D i ω)^2 ∂P) =
      ∑ i, (a i)^2 * ((u i.succ : ℝ)-u i.castSucc) ∧
    (∑ i, (a i)^2 * ((u i.succ : ℝ)-u i.castSucc)) =
      ∫ t in Ici (0 : ℝ), |f t|^2 := by
  classical
  let V := fun i : Fin n => sourceWienerInterval (u i.castSucc) (u i.succ)
  let f := sourceWienerPartitionIntegrand u a
  let X := sourceWienerVariable P B hB
  let D := fun (i : Fin n) ω => B (u i.succ) ω-B (u i.castSucc) ω
  have hvar (i) : X (V i) =ᵐ[P] D i := sourceWienerIntegral_interval_ae P B hB
    (hu.monotone (Fin.castSucc_le_succ i))
  have hpair (i j : Fin n) : (∫ ω, (a i * D i ω) * (a j * D j ω) ∂P) =
      a i * a j * inner ℝ (V i) (V j) := by
    calc
      _ = ∫ ω, (a i*a j) * (X (V i) ω * X (V j) ω) ∂P := by
        apply integral_congr_ae
        filter_upwards [hvar i, hvar j] with ω hi hj
        rw [hi,hj]
        ring
      _ = _ := by rw [integral_const_mul, sourceWienerIntegral_product_integral]
  have hdouble : inner ℝ f f = ∑ i, ∑ j, a i * a j * inner ℝ (V i) (V j) := by
    simp only [f, sourceWienerPartitionIntegrand, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, V]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [real_inner_comm (sourceWienerInterval (u j.castSucc) (u j.succ))]
    ring
  have hsq (i : Fin n) : (∫ ω, (a i)^2 * (D i ω)^2 ∂P) =
      (a i)^2 * ((u i.succ : ℝ) - u i.castSucc) := by
    calc
      _ = ∫ ω, (a i * D i ω) * (a i * D i ω) ∂P := by
        apply integral_congr_ae
        filter_upwards [] with ω
        ring
      _ = _ := by rw [hpair, show inner ℝ (V i) (V i) = _ from interval_gram u hu i i]; simp [sq]
  have hdiag : (∑ i, ∑ j, a i*a j*inner ℝ (V i) (V j)) =
      ∑ i, (a i)^2*((u i.succ : ℝ)-u i.castSucc) := by
    simp [V, interval_gram u hu, mul_ite, sq]
  dsimp only
  change _ = (∑ i, ∑ j, ∫ ω, (a i*D i ω)*(a j*D j ω) ∂P) ∧
    (∑ i, ∑ j, ∫ ω, (a i*D i ω)*(a j*D j ω) ∂P) = (∑ i, ∫ ω, (a i)^2*(D i ω)^2 ∂P) ∧
    (∑ i, ∫ ω, (a i)^2*(D i ω)^2 ∂P) = _ ∧ _
  simp only [hpair, hsq]
  refine ⟨?_, hdiag, trivial, ?_⟩
  · rw [← hdouble, ← sourceWienerIntegral_product_integral P B hB]
    apply integral_congr_ae
    filter_upwards [source_wiener_ordered_step_formula P B hB u hu a] with ω he
    change _ = (sourceWienerIntegral P B hB f) ω * (sourceWienerIntegral P B hB f) ω
    rw [he, sq]
  · rw [← hdiag, ← hdouble, sourceWienerHilbert_inner_integral]
    apply integral_congr_ae
    filter_upwards [] with t
    simp [f, sq]

end ProSto.Brownian
