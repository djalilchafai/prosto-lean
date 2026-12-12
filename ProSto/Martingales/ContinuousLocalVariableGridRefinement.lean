import ProSto.Martingales.ContinuousLocalGridTransform

/-! Arbitrary finite variable-block refinement algebra, including empty
blocks/repeated coarse times. This is a deterministic prerequisite for
all-mesh identification, not a supplied limiting refinement contract. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

private lemma continuousLocal_Ico_increment_sum (f : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    (∑ i ∈ Finset.Ico a b, (f (i+1)-f i))=f b-f a := by
  rw [Finset.sum_Ico_eq_sub _ hab,Finset.sum_range_sub,Finset.sum_range_sub]
  ring

def continuousLocal_variableBlockWeight {Ω : Type*} (M : ℝ≥0 → Ω → ℝ)
    (a : ℕ → ℝ≥0) (p : ℕ → ℕ) (N i : ℕ) (ω : Ω) : ℝ := by
  classical
  exact ∑ j ∈ Finset.range N, if p j ≤ i ∧ i < p (j+1) then M (a j) ω else 0

lemma continuousLocal_variable_gridLeft_refinement {Ω : Type*}
    (M : ℝ≥0 → Ω → ℝ) (a b : ℕ → ℝ≥0) (p : ℕ → ℕ)
    (hp : Monotone p) (href : ∀ j, b (p j)=a j) (N : ℕ) (ω : Ω) :
    continuousLocal_gridTransform M b (continuousLocal_variableBlockWeight M a p N) (p N) ω=
      continuousLocal_gridTransform M a (fun i => M (a i)) N ω := by
  classical
  unfold continuousLocal_gridTransform continuousLocal_gridTerm continuousLocal_variableBlockWeight
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  have hjN : j+1 ≤ N := by have := Finset.mem_range.mp hj;omega
  have he : (Finset.range (p N)).filter (fun i => p j ≤ i ∧ i < p (j+1))=
      Finset.Ico (p j) (p (j+1)) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨h.2.trans_le (hp hjN),h⟩
  calc
    (∑ i ∈ Finset.range (p N),
      (if p j ≤ i ∧ i < p (j+1) then M (a j) ω else 0)*(M (b (i+1)) ω-M (b i) ω))=
        M (a j) ω*∑ i ∈ Finset.Ico (p j) (p (j+1)), (M (b (i+1)) ω-M (b i) ω) := by
      rw [Finset.mul_sum,← he]
      simp only [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i hi
      split_ifs <;> simp_all
    _ = _ := by
      rw [continuousLocal_Ico_increment_sum (fun i => M (b i) ω) (p j) (p (j+1))
        (hp (Nat.le_succ j)),href (j+1),href j]

lemma continuousLocal_variableBlockWeight_eq {Ω : Type*}
    (M : ℝ≥0 → Ω → ℝ) (a : ℕ → ℝ≥0) (p : ℕ → ℕ) (hp : Monotone p)
    (N i j : ℕ) (hj : j<N) (hji : p j ≤ i ∧ i<p (j+1)) (ω : Ω) :
    continuousLocal_variableBlockWeight M a p N i ω=M (a j) ω := by
  classical
  unfold continuousLocal_variableBlockWeight
  rw [Finset.sum_eq_single j]
  · exact ite_eq_left hji
  · intro k hk hkj
    have hn : ¬ (p k ≤ i ∧ i<p (k+1)) := by
      intro hki
      rcases lt_or_gt_of_ne hkj with hlt | hlt
      · have hh := hp (show k+1 ≤ j by omega)
        omega
      · have hh := hp (show j+1 ≤ k by omega)
        omega
    simp [hn]
  · intro hnot
    exact (hnot (Finset.mem_range.mpr hj)).elim

lemma continuousLocal_variableBlockWeight_bound {Ω : Type*}
    (M : ℝ≥0 → Ω → ℝ) (a : ℕ → ℝ≥0) (p : ℕ → ℕ) (hp : Monotone p)
    (N i : ℕ) (ω : Ω) (K : ℝ) (hK : 0 ≤ K) (hb : ∀ t, |M t ω| ≤ K) :
    |continuousLocal_variableBlockWeight M a p N i ω| ≤ K := by
  classical
  by_cases hj : ∃ j<N, p j ≤ i ∧ i<p (j+1)
  · obtain ⟨j,hj,hji⟩ := hj
    rw [continuousLocal_variableBlockWeight_eq M a p hp N i j hj hji ω]
    exact hb _
  · have he : continuousLocal_variableBlockWeight M a p N i ω=0 := by
      unfold continuousLocal_variableBlockWeight
      apply Finset.sum_eq_zero
      intro j hjN
      have hn : ¬ (p j ≤ i ∧ i<p (j+1)) := by
        intro hji
        exact hj ⟨j,Finset.mem_range.mp hjN,hji⟩
      simp [hn]
    simpa only [he,abs_zero] using hK

lemma continuousLocal_variableBlockWeight_stronglyMeasurable {Ω : Type*}
    [mΩ : MeasurableSpace Ω] (F : Filtration ℝ≥0 mΩ)
    (M : ℝ≥0 → Ω → ℝ) (hm : StronglyAdapted F M)
    (a b : ℕ → ℝ≥0) (hb : Monotone b) (p : ℕ → ℕ)
    (href : ∀ j, b (p j)=a j) (N i : ℕ) :
    StronglyMeasurable[F (b i)] (continuousLocal_variableBlockWeight M a p N i) := by
  classical
  unfold continuousLocal_variableBlockWeight
  apply Finset.stronglyMeasurable_fun_sum
  intro j hj
  by_cases hji : p j ≤ i ∧ i<p (j+1)
  · simp only [ite_eq_left hji]
    exact (hm (a j)).mono (F.mono (by rw [← href j];exact hb hji.1))
  · simpa only [ite_eq_right hji] using
      (stronglyMeasurable_const : StronglyMeasurable[F (b i)] (fun _ : Ω => (0 : ℝ)))

end
end ProSto.Martingales
