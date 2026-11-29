import ProSto.Martingales.DoobMaximalSourceSupremum
import ProSto.Martingales.UpcrossingSourceTheorem
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! The distinct monotone-convergence applications in the Doob maximal
inequality and the upcrossing convergence proof. -/
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Martingales

/-- The finite moments of the original running maximum increase to the
extended moment of the coordinate supremum, with infinite limits allowed. -/
theorem source_maximum_moments_monotone_limit {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (X n))
    (hn : ∀ n, 0≤ᵐ[P] X n) (p : ℝ) (hp : 1<p) :
    let M := fun n => ∫⁻ ω, ENNReal.ofReal ((doobFiniteMaximum X n ω)^p) ∂P
    let I := ∫⁻ ω, (doobSourceSupremum X ω)^p ∂P
    Monotone M ∧ (⨆ n, M n) = I ∧ Tendsto M atTop (𝓝 I) := by
  intro M I
  let F := fun n (ω : Ω) => ENNReal.ofReal ((max 0 (doobFiniteMaximum X n ω))^p)
  have hp0 : 0<p := by linarith
  have hm' (n : ℕ) : Measurable (doobFiniteMaximum X n) := by
    induction n with
    | zero => exact hm 0
    | succ n ih => exact ih.max (hm _)
  have fm (n : ℕ) : Measurable (F n) := ENNReal.measurable_ofReal.comp
    ((Real.continuous_rpow_const hp0.le).measurable.comp (measurable_const.max (hm' n)))
  have mo : Monotone F := monotone_nat_of_le_succ fun n ω =>
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (le_max_left 0 _)
      (max_le_max_left 0 (le_max_left _ _)) hp0.le)
  have eq (n : ℕ) : M n = ∫⁻ ω, F n ω ∂P := by
    apply lintegral_congr_ae
    filter_upwards [ae_all_iff.mpr hn] with ω hw
    have pos : 0≤doobFiniteMaximum X n ω := (hw 0).trans (doobSource_coordinate_le_maximum X ω 0 n (Nat.zero_le _))
    simp [F,max_eq_right pos]
  have mm : Monotone M := fun i j hij => by
    simpa only [eq] using (lintegral_mono (μ:=P) (mo hij))
  have sup : I = ⨆ n, M n := by
    simp only [eq,I,doobSource_supremum_rpow_eq X p hp0]
    exact lintegral_iSup fm mo
  exact ⟨mm,sup.symm,sup ▸ tendsto_atTop_iSup mm⟩

/-- The source inclusive horizon n counts exactly the completions by time n.
Taking the pointwise supremum gives its infinite completion-indicator sum. -/
theorem source_upcrossing_count_iSup (x : ℕ → ℝ) (a b : ℝ) (hab : a<b) :
    (⨆ n, (sourceUpcrossingsAt x a b n : ℝ≥0∞)) = sourceUpcrossingCount x a b := by
  classical
  let f := fun n k : ℕ => if ∃ t, (upcrossingFirstPassageState x a b (k+1)).2=some t ∧ t≤n
    then (1:ℝ≥0∞) else 0
  have mono : Monotone f := by
    intro n m h k
    dsimp [f]
    split_ifs with hn hm hm
    · exact le_rfl
    · obtain ⟨t,ht,htn⟩ := hn
      exact (hm ⟨t,ht,htn.trans h⟩).elim
    all_goals simp
  have point (k : ℕ) : (⨆ n, f n k) = if k∈upcrossingCompletionIndices x a b then 1 else 0 := by
    by_cases hw : k∈upcrossingCompletionIndices x a b
    · simp only [hw, ↓reduceIte]
      obtain ⟨t,ht⟩ := hw
      refine le_antisymm (iSup_le fun n => by simp [f]; split_ifs <;> simp) ?_
      exact le_iSup_of_le t (by simp [f,ht])
    · simp only [hw, ↓reduceIte]
      apply le_antisymm _ bot_le
      apply iSup_le
      intro n
      have hn : ¬ ∃ t, (upcrossingFirstPassageState x a b (k+1)).2=some t ∧ t≤n :=
        fun ⟨t,he,_⟩ => hw ⟨t,he⟩
      simp [f,hn]
  have eq (n : ℕ) : (sourceUpcrossingsAt x a b n : ℝ≥0∞) = ∫⁻ k, f n k ∂Measure.count := by
    rw [lintegral_count]
    exact sourceUpcrossingsAt_eq_indicator_tsum x hab n
  rw [sourceUpcrossingCount,← lintegral_count]
  simp only [eq,← point]
  exact (lintegral_iSup (fun n => measurable_of_countable (f n)) mono).symm

/-- The expectations of the original finite source counts converge increasingly
to the expectation of the actual infinite upcrossing count. -/
theorem source_upcrossing_means_monotone_limit {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (F : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (hm : StronglyAdapted F X)
    (a b : ℝ) (hab : a<b) :
    let U := fun n => ∫⁻ ω, (sourceUpcrossingsAt (fun i => X i ω) a b n : ℝ≥0∞) ∂P
    let I := ∫⁻ ω, sourceUpcrossingCount (fun i => X i ω) a b ∂P
    Monotone U ∧ (⨆ n, U n)=I ∧ Tendsto U atTop (𝓝 I) := by
  intro U I
  let f := fun n ω => (upcrossingsBefore a b X (n+1) ω : ℝ≥0∞)
  have meas (n : ℕ) : Measurable (f n) := measurable_from_top.comp (hm.measurable_upcrossingsBefore hab)
  have mo : Monotone f := fun i j hij ω => Nat.cast_le.mpr (upcrossingsBefore_mono (f:=X) hab (Nat.succ_le_succ hij) ω)
  have eq (n : ℕ) : U n = ∫⁻ ω, f n ω ∂P := by simp only [U,f,sourceUpcrossingsAt_eq_bounded_count X hab]
  have mon : Monotone U := fun i j hij => by simpa only [eq] using lintegral_mono (μ:=P) (mo hij)
  have he : I = ⨆ n, U n := by
    simp only [I,eq,← source_upcrossing_count_iSup _ a b hab,sourceUpcrossingsAt_eq_bounded_count X hab]
    exact lintegral_iSup meas mo
  exact ⟨mon,he.symm,he ▸ tendsto_atTop_iSup mon⟩

end ProSto.Martingales
