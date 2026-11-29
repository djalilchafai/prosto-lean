import ProSto.Markov.SourceErgodicSignedAverages
import ProSto.Markov.SourceInvariantClassReturnCoordinates

/-! The increasing finite-set indicator proof of the null recurrent time average. -/
open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

theorem ergodic_finite_exhaustion_null_average (S : SourceMarkovProcess Ω E)
    (hi : ∀ x y, sourceKernelLeads S.transition x y)
    (hn : ∀ x, chapterNullRecurrent S.transition S.transition_row_sum x)
    (μ : Measure E) (hinv : SourceInvariantMeasure S.transition μ)
    (f : E → ℝ) (hf : Integrable f μ) (hp : ∀ z, 0 ≤ f z)
    (F : ℕ → Finset E) (hmono : Monotone F) (hex : ⋃ k,(F k:Set E)=univ) :
    let g := fun k => (F k : Set E).indicator (fun _ => (1:ℝ))
    let B := fun (h : E → ℝ) (n : ℕ) (ω : Ω) => pathRewardSum h (n+1) (S.trajectory ω)
    μ univ=⊤ ∧ (∀ k, Integrable (g k) μ ∧ (∫ z,g k z ∂μ) = (μ (F k)).toReal) ∧
      Tendsto (fun k => (μ (F k)).toReal) atTop atTop ∧
      Tendsto (fun k => (∫ z,f z ∂μ)/(μ (F k)).toReal) atTop (𝓝 0) ∧
      ∀ᵐ ω ∂S.measure,
        (∀ k, 0 < μ (F k) →
          (∀ᶠ n : ℕ in atTop, 0 < B (g k) n ω ∧ 0 ≤ B f n ω/(n+1:ℕ) ∧
            B f n ω/(n+1:ℕ) ≤ B f n ω/B (g k) n ω) ∧
          Tendsto (fun n => B f n ω/B (g k) n ω) atTop (𝓝 ((∫ z,f z ∂μ)/(μ (F k)).toReal))) ∧
        Tendsto (fun n => B f n ω/(n+1:ℕ)) atTop (𝓝 0) := by
  intro g B
  obtain ⟨x,hx⟩ := sourceMeasure_has_positive_atom μ hinv.2.1
  have hc : sourceCommunicationClass S.transition x=univ := eq_univ_of_forall fun y => Or.inr ⟨hi x y,hi y x⟩
  have hC : sourceIsRecurrenceClass S.transition S.transition_row_sum univ := ⟨⟨x,hc⟩,fun y _ => (hn y).1⟩
  have hμ : chapterInvariantMeasure S.transition μ := ⟨hinv.2.1,hinv.1,hinv.2.2⟩
  have hm := (recurrent_class_measure_return_coordinates _ _ univ hC x (mem_univ x) μ hμ (by simp)).2.2.2.1
  have htop : μ univ=⊤ := by simpa [(hn x).2,ENNReal.mul_top hx.ne'] using hm
  have finite (k : ℕ) : μ (F k) ≠ ⊤ := by
    have eq : (⋃ z∈(F k : Set E),({z}:Set E)) = F k := by ext; simp
    rw [←eq]
    exact measure_biUnion_ne_top (μ:=μ) (F k).finite_toSet (f:=fun z => ({z}:Set E)) (fun z _ => hinv.1 z)
  have means (k : ℕ) : Integrable (g k) μ ∧ (∫ z,g k z ∂μ) = (μ (F k)).toReal := by
    have m := (F k).finite_toSet.measurableSet
    refine ⟨(integrable_indicator_iff m).mpr (integrableOn_const (finite k)),?_⟩
    simp [g,integral_indicator m,measureReal_def]
  have masses : Tendsto (fun k => μ (F k)) atTop (𝓝 ⊤) := by
    simpa only [hex,htop,Function.comp_def] using tendsto_measure_iUnion_atTop (μ:=μ) (s:=fun k => (F k:Set E)) hmono
  have hreal : Tendsto (fun k => (μ (F k)).toReal) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    have h := masses.eventually (lt_mem_nhds (ENNReal.ofReal_lt_top (r:=max 0 b)))
    filter_upwards [h] with k hk
    exact (le_max_right 0 b).trans ((ENNReal.toReal_ofReal (le_max_left 0 b)) ▸ (ENNReal.toReal_mono (finite k) hk.le))
  have hlast : Tendsto (fun k => (∫ z,f z ∂μ)/(μ (F k)).toReal) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hreal).const_mul (∫ z,f z ∂μ)
  have hnon (h : E → ℝ) (hh : ∀ z,0≤h z) (n : ℕ) (ω : Ω) : 0≤B h n ω :=
    Finset.sum_nonneg (fun _ _ => hh _)
  have gnn (k : ℕ) (z : E) : 0≤g k z := by simp [g,Set.indicator]; split <;> norm_num
  have bound (k n : ℕ) (ω : Ω) : B (g k) n ω ≤ (n+1:ℕ) := by
    calc
      _ ≤ ∑ _j ∈ Finset.range (n+1), (1:ℝ) := by
        apply Finset.sum_le_sum; intro j _
        simp [g,Set.indicator]; split <;> norm_num
      _ = _ := by simp
  have all (k : ℕ) : ∀ᵐ ω ∂S.measure, 0 < μ (F k) →
      (∀ᶠ n : ℕ in atTop, 0 < B (g k) n ω ∧ 0 ≤ B f n ω/(n+1:ℕ) ∧
        B f n ω/(n+1:ℕ) ≤ B f n ω/B (g k) n ω) ∧
      Tendsto (fun n => B f n ω/B (g k) n ω) atTop (𝓝 ((∫ z,f z ∂μ)/(μ (F k)).toReal)) := by
    by_cases hk : 0 < μ (F k)
    · have hval : (∫ z,g k z ∂μ) ≠ 0 := (means k).2 ▸ (ENNReal.toReal_pos hk.ne' (finite k)).ne'
      have law := (ergodic_signed_ratio S hi (fun z => (hn z).1) μ hinv f (g k) hf (means k).1 hval).2
      filter_upwards [law] with ω hh _
      have hlate := tendsto_add_atTop_nat 1
      refine ⟨?_,by simpa [B,pathRewardSum,(means k).2,Function.comp_def] using hh.2.comp hlate⟩
      filter_upwards [hlate.eventually hh.1] with n hng
      have hpos : 0 < B (g k) n ω := lt_of_le_of_ne (hnon _ (gnn k) n ω) (Ne.symm hng)
      exact ⟨hpos,div_nonneg (hnon f hp n ω) (by positivity),div_le_div_of_nonneg_left (hnon f hp n ω) hpos (bound k n ω)⟩
    · exact ae_of_all _ fun _ h => (hk h).elim
  refine ⟨htop,means,hreal,hlast,?_⟩
  filter_upwards [ae_all_iff.mpr all] with ω hω
  refine ⟨hω,tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun n =>
    hb.trans_le (div_nonneg (hnon f hp n ω) (by positivity)),?_⟩⟩
  intro b hb
  obtain ⟨k,hk,hpμ⟩ := ((hlast.eventually_lt_const hb).and (hreal.eventually_gt_atTop 0)).exists
  have h := hω k (ENNReal.toReal_pos_iff.mp hpμ).1
  filter_upwards [h.1,h.2.eventually_lt_const hk] with n hbox hcut
  exact hbox.2.2.trans_lt hcut

end ProSto.Markov
