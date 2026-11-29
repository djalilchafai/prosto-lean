import ProSto.Brownian.BrownianNullAugmentedFiltration
import ProSto.Brownian.SourceBrownianStoppedValueAEMeasurable
import ProSto.Poisson.PoissonDyadicUpperMonotonicity
import ProSto.Brownian.BrownianRawNondegenerateBoundary

/-! Localization at T∧t in the English strong Markov proof, using bounded
finite-range stopping times and retaining the distinction between raw
measurability and almost-sure measurability. -/

open MeasureTheory ProbabilityTheory Set Filter ProSto.Poisson
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

def englishClippedStop {Ω : Type*} (T : Ω → ℝ≥0∞) (t : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  min (poissonStoppingDyadic (fun z => min (T z) (t:ℝ≥0∞)) n ω) t

/-- The upper-grid approximation to T∧t, clipped back to t, has finite
range in [0,t] even if T can be infinite. It is a stopping time and tends
downward to T∧t on every path. -/
theorem english_clipped_stopping_approximations {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 mΩ) (T : Ω → ℝ≥0∞) (hT : IsStoppingTime F T) (t : ℝ≥0) :
    (∀ n, IsStoppingTime F (englishClippedStop T t n) ∧ (range (englishClippedStop T t n)).Finite ∧
      ∀ ω, englishClippedStop T t n ω ≤ t) ∧
    ∀ ω, Antitone (fun n => englishClippedStop T t n ω) ∧
      Tendsto (fun n => (englishClippedStop T t n ω).toNNReal) atTop (𝓝 (min (T ω) t).toNNReal) := by
  let U := fun ω => min (T ω) (t:ℝ≥0∞)
  have hU (ω : Ω) : U ω < ∞ := (min_le_right _ _).trans_lt ENNReal.coe_lt_top
  have hle (ω : Ω) : (U ω).toNNReal ≤ t := by
    simpa using ENNReal.toNNReal_mono ENNReal.coe_ne_top (show U ω ≤ (t:ℝ≥0∞) from min_le_right _ _)
  have he (n : ℕ) (ω : Ω) : englishClippedStop T t n ω =
      ((min (poissonDyadicUpper n (U ω).toNNReal) t : ℝ≥0):ℝ≥0∞) := by
    change min (poissonStoppingDyadic U n ω) _ = _
    simp only [poissonStoppingDyadic,ite_eq_right (hU ω).ne,ENNReal.coe_min]
  constructor
  · intro n
    refine ⟨(poissonStoppingDyadic_isStoppingTime F U (hT.min_const t) n).min_const t,?_,fun _ => min_le_right _ _⟩
    let g (k : ℕ) : ℝ≥0∞ := (min (((k+1 : ℕ):ℝ≥0) / 2^n) t : ℝ≥0)
    apply ((finite_Iic (Nat.floor (t*2^n))).image g).subset
    rintro _ ⟨ω,rfl⟩
    refine ⟨Nat.floor ((U ω).toNNReal * 2^n),Nat.floor_mono (mul_le_mul_of_nonneg_right (hle ω) (by positivity)),?_⟩
    exact (he n ω).symm
  · intro ω
    refine ⟨fun i j hij => min_le_min_right _ (poissonStoppingDyadic_antitone U ω hij),?_⟩
    simp_rw [he,ENNReal.toNNReal_coe]
    simpa only [min_eq_left (hle ω)] using (poissonDyadicUpper_tendsto (U ω).toNNReal).min
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => t) atTop (𝓝 t))

private theorem finite_stop_evaluation {Ω V : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace V]
    (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → V) (had : ∀ r, Measurable[F r] (B r))
    (D : Ω → ℝ≥0∞) (t : ℝ≥0) (hd : IsStoppingTime F D) (hr : (range D).Finite)
    (hb : ∀ ω, D ω ≤ t) : Measurable[F t] (fun ω => B (D ω).toNNReal ω) := by
  classical
  let : Countable (range D) := hr.countable.to_subtype
  have hm : Measurable[F t] D := hd.measurable_of_le hb
  have hval (r : range D) : Measurable[F t] (B r.val.toNNReal) := by
    obtain ⟨ω,hω⟩ := r.prop
    apply (had _).mono (F.mono ?_) le_rfl
    rw [← hω]; simpa using ENNReal.toNNReal_mono ENNReal.coe_ne_top (hb ω)
  intro C hC
  have he : (fun ω => B (D ω).toNNReal ω) ⁻¹' C =
      ⋃ r : range D, {ω | D ω = r.val} ∩ B r.val.toNNReal ⁻¹' C := by
    ext ω; constructor
    · intro h
      exact mem_iUnion.mpr ⟨⟨D ω,⟨ω,rfl⟩⟩,rfl,h⟩
    · intro h
      obtain ⟨r,hr,hCω⟩ := mem_iUnion.mp h
      change B (D ω).toNNReal ω ∈ C
      rw [hr]; exact hCω
  rw [he]
  exact MeasurableSet.iUnion (fun r => (measurableSet_eq_fun hm measurable_const).inter (hC.preimage (hval r)))

/-- Exact localization for every Borel event, and the F_t-measurability of
each finite-range observation used in the limiting proof. -/
theorem english_stopped_value_localization {Ω V : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → V)
    (had : ∀ r, Measurable[F r] (B r)) (hc : ∀ᵐ ω ∂P, Continuous (fun r => B r ω))
    (T : Ω → ℝ≥0∞) (hT : IsStoppingTime F T) (t : ℝ≥0) :
    (∀ C : Set V, (sourceBrownianStoppedValue B T ⁻¹' C) ∩ {ω | T ω ≤ t} =
      (fun ω => B (min (T ω) t).toNNReal ω) ⁻¹' C ∩ {ω | T ω ≤ t}) ∧
    (∀ n, Measurable[F t] (fun ω => B (englishClippedStop T t n ω).toNNReal ω)) ∧
    (∀ᵐ ω ∂P, Tendsto (fun n => B (englishClippedStop T t n ω).toNNReal ω) atTop
      (𝓝 (B (min (T ω) t).toNNReal ω))) ∧
    ((∀ ω, Continuous (fun r => B r ω)) →
      ∀ C : Set V, MeasurableSet C → MeasurableSet[F t]
        ((sourceBrownianStoppedValue B T ⁻¹' C) ∩ {ω | T ω ≤ t})) := by
  have hd := english_clipped_stopping_approximations F T hT t
  have hset (C : Set V) : (sourceBrownianStoppedValue B T ⁻¹' C) ∩ {ω | T ω ≤ t} =
      (fun ω => B (min (T ω) t).toNNReal ω) ⁻¹' C ∩ {ω | T ω ≤ t} := by
    ext ω
    by_cases h : T ω ≤ (t:ℝ≥0∞)
    · simp [sourceBrownianStoppedValue,sourceBrownianStoppedFuture,(h.trans_lt ENNReal.coe_lt_top).ne,h]
    · simp [h]
  have hm (n : ℕ) := finite_stop_evaluation F B had (englishClippedStop T t n) t
    (hd.1 n).1 (hd.1 n).2.1 (hd.1 n).2.2
  have hlim (ω : Ω) (c : Continuous (fun r => B r ω)) := c.continuousAt.tendsto.comp (hd.2 ω).2
  refine ⟨hset,hm,hc.mono (fun ω h => hlim ω h),fun c C hC => ?_⟩
  have hobs : Measurable[F t] (fun ω => B (min (T ω) t).toNNReal ω) := by
    let : MeasurableSpace Ω := F t
    exact measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.mpr fun ω => hlim ω (c ω))
  rw [hset C]; exact (hC.preimage hobs).inter (hT t)

/-- If the filtration contains all ambient null sets at time zero, raw
stopped-value measurability follows even with only almost-sure continuity. -/
theorem english_stopped_value_measurable_complete {Ω V : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] [CompleteSpace V]
    (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (hF : BrownianCompleteFiltration P F)
    (B : ℝ≥0 → Ω → V) (had : ∀ r, Measurable[F r] (B r))
    (hc : ∀ᵐ ω ∂P, Continuous (fun r => B r ω)) (T : Ω → ℝ≥0∞) (hT : IsStoppingTime F T) :
    Measurable[sourcePoissonStoppingSigma F T hT] (sourceBrownianStoppedValue B T) := by
  have h := sourceBrownianStoppedValue_aestronglyMeasurable_stopping P F B had hc T hT
  obtain ⟨g,hg,he⟩ := h
  let : P.IsComplete := hF.ambient_isComplete
  intro C hC
  have hm : MeasurableSet[sourcePoissonStoppingSigma F T hT] (g ⁻¹' C) := hC.preimage hg.measurable
  have hset : sourceBrownianStoppedValue B T ⁻¹' C =ᵐ[P] g ⁻¹' C :=
    he.mono fun _ hω => propext (by simp only [mem_preimage,hω])
  refine ⟨(hm.1.nullMeasurableSet.congr hset.symm).measurable_of_complete,fun t => ?_⟩
  exact brownian_completed_event_of_ae P F hF t (hm.2 t) (hset.inter .rfl)

end ProSto.Brownian
