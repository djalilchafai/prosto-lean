import ProSto.Poisson.PoissonDyadicUpperMonotonicity

/-! The literal strict-upper dyadic indicator series, including its value
on the null exceptional set of an almost surely finite stopping time. -/
open MeasureTheory ProbabilityTheory Set Filter ProSto.Poisson
open scoped ENNReal NNReal Topology
noncomputable section
namespace ProSto.Brownian

def englishDyadicStopSeries {Ω : Type*} (T : Ω → ℝ≥0∞) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∑' k : ℕ, (poissonStoppingDyadicCell T n k).indicator
    (fun _ => (poissonDyadicTime n (k+1) : ℝ≥0∞)) ω

theorem english_dyadic_stop_series_finite {Ω : Type*} (T : Ω → ℝ≥0∞) (n : ℕ) (ω : Ω)
    (hω : T ω < ∞) : englishDyadicStopSeries T n ω = poissonStoppingDyadic T n ω := by
  classical
  have hm : ω ∈ ⋃ k, poissonStoppingDyadicCell T n k := by
    rw [poissonStoppingDyadicCell_union]; exact hω
  obtain ⟨k,hk⟩ := mem_iUnion.mp hm
  rw [englishDyadicStopSeries,tsum_eq_single k,indicator_of_mem hk,poissonStoppingDyadic_on_cell T n k ω hk]
  intro j hj
  exact indicator_of_notMem (fun hj' => (poissonStoppingDyadicCell_disjoint T n hj).le_bot ⟨hj',hk⟩) _

theorem english_dyadic_stop_series_infinite {Ω : Type*} (T : Ω → ℝ≥0∞) (n : ℕ) (ω : Ω)
    (hω : T ω = ∞) : englishDyadicStopSeries T n ω = 0 ∧ poissonStoppingDyadic T n ω = ∞ := by
  classical
  constructor
  · have h (k : ℕ) : ω ∉ poissonStoppingDyadicCell T n k := fun h =>
      (show T ω < ∞ from h.2.trans ENNReal.coe_lt_top).ne hω
    simp [englishDyadicStopSeries,h]
  · simp [poissonStoppingDyadic,hω]

/-- Positive grid points are exactly the corresponding half-open cells.
The dyadic grid point zero has empty fiber for the extended approximation. -/
theorem english_dyadic_stop_grid_fibers {Ω : Type*} (T : Ω → ℝ≥0∞) (n : ℕ) :
    (∀ k, {ω | poissonStoppingDyadic T n ω = (poissonDyadicTime n (k+1) : ℝ≥0∞)} =
      poissonStoppingDyadicCell T n k) ∧ {ω | poissonStoppingDyadic T n ω = 0} = ∅ := by
  have cover (ω : Ω) (h : poissonStoppingDyadic T n ω < ∞) :
      ∃ j, ω ∈ poissonStoppingDyadicCell T n j := by
    have hm : ω ∈ ⋃ j, poissonStoppingDyadicCell T n j := by
      rw [poissonStoppingDyadicCell_union]
      exact (poissonStoppingDyadic_finite_iff T n ω).mp h
    exact mem_iUnion.mp hm
  constructor
  · intro k
    ext ω
    constructor
    · intro hk
      change poissonStoppingDyadic T n ω = _ at hk
      obtain ⟨j,hj⟩ := cover ω (hk ▸ ENNReal.coe_lt_top)
      have he := ENNReal.coe_injective ((poissonStoppingDyadic_on_cell T n j ω hj).symm.trans hk)
      have hnum := (div_left_inj' (show (2 : ℝ≥0)^n ≠ 0 by positivity)).mp he
      have hnat : j+1 = k+1 := by exact_mod_cast hnum
      exact Nat.add_right_cancel hnat ▸ hj
    · exact poissonStoppingDyadic_on_cell T n k ω
  · apply eq_empty_iff_forall_notMem.mpr
    intro ω hz
    change poissonStoppingDyadic T n ω = 0 at hz
    obtain ⟨j,hj⟩ := cover ω (hz ▸ ENNReal.zero_lt_top)
    have he := (poissonStoppingDyadic_on_cell T n j ω hj).symm.trans hz
    have hpos : 0 < poissonDyadicTime n (j+1) := by unfold poissonDyadicTime; positivity
    exact (ENNReal.coe_pos.mpr hpos).ne' he

/-- The extended stopping time is a pointwise upper approximation and hence
its literal stopping sigma-field contains that of the original time. The
series agrees with it almost surely whenever T is almost surely finite. -/
theorem english_dyadic_stop_source_properties {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (T : Ω → ℝ≥0∞) (hT : IsStoppingTime F T)
    (hfin : ∀ᵐ ω ∂P, T ω < ∞) (n : ℕ) :
    let S := poissonStoppingDyadic T n
    englishDyadicStopSeries T n =ᵐ[P] S ∧ T ≤ S ∧
    (∀ ω, poissonStoppingDyadic T (n+1) ω ≤ S ω) ∧
    (∀ᵐ ω ∂P, ∃ k, S ω = (poissonDyadicTime n (k+1) : ℝ≥0∞)) ∧
    (∀ᵐ ω ∂P, Tendsto (fun j => (poissonStoppingDyadic T j ω).toNNReal) atTop (𝓝 (T ω).toNNReal)) ∧
    ∃ hS : IsStoppingTime F S, sourcePoissonStoppingSigma F T hT ≤ sourcePoissonStoppingSigma F S hS := by
  have hle := poissonStoppingDyadic_le T n
  have hS := poissonStoppingDyadic_isStoppingTime F T hT n
  refine ⟨hfin.mono (fun ω h => english_dyadic_stop_series_finite T n ω h),hle,
    fun ω => poissonStoppingDyadic_antitone T ω (Nat.le_succ n),?_,
    hfin.mono (fun ω h => poissonStoppingDyadic_tendsto_finite T ω h),hS,?_⟩
  · filter_upwards [hfin] with ω h
    have hm : ω ∈ ⋃ k, poissonStoppingDyadicCell T n k := by rw [poissonStoppingDyadicCell_union]; exact h
    obtain ⟨k,hk⟩ := mem_iUnion.mp hm
    exact ⟨k,poissonStoppingDyadic_on_cell T n k ω hk⟩
  · intro A hA
    refine ⟨hA.1,fun t => ?_⟩
    have he : A ∩ {ω | poissonStoppingDyadic T n ω ≤ (t : ℝ≥0∞)} =
        (A ∩ {ω | T ω ≤ (t : ℝ≥0∞)}) ∩ {ω | poissonStoppingDyadic T n ω ≤ (t : ℝ≥0∞)} := by
      ext ω
      exact ⟨fun ⟨a,h⟩ => ⟨⟨a,(hle ω).trans h⟩,h⟩,fun ⟨⟨a,_⟩,h⟩ => ⟨a,h⟩⟩
    rw [he]
    exact (hA.2 t).inter (hS t)

end ProSto.Brownian
