import ProSto.Markov.SourceErgodicExcursionRewardProof

/-! An occupation ratio estimates the normalized invariant measure even when
the return mean is infinite. -/
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

theorem recurrent_invariant_measure_ratio_estimator (S : SourceMarkovProcess Ω E)
    (ir : ∀ u v,sourceKernelLeads S.transition u v)
    (recurs : ∀ y,sourceStateRecurrent S.transition S.transition_row_sum y)
    (x : E) :
    let ν := returnOccupationMeasure S.transition S.transition_row_sum x
    chapterInvariantMeasure S.transition ν ∧ ν {x}=1 ∧
    ∀ μ : Measure E, chapterInvariantMeasure S.transition μ →
      μ {x}≠0 ∧ μ=μ {x} • ν ∧ (∀ y, (μ {y}).toReal/(μ {x}).toReal=(ν {y}).toReal) ∧
      ∀ᵐ ω ∂S.measure, ∀ y,
        Tendsto (fun n => (singletonVisitCount y (S.trajectory ω) n:ℝ)/singletonVisitCount x (S.trajectory ω) n)
          atTop (𝓝 ((μ {y}).toReal/(μ {x}).toReal)) := by
  intro ν
  obtain ⟨inv,atx,uniq⟩ := ergodic_invariant_normalization S.transition S.transition_row_sum x ir recurs
  refine ⟨inv,atx,?_⟩
  intro μ hi
  have sm := uniq μ hi
  have nz : μ {x} ≠ 0 := by
    intro e
    exact hi.1 (by simpa [e] using sm)
  have mr := (ENNReal.toReal_pos (pos_iff_ne_zero.mpr nz).ne' (hi.2.1 x)).ne'
  have eq (y) : (μ {y}).toReal/(μ {x}).toReal=(ν {y}).toReal := by
    have value := congrArg (fun η : Measure E => η {y}) sm
    change μ {y} = μ {x} * ν {y} at value
    rw [value, ENNReal.toReal_mul]
    field_simp
  refine ⟨nz,sm,eq,ae_all_iff.mpr fun y => ?_⟩
  let f (v : E) := ({v} : Set E).indicator (fun _ => (1:ℝ))
  have it (v) : Integrable (f v) ν := (integrable_indicator_iff (measurableSet_singleton v)).mpr
    (integrableOn_const (inv.2.1 v))
  have val (v) : (∫ a, f v a ∂ν) = (ν {v}).toReal := by
    unfold f
    rw [integral_indicator (measurableSet_singleton v)]
    simp [measureReal_def]
  have atx' : ν {x} = 1 := atx
  have ht := (ergodic_signed_ratio S ir recurs ν ⟨inv.2.1,inv.1,inv.2.2⟩ (f y) (f x)
    (it y) (it x) (by rw [val,atx',ENNReal.toReal_one]; norm_num)).2
  filter_upwards [ht] with ω h
  have lim := h.2
  simp only [val,atx',ENNReal.toReal_one,div_one] at lim
  rw [eq]
  have counts (v : E) (n : ℕ) : (∑ j ∈ Finset.range n, f v (S.trajectory ω j)) = (singletonVisitCount v (S.trajectory ω) n:ℝ) := by
    simp only [f,indicator_apply,mem_singleton_iff,singletonVisitCount,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  simpa only [counts] using lim

end ProSto.Markov
