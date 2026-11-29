import ProSto.Markov.KolmogorovFullSourceTheorem

/-! The Boltzmann–Gibbs probability on the original countable configuration space. -/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [Nonempty E]

def gibbsPartitionSum (V : E → ℝ) : ℝ := ∑' x, Real.exp (-V x)

def gibbsMeasure (V : E → ℝ) : Measure E := sourceReversibleWeightMeasure
  (fun x => ENNReal.ofReal (Real.exp (-V x) / gibbsPartitionSum V))

theorem gibbs_probability_and_atoms (V : E → ℝ) (finite : Summable (fun x => Real.exp (-V x))) :
    0 < gibbsPartitionSum V ∧ IsProbabilityMeasure (gibbsMeasure V) ∧
      ∀ x, (gibbsMeasure V).real {x} = Real.exp (-V x) / gibbsPartitionSum V ∧
        0 < (gibbsMeasure V).real {x} := by
  let z := gibbsPartitionSum V
  have pos : 0 < z := finite.tsum_pos (fun _ => (Real.exp_pos _).le)
    (Classical.choice ‹Nonempty E›) (Real.exp_pos _)
  have qpos (x) : 0 < Real.exp (-V x) / z := div_pos (Real.exp_pos _) pos
  have hsum : HasSum (fun x => Real.exp (-V x) / z) 1 := by
    have h : HasSum (fun x => Real.exp (-V x) / z) (z / z) := finite.hasSum.div_const z
    simpa only [div_self pos.ne'] using h
  refine ⟨pos, ⟨?_⟩,fun x => ?_⟩
  · change Measure.sum _ Set.univ = 1
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one]
    change (∑' x, ENNReal.ofReal (Real.exp (-V x) / z)) = 1
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => (qpos x).le) hsum.summable,hsum.tsum_eq,ENNReal.ofReal_one]
  · have eq : (gibbsMeasure V).real {x} = Real.exp (-V x) / z := by
      rw [Measure.real, gibbsMeasure, sourceReversibleWeightMeasure_singleton]
      exact ENNReal.toReal_ofReal (qpos x).le
    exact ⟨eq,eq ▸ qpos x⟩

theorem gibbs_energy_order_and_ratio (V : E → ℝ) (finite : Summable (fun x => Real.exp (-V x)))
    (x y : E) :
    ((gibbsMeasure V).real {x} ≤ (gibbsMeasure V).real {y} ↔ V y ≤ V x) ∧
    ((gibbsMeasure V).real {x} < (gibbsMeasure V).real {y} ↔ V y < V x) ∧
    (gibbsMeasure V).real {x} / (gibbsMeasure V).real {y} = Real.exp (V y - V x) := by
  obtain ⟨pos,_,atoms⟩ := gibbs_probability_and_atoms V finite
  rw [(atoms x).1,(atoms y).1]
  refine ⟨(div_le_div_iff_of_pos_right pos).trans (Real.exp_le_exp.trans neg_le_neg_iff),
    (div_lt_div_iff_of_pos_right pos).trans (Real.exp_lt_exp.trans neg_lt_neg_iff),?_⟩
  rw [show V y - V x = -V x - -V y by ring,Real.exp_sub]
  field_simp [pos.ne']

theorem constant_energy_uniform_gibbs [Fintype E] (c : ℝ) (x : E) :
    (gibbsMeasure (fun _ : E => c)).real {x} = (Fintype.card E : ℝ)⁻¹ := by
  rw [((gibbs_probability_and_atoms (fun _ : E => c) (hasSum_fintype _).summable).2.2 x).1]
  simp only [gibbsPartitionSum,tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  field_simp [Real.exp_ne_zero]

end ProSto.Markov
