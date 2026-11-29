import ProSto.Markov.SourceReversibleMeasureTheorem
import ProSto.Markov.KolmogorovFullSourceTheorem

/-! Edge ratios and the construction of a reversible measure with prescribed anchor mass. -/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E] [DecidableEq E]
variable (K : E → E → ℝ≥0∞) (rows : ∀ x, ∑' y, K x y = 1)
variable (irr : SourceCycleIrreducible K) (symm : ∀ x y, 0 < K x y ↔ 0 < K y x)

include rows irr symm in
theorem reversible_edge_ratio_and_cycles (μ : Measure E) (rev : SourceReversibleMeasure K μ) :
    chapterInvariantMeasure K μ ∧ (∀ x, 0 < μ {x}) ∧
    (∀ x y, 0 < K x y → μ.real {x} / μ.real {y} = (K y x).toReal / (K x y).toReal) ∧
    SourceKernelCycleIdentity K ∧ ∀ ν : Measure E, SourceReversibleMeasure K ν →
      ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ⊤ ∧ μ = c • ν := by
  have pos := sourceReversibleWeight_pos K rows irr _ ((sourceReversibleMeasure_iff_weight K μ).mp rev)
  have crit := kolmogorov_full_source_theorem K rows irr symm
  refine ⟨(reversible_incoming_balance K rows μ rev).1, pos, ?_, crit.1.mp ⟨μ,rev⟩,
    fun ν h => crit.2 μ ν rev h⟩
  intro x y hxy
  apply (div_eq_div_iff (ENNReal.toReal_pos (pos y).ne' (rev.1 y)).ne'
    (ENNReal.toReal_pos hxy.ne' (sourceCycleKernel_entry_finite K rows x y)).ne').mpr
  simpa [Measure.real, ENNReal.toReal_mul, mul_comm] using congrArg ENNReal.toReal (rev.2.2 x y)

include rows irr in
omit [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E] in
theorem positive_path_to_anchor (x y : E) :
    ∃ p : SourceCyclePath (sourceCycleRealKernel K) x y, 0 < p.length := by
  have edge : ∃ z, 0 < K x z := by
    by_contra! h
    have hzero := ENNReal.tsum_eq_zero.mpr fun z => le_antisymm (h z) bot_le
    rw [rows] at hzero
    exact one_ne_zero hzero
  obtain ⟨z,hz⟩ := edge
  obtain ⟨n,_,h⟩ := irr.2 z y
  obtain ⟨p⟩ := sourceCyclePath_of_power_positive K rows n z y h
  exact ⟨.cons ((sourceCycleRealKernel_positive_iff K rows x z).mpr hz) p, Nat.zero_lt_succ _⟩

include rows irr symm in
theorem positive_anchor_path_construction (cycles : SourceKernelCycleIdentity K)
    (anchor : E) (mass : ℝ) (positive : 0 < mass) :
    ∃ μ : Measure E, SourceReversibleMeasure K μ ∧ μ.real {anchor} = mass ∧
      (∀ x, ∀ p : SourceCyclePath (sourceCycleRealKernel K) x anchor,
        μ.real {x} = mass * (∏ i : Fin p.length,
          (K (p.vertices i.succ) (p.vertices i.castSucc)).toReal /
          (K (p.vertices i.castSucc) (p.vertices i.succ)).toReal)) ∧
      (∀ x, ∀ p q : SourceCyclePath (sourceCycleRealKernel K) x anchor,
        p.backward / p.forward = q.backward / q.forward) ∧
      ∀ x z, μ {x} * K x z = μ {z} * K z x := by
  let R := sourceCycleRealKernel K
  have symmetric := sourceCycleRealKernel_symmetricSupport K rows symm
  have cocycle := sourcePositiveCycleIdentity_of_kernelCycles K cycles
  have conn (x y : E) : Nonempty (SourceCyclePath R x y) :=
    ⟨(positive_path_to_anchor K rows irr x y).choose⟩
  let m (x : E) := mass * sourceCyclePotential conn anchor x
  have mpos (x : E) : 0 < m x := mul_pos positive (sourceCyclePotential_pos symmetric conn anchor x)
  have balance (x z : E) : m x * R x z = m z * R z x := by
    have h := sourceCyclePotential_detailedBalance (R := R) (fun _ _ => ENNReal.toReal_nonneg)
      symmetric cocycle conn anchor x z
    change (mass * sourceCyclePotential conn anchor x) * R x z = (mass * sourceCyclePotential conn anchor z) * R z x
    rw [mul_assoc, h, mul_assoc]
  let μ := sourceReversibleWeightMeasure fun x => ENNReal.ofReal (m x)
  have mw (x) : μ {x} = ENNReal.ofReal (m x) := sourceReversibleWeightMeasure_singleton _ _
  have mr (x) : μ.real {x} = m x := by simp [Measure.real, mw, (mpos x).le]
  have rK (x z) : ENNReal.ofReal (R x z) = K x z :=
    ENNReal.ofReal_toReal (sourceCycleKernel_entry_finite K rows x z)
  have eq (x z : E) : μ {x} * K x z = μ {z} * K z x := by
    simpa only [mw, ENNReal.ofReal_mul (mpos x).le, ENNReal.ofReal_mul (mpos z).le, rK] using
      congrArg ENNReal.ofReal (balance x z)
  have ma : m anchor = mass := by
    simp [m,sourceCyclePotential_eq_path_ratio symmetric cocycle conn anchor anchor (.nil anchor),
      SourceCyclePath.forward, SourceCyclePath.backward]
  refine ⟨μ, ⟨fun x => mw x ▸ ENNReal.ofReal_ne_top, ?_,eq⟩,(mr anchor).trans ma,?_,?_,eq⟩
  · intro h
    have hpos : 0 < μ {anchor} := (mw anchor).symm ▸ ENNReal.ofReal_pos.mpr (mpos anchor)
    simp [h] at hpos
  · intro x p
    rw [mr, Finset.prod_div_distrib]
    change m x = mass * ((∏ i : Fin p.length, R (p.vertices i.succ) (p.vertices i.castSucc)) /
      (∏ i : Fin p.length, R (p.vertices i.castSucc) (p.vertices i.succ)))
    rw [← p.backward_eq_vertex_product, ← p.forward_eq_vertex_product, ← mul_div_assoc]
    apply (eq_div_iff p.forward_pos.ne').mpr
    simpa only [ma] using sourceRealDetailedBalance_path m balance p
  · intro x p q
    have h := congrArg (fun z : ℝ => z⁻¹) (sourceCyclePath_ratio_independent symmetric cocycle p q)
    simpa only [inv_div] using h

end ProSto.Markov
