import ProSto.Markov.KolmogorovFullSourceTheorem

/-! It suffices to check triangles through one state reachable in one step from every other. -/
open MeasureTheory
open scoped ENNReal
namespace ProSto.Markov

theorem cycle_criterion_iff_anchor_triangles {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] [Countable E] [DecidableEq E] (K : E → E → ℝ≥0∞)
    (rows : ∀ x, ∑' y, K x y = 1) (irr : SourceCycleIrreducible K)
    (symm : ∀ x y, 0 < K x y ↔ 0 < K y x) (o : E) (hub : ∀ x, x ≠ o → 0 < K x o) :
    SourceKernelCycleIdentity K ↔
      ∀ x y, K o x * K x y * K y o = K x o * K y x * K o y := by
  constructor
  · intro cycles x y
    have h := cycles 3 ![o, x, y, o] (by rfl)
    simpa [Fin.prod_univ_succ, mul_assoc] using h
  · intro tri
    let R := sourceCycleRealKernel K
    let m (x : E) := if x = o then (1 : ℝ) else R o x / R x o
    have pos (x) (h : x ≠ o) : 0 < R x o :=
      (sourceCycleRealKernel_positive_iff K rows x o).mpr (hub x h)
    have pos' (x) (h : x ≠ o) : 0 < R o x :=
      (sourceCycleRealKernel_positive_iff K rows o x).mpr ((symm x o).mp (hub x h))
    have weight (x) : 0 < m x := by
      by_cases h : x = o
      · simp [m,h]
      · simpa [m,h] using div_pos (pos' x h) (pos x h)
    have bal (x y) : m x * R x y = m y * R y x := by
      by_cases hx : x = o
      · subst x
        by_cases hy : y = o
        · subst y; rfl
        · simp [m,hy,(pos y hy).ne']
      by_cases hy : y = o
      · subst y
        simp [m,hx,(pos x hx).ne']
      have h : R o x * R x y * R y o = R x o * R y x * R o y := by
        simpa only [R,sourceCycleRealKernel,ENNReal.toReal_mul] using congrArg ENNReal.toReal (tri x y)
      simp [m,hx,hy]
      field_simp [(pos x hx).ne', (pos y hy).ne']
      linarith only [h]
    have toK (x y) : ENNReal.ofReal (R x y) = K x y :=
      ENNReal.ofReal_toReal (sourceCycleKernel_entry_finite K rows x y)
    apply sourceKernelCycles_of_reversibleWeight K rows irr (fun x => ENNReal.ofReal (m x))
    refine ⟨fun _ => ENNReal.ofReal_ne_top, ⟨o, ENNReal.ofReal_pos.mpr (weight o)⟩, ?_⟩
    intro x y
    simpa only [ENNReal.ofReal_mul (weight x).le, ENNReal.ofReal_mul (weight y).le, toK] using
      congrArg ENNReal.ofReal (bal x y)

end ProSto.Markov
