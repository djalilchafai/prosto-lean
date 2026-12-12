import ProSto.Markov.ReversibilitySourceL2Pairing

/-! Source `revfonc`, the converse functional implication: test the
actual complex pairings with singleton indicators. Singleton finiteness
is precisely the chapter's convention on measures, not finite total mass. -/
open MeasureTheory
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

def sourceComplexAtom (x : E) : E → ℂ := Set.indicator {x} (fun _ => 1)

theorem sourceComplexAtom_memLp (μ : Measure E) (x : E) (hx : μ {x} ≠ ∞) :
    MemLp (sourceComplexAtom x) 2 μ :=
  memLp_indicator_const 2 (measurableSet_singleton x).nullMeasurableSet 1 (Or.inr hx)

theorem sourceComplexKernelAverage_atom (K : E → E → ℝ≥0∞) (x y : E) :
    sourceComplexKernelAverage K (sourceComplexAtom x) y = ((K y x).toReal : ℂ) := by
  unfold sourceComplexKernelAverage sourceComplexAtom
  rw [integral_indicator_const _ (measurableSet_singleton x)]
  simp [Measure.real, sourceKernelRowMeasure_singleton]

theorem sourceComplexL2Pairing_right_atom (μ : Measure E) (f : E → ℂ) (y : E) :
    sourceComplexL2Pairing μ f (sourceComplexAtom y) = μ.real {y} • f y := by
  classical
  unfold sourceComplexL2Pairing
  have he : (fun x => f x * star (sourceComplexAtom y x)) = Set.indicator {y} f := by
    funext x
    by_cases hx : x=y <;> simp [sourceComplexAtom, hx]
  rw [he, integral_indicator (measurableSet_singleton y), integral_singleton]

theorem sourceComplexL2Pairing_left_atom (μ : Measure E) (g : E → ℂ) (x : E) :
    sourceComplexL2Pairing μ (sourceComplexAtom x) g = μ.real {x} • star (g x) := by
  classical
  unfold sourceComplexL2Pairing
  have he : (fun y => sourceComplexAtom x y * star (g y)) =
      Set.indicator {x} (fun y => star (g y)) := by
    funext y
    by_cases hy : y=x <;> simp [sourceComplexAtom, hy]
  rw [he, integral_indicator (measurableSet_singleton x), integral_singleton]

theorem sourceDetailedBalance_of_l2_pairing (μ : Measure E) (hμ : ∀ x, μ {x} ≠ ∞)
    (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1)
    (hp : ∀ f g : E → ℂ, MemLp f 2 μ → MemLp g 2 μ →
      sourceComplexL2Pairing μ (sourceComplexKernelAverage K f) g =
        sourceComplexL2Pairing μ f (sourceComplexKernelAverage K g)) :
    SourceDetailedBalance (fun x => μ {x}) K := by
  intro x y
  have h := hp (sourceComplexAtom x) (sourceComplexAtom y)
    (sourceComplexAtom_memLp μ x (hμ x)) (sourceComplexAtom_memLp μ y (hμ y))
  rw [sourceComplexL2Pairing_right_atom, sourceComplexL2Pairing_left_atom,
    sourceComplexKernelAverage_atom, sourceComplexKernelAverage_atom] at h
  have he : (μ {y}).toReal * (K y x).toReal = (μ {x}).toReal * (K x y).toReal := by
    simpa [Measure.real, Complex.real_smul] using congrArg Complex.re h
  have hk (u v : E) : K u v ≠ ∞ := by
    apply ne_top_of_le_ne_top (by simp : (1 : ℝ≥0∞) ≠ ∞)
    exact (ENNReal.le_tsum v).trans (hK u).le
  apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top (hμ x) (hk x y))
    (ENNReal.mul_ne_top (hμ y) (hk y x))).mp
  simpa only [ENNReal.toReal_mul] using he.symm

end ProSto.Markov
