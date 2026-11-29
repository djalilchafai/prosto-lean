import ProSto.Brownian.WienerSourcePathSpace

/-! A measurable function on path space which depends on finitely many
times factors through those evaluations by a measurable finite-space test. -/
open MeasureTheory Set
open scoped NNReal
noncomputable section
namespace ProSto.Brownian

private def basisWeight {S : Finset ℝ≥0} (i : S) (t : ℝ≥0) : ℝ :=
  ∏ j ∈ S.erase i.val, ((t : ℝ) - j) / ((i.val : ℝ) - j)

private lemma basisWeight_cardinal {S : Finset ℝ≥0} (i k : S) :
    basisWeight i k.val = if i = k then 1 else 0 := by
  classical
  by_cases h : i = k
  · subst k
    simp only [basisWeight, ite_true]
    apply Finset.prod_eq_one
    intro j hj
    exact div_self (sub_ne_zero.mpr (by exact_mod_cast (Finset.mem_erase.mp hj).1.symm))
  · simp only [basisWeight, ite_eq_right h]
    apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨fun he => h (Subtype.ext he.symm), k.property⟩)
    simp

private def interpolate {d : ℕ} (S : Finset ℝ≥0) (x : S → Fin d → ℝ) : SourceWienerPath d :=
  ⟨fun t => ∑ i : S, basisWeight i t • x i, by
    unfold basisWeight
    fun_prop⟩

private lemma interpolate_eval {d : ℕ} {S : Finset ℝ≥0} (x : S → Fin d → ℝ) (k : S) :
    interpolate S x k = x k := by
  classical
  change (∑ i : S, basisWeight i k • x i) = x k
  simp [basisWeight_cardinal, ite_smul]

private lemma measurable_interpolate {d : ℕ} (S : Finset ℝ≥0) :
    Measurable (interpolate (d := d) S) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  change Measurable (fun x : S → Fin d → ℝ => ∑ i : S, basisWeight i t • x i)
  fun_prop

/-- A boundedness assumption is unnecessary in the definition.  Both the
finite-coordinate test and the original path function are measurable. -/
theorem source_wiener_cylindrical_function_iff {d : ℕ} (Φ : SourceWienerPath d → ℝ)
    (S : Finset ℝ≥0) :
    (Measurable Φ ∧ ∀ w v : SourceWienerPath d, (∀ t ∈ S, w t = v t) → Φ w = Φ v) ↔
    ∃ φ : (S → Fin d → ℝ) → ℝ, Measurable φ ∧ ∀ w, Φ w = φ (fun i => w i.val) := by
  constructor
  · rintro ⟨hm, hd⟩
    refine ⟨Φ ∘ interpolate S, hm.comp (measurable_interpolate S), ?_⟩
    intro w
    apply hd
    intro t ht
    exact (interpolate_eval (fun i : S => w i.val) ⟨t, ht⟩).symm
  · rintro ⟨φ, hm, he⟩
    have hme : Measurable (fun (w : SourceWienerPath d) (i : S) => w i.val) :=
      Measurable.of_eval fun i => sourceWienerEvaluation_measurable d i.val
    refine ⟨(funext he) ▸ (hm.comp hme), ?_⟩
    intro w v h
    rw [he w, he v]
    exact congrArg φ (funext fun i => h i.val i.property)

end ProSto.Brownian
