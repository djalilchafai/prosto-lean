import ProSto.Basics.SourceVectorCharacteristicProjections
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-! Selected characteristic-function properties in ch-rappels.tex lines
413–443. -/
open MeasureTheory ProbabilityTheory Filter Set InnerProductSpace
open scoped RealInnerProductSpace
noncomputable section
namespace ProSto.Basics
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- The two source integrals use the same pushforward law and the Fourier
convention with positive imaginary exponent. -/
theorem source_characteristic_definition {d : ℕ} (X : Ω → EuclideanSpace ℝ (Fin d))
    (hm : Measurable X) (t : EuclideanSpace ℝ (Fin d)) :
    charFun (P.map X) t =
        ∫ ω, Complex.exp ((inner ℝ t (X ω):ℝ)*Complex.I) ∂P ∧
    charFun (P.map X) t = ∫ y, Complex.exp ((inner ℝ t y:ℝ)*Complex.I) ∂P.map X ∧
    charFun (P.map X) t = VectorFourier.fourierIntegral Real.probChar (P.map X) (innerₗ _) 1 (-t) := by
  refine ⟨?_,?_,charFun_eq_fourierIntegral t⟩
  · rw [charFun_apply,integral_map hm.aemeasurable (by fun_prop)]
    simp only [real_inner_comm (X _) t]
  · rw [charFun_apply]
    simp only [real_inner_comm _ t]

theorem source_characteristic_normalization {d : ℕ} (X : Ω → EuclideanSpace ℝ (Fin d))
    (hm : Measurable X) : Continuous (charFun (P.map X)) ∧
      (∀ t, ‖charFun (P.map X) t‖ ≤ 1) ∧ charFun (P.map X) 0=1 := by
  have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  exact ⟨continuous_charFun, norm_charFun_le_one, by simp⟩

/-- Equality of all one-dimensional projection laws, characteristic-function
equality, and equality of the original vector laws are equivalent. -/
theorem source_cramer_wold_law {Ω' : Type*} [MeasurableSpace Ω'] (Q : Measure Ω')
    [IsProbabilityMeasure Q] {d : ℕ} (X : Ω → EuclideanSpace ℝ (Fin d))
    (Y : Ω' → EuclideanSpace ℝ (Fin d)) (hm : Measurable X) (hy : Measurable Y) :
    (P.map X = Q.map Y ↔ charFun (P.map X) = charFun (Q.map Y)) ∧
      (P.map X = Q.map Y ↔ ∀ t : EuclideanSpace ℝ (Fin d),
        P.map (fun ω => inner ℝ t (X ω)) = Q.map (fun ω => inner ℝ t (Y ω))) := by
  have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (Q.map Y) := (Measure.isProbabilityMeasure_map_iff hy.aemeasurable).mpr inferInstance
  refine ⟨⟨congrArg charFun,Measure.ext_of_charFun⟩,?_,?_⟩
  · intro h t
    let g := fun z : EuclideanSpace ℝ (Fin d) => inner ℝ t z
    have mg : Measurable g := by dsimp [g]; fun_prop
    exact (Measure.map_map mg hm).symm.trans ((congrArg (Measure.map g) h).trans (Measure.map_map mg hy))
  · intro h
    apply Measure.ext_of_charFun
    funext t
    rw [charFun_map_eq_charFun_map_inner_one hm.aemeasurable t,charFun_map_eq_charFun_map_inner_one hy.aemeasurable t]
    have eX : (fun ω => inner ℝ (X ω) t) = (fun ω => inner ℝ t (X ω)) := funext fun ω => real_inner_comm _ _
    have eY : (fun ω => inner ℝ (Y ω) t) = (fun ω => inner ℝ t (Y ω)) := funext fun ω => real_inner_comm _ _
    rw [eX,eY,h t]

omit [IsProbabilityMeasure P] in
/-- Independent finite sums multiply the true characteristic functions.
Identical laws reduce the product to the displayed nth power. -/
theorem source_independent_sum_characteristic {d n : ℕ} (X : Fin n → Ω → EuclideanSpace ℝ (Fin d))
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P) :
    (∀ t, charFun (P.map (fun ω => ∑ i, X i ω)) t = ∏ i, charFun (P.map (X i)) t) ∧
    ∀ μ : Measure (EuclideanSpace ℝ (Fin d)), (∀ i, P.map (X i)=μ) →
      ∀ t, charFun (P.map (fun ω => ∑ i, X i ω)) t = charFun μ t ^ n := by
  have he := hi.charFun_map_fun_sum_eq_prod (fun i => (hm i).aemeasurable)
  have prod (t) := congrFun he t
  simp only [Finset.prod_apply] at prod
  exact ⟨prod,fun μ h t => by simp [prod t,h]⟩

/-- A finite absolute nth moment gives C^n regularity; at zero every
derivative through order n is the corresponding moment of X times i^k. -/
theorem source_characteristic_moment_derivatives (X : Ω → ℝ) (hm : Measurable X)
    (n : ℕ) (hn : MemLp X n P) :
    ContDiff ℝ n (charFun (P.map X)) ∧ ∀ k≤n, iteratedDeriv k (charFun (P.map X)) 0 =
      Complex.I^k * (∫ ω, X ω^k ∂P : ℝ) := by
  have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have h (k : ℕ) (hk : k≤n) : MemLp id k (P.map X) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hm.aemeasurable).mpr
      (hn.mono_exponent (by exact_mod_cast hk))
  refine ⟨contDiff_charFun (h n le_rfl),fun k hk => ?_⟩
  rw [iteratedDeriv_charFun_zero (h k hk),integral_map hm.aemeasurable (by fun_prop)]

end ProSto.Basics
