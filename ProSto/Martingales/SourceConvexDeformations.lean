import ProSto.Martingales.AbsoluteValueSubmartingale
import ProSto.Martingales.PositivePartSubmartingale
import ProSto.Martingales.SquareSubmartingale

/-! Conditional Jensen and the convex deformations in the French lemma `marcvx`. -/

open MeasureTheory

namespace ProSto.Martingales

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
  (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)

/-- The common standing hypotheses give both transform conclusions. -/
theorem source_convex_deformations (φ : ℝ → ℝ) (hφ : ConvexOn ℝ Set.univ φ)
    (hint : ∀ n, Integrable (fun ω => φ (X n ω)) P) :
    (Martingale X ℱ P → Submartingale (fun n ω => φ (X n ω)) ℱ P) ∧
    (Submartingale X ℱ P → Monotone φ → Submartingale (fun n ω => φ (X n ω)) ℱ P) :=
  ⟨fun h => convex_transform_of_martingale P ℱ X φ h hφ hint,
   fun h hm => convex_increasing_transform_of_submartingale P ℱ X φ h hφ hm hint⟩

theorem source_convex_deformation_examples :
    (Martingale X ℱ P → Submartingale (fun n ω => |X n ω|) ℱ P) ∧
    (Martingale X ℱ P → (∀ n, MemLp (X n) 2 P) →
      Submartingale (fun n ω => (X n ω)^2) ℱ P) ∧
    (Submartingale X ℱ P → Submartingale (fun n ω => max (X n ω) 0) ℱ P) := by
  refine ⟨fun h => abs_of_martingale_is_submartingale P ℱ X h (fun n => (h.integrable n).abs),
    square_of_martingale_is_submartingale P ℱ X, ?_⟩
  intro h
  exact positivePart_of_submartingale_is_submartingale P ℱ X h
    (fun n => (h.integrable n).pos_part)

omit [IsProbabilityMeasure P] in
theorem source_negation_exchanges_sub_super :
    (Submartingale X ℱ P ↔ Supermartingale (-X) ℱ P) ∧
    (Supermartingale X ℱ P ↔ Submartingale (-X) ℱ P) :=
  ⟨⟨fun h => h.neg, fun h => by simpa using h.neg⟩,
   ⟨fun h => h.neg, fun h => by simpa using h.neg⟩⟩

/-- The conditional Jensen inequality used in both proofs holds for every integrable
coordinate, even when no martingale property has been assumed. -/
theorem source_conditional_jensen (φ : ℝ → ℝ) (hφ : ConvexOn ℝ Set.univ φ)
    (i j : ℕ) (hX : Integrable (X j) P) (hint : Integrable (fun ω => φ (X j ω)) P) :
    ∀ᵐ ω ∂P, φ (P[X j | ℱ i] ω) ≤ P[fun ω => φ (X j ω) | ℱ i] ω :=
  hφ.map_condExp_le_univ (ℱ.le i)
    (continuousOn_univ.mp (hφ.continuousOn isOpen_univ)).lowerSemicontinuous hX hint

end ProSto.Martingales
