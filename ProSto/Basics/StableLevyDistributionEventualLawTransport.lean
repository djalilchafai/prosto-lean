import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! Eventual exact law transport allows explicit exceptional zero rows
without changing a distributional limit. Replacement maps remain
measurable on every row and the target law equality is exact. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section
namespace ProSto.Basics

theorem stableLevy_distribution_transport_eventual_laws {Ω Ξ A B E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace A] [MeasurableSpace B]
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (P : ℕ → Measure Ω) (Q : Measure Ξ) (R : ℕ → Measure A) (S : Measure B)
    [∀ n,IsProbabilityMeasure (P n)] [IsProbabilityMeasure Q]
    [∀ n,IsProbabilityMeasure (R n)] [IsProbabilityMeasure S]
    (X : ℕ → Ω → E) (Z : Ξ → E) (Y : ℕ → A → E) (W : B → E)
    (h : TendstoInDistribution X atTop Z P Q)
    (hY : ∀ n,AEMeasurable (Y n) (R n)) (hW : AEMeasurable W S)
    (hpre : ∀ᶠ n in atTop,(P n).map (X n) = (R n).map (Y n))
    (hlim : Q.map Z = S.map W) : TendstoInDistribution Y atTop W R S := by
  constructor
  · exact hY
  · exact hW
  · have he' : (⟨Q.map Z,inferInstance⟩ : ProbabilityMeasure E) =
        ⟨S.map W,inferInstance⟩ := Subtype.ext hlim
    rw [← he']
    apply h.tendsto.congr'
    filter_upwards [hpre] with n hn
    exact Subtype.ext hn

end ProSto.Basics
