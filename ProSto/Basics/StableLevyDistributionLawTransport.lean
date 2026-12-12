import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! Exact law transport for varying original spaces and trajectory-valued
random variables. Every equality is a genuine map measure equality;
measurability of the replacement maps remains explicit. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section
namespace ProSto.Basics

theorem stableLevy_distribution_transport_laws {Ω Ξ A B E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace A] [MeasurableSpace B]
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (P : ℕ → Measure Ω) (Q : Measure Ξ) (R : ℕ → Measure A) (S : Measure B)
    [∀ n,IsProbabilityMeasure (P n)] [IsProbabilityMeasure Q]
    [∀ n,IsProbabilityMeasure (R n)] [IsProbabilityMeasure S]
    (X : ℕ → Ω → E) (Z : Ξ → E) (Y : ℕ → A → E) (W : B → E)
    (h : TendstoInDistribution X atTop Z P Q)
    (hY : ∀ n,AEMeasurable (Y n) (R n)) (hW : AEMeasurable W S)
    (hpre : ∀ n,(P n).map (X n) = (R n).map (Y n))
    (hlim : Q.map Z = S.map W) :
    TendstoInDistribution Y atTop W R S := by
  constructor
  · exact hY
  · exact hW
  · have he : (fun n => ((R n).map (Y n)).toProbabilityMeasure) =
        fun n => ((P n).map (X n)).toProbabilityMeasure :=
      funext fun n => Subtype.ext (hpre n).symm
    have he' : (S.map W).toProbabilityMeasure = (Q.map Z).toProbabilityMeasure :=
      Subtype.ext hlim.symm
    rw [he, he']
    exact h.tendsto

end ProSto.Basics
