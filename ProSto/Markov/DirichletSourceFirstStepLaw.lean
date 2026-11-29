import ProSto.Markov.AbsorptionSourcePathLaw
import ProSto.Markov.SourceWeakMarkovComplete

/-! Source `dirich` first-step proof: the actual shifted trajectory restricted
to each first-step state has its canonical future law, including zero-mass
states. The IT absorption law and the source law are identified here. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  [MeasurableSingletonClass E] [Countable E]

theorem sourceDirichlet_canonical_eq_IT (K : E → E → ℝ≥0∞)
    (hrow : ∀ x, ∑' y,K x y=1) (x : E) :
    (canonicalSourceLawFrom K hrow x).measure = homogeneousMarkovPathMeasure K hrow x := by
  classical
  have h := sourceMarkovPathLaw_eq_constructCm (absorptionSourcePathLaw K hrow x) x
  have hν : constructCmPointInitialLaw x = (fun z => if z=x then 1 else 0) := by
    classical
    funext z
    simp [constructCmPointInitialLaw,eq_comm]
  simpa [absorptionSourcePathLaw,canonicalSourceLawFrom,canonicalSourceLaw,hν] using h.symm

theorem sourceDirichlet_firstStep_restricted_shift (S : SourceMarkovProcess Ω E) (y : E) :
    (S.measure.restrict {ω | S.trajectory ω 1=y}).map (sourceMarkovTimeShift S 1) =
      S.measure {ω | S.trajectory ω 1=y} •
        homogeneousMarkovPathMeasure S.transition S.transition_row_sum y := by
  let hT := isStoppingTime_const (sourceMarkovProcessFiltration S) 1
  have h := sourceMarkov_unnormalized_stopped_image S (fun _ => ((1 : ℕ) : WithTop ℕ)) hT y
    Set.univ MeasurableSet.univ
  have he : generalPathStoppedAtEndpoint S.trajectory (fun _ => ((1 : ℕ) : WithTop ℕ))
      Set.univ y = {ω | S.trajectory ω 1=y} := by
    ext ω
    simp only [generalPathStoppedAtEndpoint,generalPathFiniteStoppedEndpoint,
      Set.mem_inter_iff,Set.mem_univ,true_and,Set.mem_iUnion,Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i,hi,hx⟩
      have hi' : (1 : ℕ)=i := WithTop.coe_inj.mp hi
      simpa only [← hi'] using hx
    · intro hx
      exact ⟨1,rfl,hx⟩
  rw [he,sourceMarkovStoppedShift_const,sourceDirichlet_canonical_eq_IT] at h
  exact h

/-- Signed bounded path tests decompose along the actual first-step states,
using the derived shifted conditional path law rather than an input interface. -/
theorem sourceDirichlet_firstStep_integral (S : SourceMarkovProcess Ω E)
    (H : (ℕ → E) → ℝ) (hH : Measurable H)
    (C : ℝ) (hb : ∀ ω, ‖H ω‖ ≤ C) :
    (∫ ω, H (sourceMarkovTimeShift S 1 ω) ∂S.measure) =
      ∑' y, (S.measure {ω | S.trajectory ω 1=y}).toReal *
        ∫ ω, H ω ∂homogeneousMarkovPathMeasure S.transition S.transition_row_sum y := by
  let := S.probability
  let A : E → Set Ω := fun y => {ω | S.trajectory ω 1=y}
  have hm (y : E) : MeasurableSet (A y) :=
    (measurableSet_singleton y).preimage (sourceMarkovProcess_coordinate_measurable S 1)
  have hu : (⋃ y,A y)=Set.univ := by ext ω; simp [A]
  have hd : Pairwise (fun x y => Disjoint (A x) (A y)) := by
    intro x y hxy
    apply Set.disjoint_left.mpr
    rintro ω hx hy
    exact hxy (hx.symm.trans hy)
  have hshift : Measurable (sourceMarkovTimeShift S 1) :=
    measurable_pi_iff.mpr (fun n => sourceMarkovProcess_coordinate_measurable S (1+n))
  have hi : Integrable (fun ω => H (sourceMarkovTimeShift S 1 ω)) S.measure :=
    (integrable_const C).mono' (hH.comp hshift).aestronglyMeasurable (ae_of_all _ fun ω => hb _)
  have hsplit := integral_iUnion hm hd (hi.integrableOn (s:=⋃ y,A y))
  rw [hu,Measure.restrict_univ] at hsplit
  rw [hsplit]
  congr 1
  funext y
  rw [← integral_map hshift.aemeasurable hH.aestronglyMeasurable,
    sourceDirichlet_firstStep_restricted_shift,integral_smul_measure]
  rfl

end ProSto.Markov
