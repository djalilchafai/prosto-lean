import ProSto.Conditioning.SourceConditionalNoiseFunctionalIndicatorClass

/-! The real bounded functional monotone-class theorem used in the archived
route583–587. Structural hypotheses are proved sufficient here; applications
must derive them for their actual class and do not receive the desired
conditional identity as a source input. -/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace ProSto.Conditioning

 theorem sourceNoiseFunctional_all_indicators
    {α : Type*} [mα : MeasurableSpace α] (S : Set (Set α))
    (hgen : mα=MeasurableSpace.generateFrom S) (hpi : IsPiSystem S)
    (L : (α → ℝ) → Prop) (hconst : ∀ c : ℝ, L (fun _ => c))
    (hadd : ∀ f g, L f → L g → L (fun x => f x+g x))
    (hsmul : ∀ (c : ℝ) f, L f → L (fun x => c*f x))
    (hlim : ∀ (f : ℕ → α → ℝ) (g : α → ℝ) (C : ℝ),
      (∀ n, Measurable (f n)) → Measurable g → Monotone f →
      (∀ n x, ‖f n x‖ ≤ C) → (∀ n, L (f n)) →
      (∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) → L g)
    (hbasic : ∀ A ∈ S, L (A.indicator (fun _ => (1:ℝ)))) :
    ∀ A, MeasurableSet A → L (A.indicator (fun _ => (1:ℝ))) := by
  apply @MeasurableSpace.induction_on_inter α mα
    (fun A _ => L (A.indicator (fun _ => (1:ℝ)))) S hgen hpi
  · simpa using hconst 0
  · exact hbasic
  · intro A hA hL
    have he : Aᶜ.indicator (fun _ => (1:ℝ))=
        fun x => 1+(-1)*(A.indicator (fun _ => (1:ℝ)) x) := by
      funext x
      by_cases hx : x ∈ A <;> simp [Set.indicator,hx]
    rw [he]
    exact hadd _ _ (hconst 1) (hsmul (-1) _ hL)
  · intro A hd hm hL
    exact sourceNoiseFunctional_disjoint_union L hconst hadd hlim A hm hd hL

 theorem sourceNoiseFunctional_bounded_monotone_class
    {α : Type*} [mα : MeasurableSpace α] (S : Set (Set α))
    (hgen : mα=MeasurableSpace.generateFrom S) (hpi : IsPiSystem S)
    (L : (α → ℝ) → Prop) (hconst : ∀ c : ℝ, L (fun _ => c))
    (hadd : ∀ f g, L f → L g → L (fun x => f x+g x))
    (hsmul : ∀ (c : ℝ) f, L f → L (fun x => c*f x))
    (hlim : ∀ (f : ℕ → α → ℝ) (g : α → ℝ) (C : ℝ),
      (∀ n, Measurable (f n)) → Measurable g → Monotone f →
      (∀ n x, ‖f n x‖ ≤ C) → (∀ n, L (f n)) →
      (∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) → L g)
    (hbasic : ∀ A ∈ S, L (A.indicator (fun _ => (1:ℝ))))
    (f : α → ℝ) (hf : Measurable f) (C : ℝ) (hb : ∀ x, ‖f x‖ ≤ C) : L f := by
  have hI := sourceNoiseFunctional_all_indicators S hgen hpi L hconst hadd hsmul hlim hbasic
  have hs (F : SimpleFunc α ℝ) : L (F : α → ℝ) := by
    refine @SimpleFunc.induction α ℝ mα inferInstance (fun F => L (F : α → ℝ)) ?_ ?_ F
    · intro c A hA
      change L (A.indicator (fun _ => c))
      have he : A.indicator (fun _ => c)=fun x => c*A.indicator (fun _ => (1:ℝ)) x := by
        funext x
        by_cases hx : x ∈ A <;> simp [Set.indicator,hx]
      rw [he]
      exact hsmul c _ (hI A hA)
    · intro u v hd hu hv
      change L (fun x => u x+v x)
      exact hadd _ _ hu hv
  apply hlim (fun n => sourceNoiseFunctionalSimple f C n) f (max C 0)
  · intro n
    exact (sourceNoiseFunctionalSimple f C n).measurable
  · exact hf
  · intro i j hij x
    exact sourceNoiseFunctionalSimple_monotone f C x hij
  · exact sourceNoiseFunctionalSimple_bound f hf C hb
  · exact fun n => hs (sourceNoiseFunctionalSimple f C n)
  · exact sourceNoiseFunctionalSimple_tendsto f hf C hb

end ProSto.Conditioning
