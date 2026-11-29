import Mathlib

/-! Finite real-pair measures are determined by upper/lower rectangles.
This is the measure uniqueness step for the source reflection joint density. -/
open MeasureTheory Set
namespace ProSto.Brownian

lemma realPair_snd_restrict_apply (μ : Measure (ℝ × ℝ))
    (A D : Set ℝ) (hD : MeasurableSet D) :
    ((μ.restrict (A ×ˢ univ)).map Prod.snd) D = μ (A ×ˢ D) := by
  rw [Measure.map_apply measurable_snd hD, Measure.restrict_apply (hD.preimage measurable_snd)]
  congr 1
  ext p
  simp only [mem_inter_iff, mem_preimage, mem_prod, mem_univ, and_true]
  exact and_comm

lemma realPair_fst_restrict_apply (μ : Measure (ℝ × ℝ))
    (A D : Set ℝ) (hA : MeasurableSet A) :
    ((μ.restrict (univ ×ˢ D)).map Prod.fst) A = μ (A ×ˢ D) := by
  rw [Measure.map_apply measurable_fst hA, Measure.restrict_apply (hA.preimage measurable_fst)]
  congr 1
  ext p
  simp only [mem_inter_iff, mem_preimage, mem_prod, mem_univ, true_and]

/-- This generic uniqueness theorem uses no density or Brownian contract. -/
theorem realPair_measure_ext_upper_lower (μ ν : Measure (ℝ × ℝ))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a b : ℝ, μ (Ici a ×ˢ Iic b) = ν (Ici a ×ˢ Iic b)) : μ = ν := by
  have hsnd (a : ℝ) : (μ.restrict (Ici a ×ˢ univ)).map Prod.snd =
      (ν.restrict (Ici a ×ˢ univ)).map Prod.snd := by
    apply Measure.ext_of_Iic
    intro b
    rw [realPair_snd_restrict_apply μ _ _ measurableSet_Iic,
      realPair_snd_restrict_apply ν _ _ measurableSet_Iic]
    exact h a b
  have hrect (a : ℝ) (D : Set ℝ) (hD : MeasurableSet D) :
      μ (Ici a ×ˢ D) = ν (Ici a ×ˢ D) := by
    have hh := congrArg (fun σ : Measure ℝ => σ D) (hsnd a)
    rwa [realPair_snd_restrict_apply μ _ _ hD,
      realPair_snd_restrict_apply ν _ _ hD] at hh
  have hfst (D : Set ℝ) (hD : MeasurableSet D) : (μ.restrict (univ ×ˢ D)).map Prod.fst =
      (ν.restrict (univ ×ˢ D)).map Prod.fst := by
    apply Measure.ext_of_Ici
    intro a
    rw [realPair_fst_restrict_apply μ _ _ measurableSet_Ici,
      realPair_fst_restrict_apply ν _ _ measurableSet_Ici]
    exact hrect a D hD
  apply Measure.ext_prod
  intro A D hA hD
  have hh := congrArg (fun σ : Measure ℝ => σ A) (hfst D hD)
  rwa [realPair_fst_restrict_apply μ _ _ hA,
    realPair_fst_restrict_apply ν _ _ hA] at hh
lemma realPair_upper_lower_split (μ : Measure (ℝ × ℝ))
    (hsupport : ∀ᵐ p ∂μ, p.2 ≤ p.1) (a b : ℝ) (hab : a ≤ b) :
    μ (Ici a ×ˢ Iic b) = μ (Ici a ×ˢ Iic a) + μ (univ ×ˢ Ioc a b) := by
  have he : (Ici a ×ˢ Iic b) =ᵐ[μ] (Ici a ×ˢ Iic a) ∪ (univ ×ˢ Ioc a b) := by
    filter_upwards [hsupport] with p hp
    apply propext
    simp only [mem_prod, mem_Ici, mem_Iic, mem_union, mem_univ, mem_Ioc, true_and]
    constructor
    · rintro ⟨hx, hy⟩
      by_cases hya : p.2 ≤ a
      · exact Or.inl ⟨hx,hya⟩
      · exact Or.inr ⟨lt_of_not_ge hya,hy⟩
    · rintro (h | h)
      · exact ⟨h.1,h.2.trans hab⟩
      · exact ⟨h.1.le.trans hp,h.2⟩
  rw [measure_congr he, measure_union]
  · apply disjoint_left.mpr
    intro p hp hq
    exact (not_lt_of_ge hp.2) hq.2.1
  · exact MeasurableSet.univ.prod measurableSet_Ioc

/-- On the triangular support of (supremum, endpoint), the reflection
rectangles with b≤a and the endpoint marginal determine the entire law. -/
theorem realPair_measure_ext_triangular (μ ν : Measure (ℝ × ℝ))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ p ∂μ, 0 ≤ p.1 ∧ p.2 ≤ p.1)
    (hν : ∀ᵐ p ∂ν, 0 ≤ p.1 ∧ p.2 ≤ p.1)
    (hmarg : ∀ D : Set ℝ, MeasurableSet D → μ (univ ×ˢ D) = ν (univ ×ˢ D))
    (hsmall : ∀ a b : ℝ, 0 ≤ a → b ≤ a → μ (Ici a ×ˢ Iic b) = ν (Ici a ×ˢ Iic b)) :
    μ = ν := by
  apply realPair_measure_ext_upper_lower
  intro a b
  by_cases ha : 0 ≤ a
  · by_cases hb : b ≤ a
    · exact hsmall a b ha hb
    · rw [realPair_upper_lower_split μ (hμ.mono fun p hp => hp.2) a b (le_of_not_ge hb),
        realPair_upper_lower_split ν (hν.mono fun p hp => hp.2) a b (le_of_not_ge hb),
        hsmall a a ha le_rfl, hmarg (Ioc a b) measurableSet_Ioc]
  · have hsplit (σ : Measure (ℝ × ℝ)) (hs : ∀ᵐ p ∂σ, 0 ≤ p.1) :
        σ (Ici a ×ˢ Iic b) = σ (univ ×ˢ Iic b) := by
      apply measure_congr
      filter_upwards [hs] with p hp
      have hh : a ≤ p.1 := (le_of_not_ge ha).trans hp
      simp only [mem_prod, mem_Ici, mem_Iic, mem_univ, true_and, hh]
    rw [hsplit μ (hμ.mono fun p hp => hp.1), hsplit ν (hν.mono fun p hp => hp.1)]
    exact hmarg (Iic b) measurableSet_Iic

end ProSto.Brownian
