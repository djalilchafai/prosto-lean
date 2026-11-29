import ProSto.Conditioning.SourceConditionalJensenAffineEnvelope

/-! A derived affine-support normalization for arbitrary finite convex phi.
The normalized remainder is nonnegative and finite pointwise; its expected
value may be infinite. No support or moment contract is supplied. -/
open Set
noncomputable section
namespace ProSto.Conditioning

theorem sourceConvexExtended_support_exists (φ : ℝ → ℝ) (hφ : ConvexOn ℝ univ φ) :
    ∃ p : ℝ × ℝ, ∀ x, p.1*x+p.2 ≤ φ x := by
  obtain ⟨a,b,hl,hs⟩ := sourceJensen_countable_affine_envelope φ hφ
  exact ⟨(a 0,b 0),hl 0⟩

def sourceConvexExtendedSupport (φ : ℝ → ℝ) (hφ : ConvexOn ℝ univ φ) : ℝ × ℝ :=
  Classical.choose (sourceConvexExtended_support_exists φ hφ)

theorem sourceConvexExtended_support_le (φ : ℝ → ℝ) (hφ : ConvexOn ℝ univ φ) (x : ℝ) :
    (sourceConvexExtendedSupport φ hφ).1*x+(sourceConvexExtendedSupport φ hφ).2 ≤ φ x :=
  Classical.choose_spec (sourceConvexExtended_support_exists φ hφ) x

def sourceConvexExtendedRemainder (φ : ℝ → ℝ) (hφ : ConvexOn ℝ univ φ) (x : ℝ) : ℝ :=
  φ x-((sourceConvexExtendedSupport φ hφ).1*x+(sourceConvexExtendedSupport φ hφ).2)

theorem sourceConvexExtended_remainder_nonnegative
    (φ : ℝ → ℝ) (hφ : ConvexOn ℝ univ φ) (x : ℝ) :
    0 ≤ sourceConvexExtendedRemainder φ hφ x :=
  sub_nonneg.mpr (sourceConvexExtended_support_le φ hφ x)

theorem sourceConvexExtended_remainder_convex
    (φ : ℝ → ℝ) (hφ : ConvexOn ℝ univ φ) :
    ConvexOn ℝ univ (sourceConvexExtendedRemainder φ hφ) := by
  refine ⟨convex_univ,?_⟩
  intro x hx y hy a b ha hb hab
  have hv := hφ.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hv ⊢
  unfold sourceConvexExtendedRemainder
  calc
    _ ≤ (a*φ x+b*φ y)-((sourceConvexExtendedSupport φ hφ).1*(a*x+b*y)+
        (sourceConvexExtendedSupport φ hφ).2) := sub_le_sub_right hv _
    _ = _ := by linear_combination (sourceConvexExtendedSupport φ hφ).2*hab

theorem sourceConvexExtended_remainder_continuous
    (φ : ℝ → ℝ) (hφ : ConvexOn ℝ univ φ) :
    Continuous (sourceConvexExtendedRemainder φ hφ) :=
  continuousOn_univ.mp ((sourceConvexExtended_remainder_convex φ hφ).continuousOn isOpen_univ)

end ProSto.Conditioning
