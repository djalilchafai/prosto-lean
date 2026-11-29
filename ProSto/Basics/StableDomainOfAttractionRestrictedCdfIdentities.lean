import ProSto.Basics.StableDomainOfAttractionRestrictedJumpLaw

/-! Exact CDF identities for finite measures restricted away from zero.
The lower branch keeps the boundary atom explicitly. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
noncomputable section
namespace ProSto.Basics

theorem stableDomain_restricted_cdf_lower (ν : Measure ℝ) [IsFiniteMeasure ν]
    (ε x : ℝ) (hx : x < -ε) :
    (ν.restrict {y : ℝ | ε < |y|}).real (Iic x) = ν.real (Iio x)+ν.real {x} := by
  have he : Iic x ∩ {y : ℝ | ε < |y|} = Iic x := by
    apply inter_eq_left.mpr
    intro y hy
    change y ≤ x at hy
    change ε < |y|
    exact lt_of_lt_of_le (by linarith : ε < -y) (neg_le_abs y)
  rw [measureReal_restrict_apply measurableSet_Iic,he,← Iio_union_right,
    measureReal_union (by simp) (measurableSet_singleton x)]

theorem stableDomain_restricted_cdf_middle (ν : Measure ℝ) [IsFiniteMeasure ν]
    (ε x : ℝ) (hx0 : -ε ≤ x) (hx1 : x ≤ ε) :
    (ν.restrict {y : ℝ | ε < |y|}).real (Iic x) = ν.real (Iio (-ε)) := by
  have he : Iic x ∩ {y : ℝ | ε < |y|} = Iio (-ε) := by
    ext y
    change (y ≤ x ∧ ε < |y|) ↔ y < -ε
    constructor
    · rintro ⟨hy,habs⟩
      rcases lt_abs.mp habs with h | h
      · linarith
      · linarith
    · intro hy
      refine ⟨by linarith,?_⟩
      exact lt_of_lt_of_le (by linarith : ε < -y) (neg_le_abs y)
  rw [measureReal_restrict_apply measurableSet_Iic,he]

theorem stableDomain_restricted_cdf_upper (ν : Measure ℝ) [IsFiniteMeasure ν]
    (ε x : ℝ) (hε : 0 < ε) (hx : ε < x) :
    (ν.restrict {y : ℝ | ε < |y|}).real (Iic x) =
      ν.real (Iio (-ε))+ν.real (Ioi ε)-ν.real (Ioi x) := by
  have he : Iic x ∩ {y : ℝ | ε < |y|} = Iio (-ε) ∪ Ioc ε x := by
    ext y
    change (y ≤ x ∧ ε < |y|) ↔ (y < -ε ∨ (ε < y ∧ y ≤ x))
    constructor
    · rintro ⟨hy,habs⟩
      rcases lt_abs.mp habs with h | h
      · exact Or.inr ⟨h,hy⟩
      · exact Or.inl (by linarith)
    · rintro (hy | ⟨hy,hyx⟩)
      · exact ⟨by linarith,lt_of_lt_of_le (by linarith : ε < -y) (neg_le_abs y)⟩
      · exact ⟨hyx,hy.trans_le (le_abs_self y)⟩
  have hd : Disjoint (Iio (-ε)) (Ioc ε x) := by
    apply disjoint_left.mpr
    intro y hy hz
    change y < -ε at hy
    linarith [hz.1]
  rw [measureReal_restrict_apply measurableSet_Iic,he,
    measureReal_union hd measurableSet_Ioc,← Ioi_sdiff_Ioi,
    measureReal_sdiff (Ioi_subset_Ioi hx.le) measurableSet_Ioi]
  ring

end ProSto.Basics
