import ProSto.Martingales.ContinuousLocalSourceDefinitions

/-! Actual upward grid rounding of nonnegative physical time. The grid
error, order and finite-grid identities are derived arithmetically. -/
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal ENNReal Topology
namespace ProSto.Martingales
noncomputable section

 def continuousLocal_ceilingGrid (δ x : ℝ≥0) : ℝ≥0 := (Nat.ceil (x/δ) : ℝ≥0)*δ

 theorem continuousLocal_ceilingGrid_lower (δ x : ℝ≥0) (hδ : 0<δ) :
    x ≤ continuousLocal_ceilingGrid δ x := by
  have hh := mul_le_mul_of_nonneg_right (Nat.le_ceil (x/δ)) (show 0≤δ from bot_le)
  simpa only [continuousLocal_ceilingGrid,div_mul_cancel₀ x hδ.ne'] using hh

 theorem continuousLocal_ceilingGrid_upper (δ x : ℝ≥0) (hδ : 0<δ) :
    continuousLocal_ceilingGrid δ x < x+δ := by
  have hh := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (a := x/δ) (show 0≤x/δ from bot_le)) hδ
  simpa only [continuousLocal_ceilingGrid,add_mul,div_mul_cancel₀ x hδ.ne',one_mul] using hh

 theorem continuousLocal_ceilingGrid_le_grid (δ x : ℝ≥0) (hδ : 0<δ) (n : ℕ)
    (hx : x ≤ (n : ℝ≥0)*δ) : continuousLocal_ceilingGrid δ x ≤ (n : ℝ≥0)*δ := by
  have hc : Nat.ceil (x/δ) ≤ n := Nat.ceil_le.mpr ((div_le_iff₀ hδ).mpr hx)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) bot_le

 theorem continuousLocal_ceilingGrid_zero (δ : ℝ≥0) : continuousLocal_ceilingGrid δ 0=0 := by
  simp [continuousLocal_ceilingGrid]

 def continuousLocal_ceilingTime {Ω : Type*} (δ : ℝ≥0) (τ : Ω → WithTop ℝ≥0)
    (ω : Ω) : WithTop ℝ≥0 := WithTop.map (continuousLocal_ceilingGrid δ) (τ ω)

 theorem continuousLocal_ceilingTime_lower {Ω : Type*} (δ : ℝ≥0) (hδ : 0<δ)
    (τ : Ω → WithTop ℝ≥0) (ω : Ω) : τ ω ≤ continuousLocal_ceilingTime δ τ ω := by
  cases hω : τ ω with
  | top => simp [continuousLocal_ceilingTime,hω]
  | coe x =>
    simpa only [continuousLocal_ceilingTime,hω,WithTop.map_coe,WithTop.coe_le_coe] using
      continuousLocal_ceilingGrid_lower δ x hδ

 theorem continuousLocal_ceilingTime_upper {Ω : Type*} (δ : ℝ≥0) (hδ : 0<δ)
    (τ : Ω → WithTop ℝ≥0) (ω : Ω) : continuousLocal_ceilingTime δ τ ω ≤ τ ω+δ := by
  cases hω : τ ω with
  | top =>
    simp only [continuousLocal_ceilingTime,hω,WithTop.map_top]
    exact le_of_eq (by rfl)
  | coe x =>
    simpa only [continuousLocal_ceilingTime,hω,WithTop.map_coe,← WithTop.coe_add,WithTop.coe_le_coe] using
      (continuousLocal_ceilingGrid_upper δ x hδ).le

 theorem continuousLocal_ceilingTime_countable_range {Ω : Type*} (δ : ℝ≥0)
    (τ : Ω → WithTop ℝ≥0) : (range (continuousLocal_ceilingTime δ τ)).Countable := by
  apply ((Set.countable_range (fun n : ℕ => (((n : ℝ≥0)*δ : ℝ≥0) : WithTop ℝ≥0))).union
    (Set.countable_singleton ⊤)).mono
  rintro _ ⟨ω,rfl⟩
  cases hω : τ ω with
  | top => exact Or.inr (by simp [continuousLocal_ceilingTime,hω])
  | coe x =>
    refine Or.inl ⟨Nat.ceil (x/δ),?_⟩
    change (((Nat.ceil (x/δ) : ℝ≥0)*δ : ℝ≥0) : WithTop ℝ≥0)=continuousLocal_ceilingTime δ τ ω
    rw [continuousLocal_ceilingTime,hω,WithTop.map_coe]
    rfl

end
end ProSto.Martingales
