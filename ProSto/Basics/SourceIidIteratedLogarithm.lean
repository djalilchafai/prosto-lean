import ProSto.Basics.IidRealLILOriginalSpace

/-! The iid real law of the iterated logarithm in ch-rappels.tex lines 547–558,
with the printed normalization
`Z_n = √n/(σ√(2 log log n)) ((X_1+⋯+X_n)/n - m)`, uncentred mean `m`,
`σ = √Var(X)>0`, on the original probability space.
Lean indexes the copies from `0`; the finitely many indices where
`log log n ≤ 0` (totalized square root) do not affect the limits. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section
namespace ProSto.Basics

/-- The printed variable `Z_n` of line 558. -/
def sourceLILZ {Ω : Type*} (X : ℕ → Ω → ℝ) (m σ : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  Real.sqrt n / (σ * Real.sqrt (2*Real.log (Real.log n))) *
    ((∑ i ∈ Finset.range n, X i ω)/(n:ℝ) - m)

theorem sourceLILZ_eq_centered {Ω : Type*} (X : ℕ → Ω → ℝ) (m v : ℝ) (hv : 0 < v)
    (n : ℕ) (ω : Ω) :
    sourceLILZ X m (Real.sqrt v) n ω =
      (∑ i ∈ Finset.range n, (X i ω - m)) /
        Real.sqrt (2 * v * (n:ℝ) * Real.log (Real.log (n:ℝ))) := by
  unfold sourceLILZ
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have hsq : Real.sqrt (2 * v * (n:ℝ) * Real.log (Real.log (n:ℝ))) =
      Real.sqrt v * Real.sqrt n * Real.sqrt (2*Real.log (Real.log n)) := by
    rw [show 2 * v * (n:ℝ) * Real.log (Real.log (n:ℝ)) =
      (v*n) * (2*Real.log (Real.log n)) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul hv.le]
  rw [hsq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnr
  have hsv : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  by_cases hL : Real.sqrt (2*Real.log (Real.log n)) = 0
  · simp [hL]
  field_simp
  have k2 : Real.sqrt (n:ℝ) ^ 2 = n := Real.sq_sqrt hnr.le
  simp only [k2]

/-- Both printed limits, almost surely: `limsup Z_n = 1` and `liminf Z_n = -1`
(as extended reals), for iid square-integrable copies with positive variance and
arbitrary mean `m = E X`. -/
theorem source_iid_iterated_logarithm {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X P)
    (heq : ∀ n, IdentDistrib (X n) (X 0) P P) (hL2 : MemLp (X 0) 2 P)
    (hv : 0 < Var[X 0; P]) :
    let m := ∫ ω, X 0 ω ∂P
    let σ := Real.sqrt (Var[X 0; P])
    ∀ᵐ ω ∂P,
      limsup (fun n => ((sourceLILZ X m σ n ω : ℝ) : EReal)) atTop = 1 ∧
      liminf (fun n => ((sourceLILZ X m σ n ω : ℝ) : EReal)) atTop = -1 := by
  intro m σ
  let Y : ℕ → Ω → ℝ := fun n ω => X n ω - m
  have hYm : ∀ n, Measurable (Y n) := fun n => (hm n).sub_const m
  have hYi : iIndepFun Y P := hi.comp (fun _ x => x - m) (fun _ => measurable_id.sub_const m)
  have hYeq : ∀ n, IdentDistrib (Y n) (Y 0) P P := fun n =>
    (heq n).comp (measurable_id.sub_const m)
  have hYL2 : MemLp (Y 0) 2 P := hL2.sub (memLp_const m)
  have hYc : (∫ ω, Y 0 ω ∂P) = 0 := by
    simp only [Y]
    rw [integral_sub (hL2.integrable one_le_two) (integrable_const m)]
    simp [m]
  have hYv : Var[Y 0; P] = Var[X 0; P] := by
    simp only [Y]
    exact variance_sub_const (hm 0).aestronglyMeasurable m
  have h := iidRealLIL_original_space P Y hYm hYi hYeq hYL2 hYc (hYv ▸ hv)
  filter_upwards [h] with ω hω
  rw [hYv] at hω
  have he : (fun n => ((sourceLILZ X m σ n ω : ℝ) : EReal)) = fun n =>
      (((∑ k ∈ Finset.range n, Y k ω) /
        Real.sqrt (2 * Var[X 0; P] * (n : ℝ) * Real.log (Real.log (n : ℝ))) : ℝ) : EReal) := by
    funext n
    rw [sourceLILZ_eq_centered X m _ hv n ω]
  rw [he]
  exact ⟨hω.2, hω.1⟩

/-- Line 550: the almost sure upper limit equals `1`. -/
theorem source_iid_iterated_logarithm_limsup {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X P)
    (heq : ∀ n, IdentDistrib (X n) (X 0) P P) (hL2 : MemLp (X 0) 2 P)
    (hv : 0 < Var[X 0; P]) :
    ∀ᵐ ω ∂P, limsup (fun n => ((sourceLILZ X (∫ ω, X 0 ω ∂P)
      (Real.sqrt (Var[X 0; P])) n ω : ℝ) : EReal)) atTop = 1 :=
  (source_iid_iterated_logarithm P X hm hi heq hL2 hv).mono fun _ h => h.1

/-- Lines 553–555: the almost sure lower limit equals `-1`. -/
theorem source_iid_iterated_logarithm_liminf {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X P)
    (heq : ∀ n, IdentDistrib (X n) (X 0) P P) (hL2 : MemLp (X 0) 2 P)
    (hv : 0 < Var[X 0; P]) :
    ∀ᵐ ω ∂P, liminf (fun n => ((sourceLILZ X (∫ ω, X 0 ω ∂P)
      (Real.sqrt (Var[X 0; P])) n ω : ℝ) : EReal)) atTop = -1 :=
  (source_iid_iterated_logarithm P X hm hi heq hL2 hv).mono fun _ h => h.2

end ProSto.Basics
