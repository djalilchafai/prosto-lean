import ProSto.Markov.MeanVisitsBeforeReturnTotal

/-!
# Comparing occupation before return with the shifted occupation

Source: `ch-markov.tex`, lemma `rec-mux-inv`, item (ii), proof lines
1773–1775. The course first compares, path by path, the sum over
`0 ≤ n < T*_x` with the shifted sum over `1 ≤ n ≤ T*_x`. If the return
time is finite, the first and last states are both `x`, so the sums agree;
if the return time is infinite, the shifted sum omits only the initial visit
at time zero, so it is no larger.

The first-return contract and almost-sure finiteness assumption are explicit.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace ProSto.Markov

/-- The shifted occupation count over times `1 ≤ k ≤ T*_x`, indexed in Lean
by `n = k-1` and the event `T*_x > n`. -/
def shiftedVisitsBeforeReturnCount {Ω E : Type*}
    (X : ℕ → Ω → E) (T : Ω → Option ℕ) (y : E) (ω : Ω) : ℝ≥0∞ := by
  classical
  exact ∑' n : ℕ,
    if beforeReturnTime T n ω ∧ X (n + 1) ω = y then (1 : ℝ≥0∞) else 0

/-- For a finite return time, shifting the visit indices preserves the count:
the initial and terminal states are both `x`. -/
private theorem finite_shifted_count_eq_original
    {Ω E : Type*} [DecidableEq E] (X : ℕ → Ω → E) (x y : E) (t : ℕ) (ω : Ω)
    (hx0 : X 0 ω = x) (hxt : X t ω = x) :
    (∑' n : ℕ, if n < t ∧ X (n + 1) ω = y then (1 : ℝ≥0∞) else 0) =
      (∑' n : ℕ, if n < t ∧ X n ω = y then (1 : ℝ≥0∞) else 0) := by
  classical
  have hFiniteSupport (f : ℕ → ℝ≥0∞) :
      (∑' n : ℕ, if n < t then f n else 0) = ∑ n ∈ Finset.range t, f n := by
    rw [tsum_eq_sum (f := fun n => if n < t then f n else 0)
      (s := Finset.range t)]
    · apply Finset.sum_congr rfl
      intro n hn
      have hnt : n < t := Finset.mem_range.mp hn
      simp [hnt]
    · intro n hn
      rw [Finset.mem_range] at hn
      simp [hn]
  have hEndpoint : (if X 0 ω = y then (1 : ℝ≥0∞) else 0) =
      (if X t ω = y then (1 : ℝ≥0∞) else 0) := by
    rw [hx0, hxt]
  have hRangeShift (f : ℕ → ℝ≥0∞) (hf : f 0 = f t) :
      (∑ n ∈ Finset.range t, f (n + 1)) =
        (∑ n ∈ Finset.range t, f n) := by
    cases t with
    | zero => simp
    | succ t =>
        conv_lhs => rw [Finset.sum_range_succ]
        conv_rhs => rw [Finset.sum_range_succ']
        rw [← hf]
  let f : ℕ → ℝ≥0∞ := fun n => if X n ω = y then 1 else 0
  have hf : f 0 = f t := by simpa [f] using hEndpoint
  calc
    (∑' n : ℕ, if n < t ∧ X (n + 1) ω = y then (1 : ℝ≥0∞) else 0)
        = ∑' n : ℕ, if n < t then f (n + 1) else 0 := by
            apply tsum_congr
            intro n
            by_cases hn : n < t <;> simp [f, hn]
    _ = ∑ n ∈ Finset.range t, f (n + 1) := hFiniteSupport _
    _ = ∑ n ∈ Finset.range t, f n := hRangeShift f hf
    _ = ∑' n : ℕ, if n < t then f n else 0 := (hFiniteSupport _).symm
    _ = ∑' n : ℕ, if n < t ∧ X n ω = y then (1 : ℝ≥0∞) else 0 := by
          apply tsum_congr
          intro n
          by_cases hn : n < t <;> simp [f, hn]

/-- With an infinite return time, dropping the initial term cannot increase a
nonnegative occupation sum. -/
private theorem tsum_shift_le (f : ℕ → ℝ≥0∞) :
    (∑' n : ℕ, f (n + 1)) ≤ ∑' n : ℕ, f n := by
  simpa only [Function.comp_def] using
    ENNReal.tsum_comp_le_tsum_of_injective Nat.succ_injective f

/-- Pathwise comparison of shifted and original visits before the first return.
It is equality if the return time is finite. -/
theorem shiftedVisitsBeforeReturnCount_le
    {Ω E : Type*} [DecidableEq E] (X : ℕ → Ω → E) (x y : E) (T : Ω → Option ℕ)
    (hFirst : IsFirstReturnTime X x T) (ω : Ω) :
    shiftedVisitsBeforeReturnCount X T y ω ≤ visitsBeforeReturn X T y ω := by
  classical
  obtain ⟨hx0, hReturn⟩ := hFirst ω
  cases hT : T ω with
  | none =>
      have hf : (fun n => if X n ω = y then (1 : ℝ≥0∞) else 0) 0 =
          if X 0 ω = y then 1 else 0 := rfl
      have hsource : ∀ n, beforeReturnTime T n ω := by
        simp [beforeReturnTime, hT]
      have hleft : shiftedVisitsBeforeReturnCount X T y ω =
          ∑' n : ℕ, if X (n + 1) ω = y then (1 : ℝ≥0∞) else 0 := by
        unfold shiftedVisitsBeforeReturnCount
        apply tsum_congr
        intro n
        simp [hsource n]
      have hright : visitsBeforeReturn X T y ω =
          ∑' n : ℕ, if X n ω = y then (1 : ℝ≥0∞) else 0 := by
        unfold visitsBeforeReturn
        apply tsum_congr
        intro n
        simp [hsource n]
      rw [hleft, hright]
      exact tsum_shift_le (fun n => if X n ω = y then 1 else 0)
  | some t =>
      simp only [hT] at hReturn
      obtain ⟨htpos, hxt, _hNoEarlierReturn⟩ := hReturn
      have hleft : shiftedVisitsBeforeReturnCount X T y ω =
          ∑' n : ℕ, if n < t ∧ X (n + 1) ω = y then (1 : ℝ≥0∞) else 0 := by
        unfold shiftedVisitsBeforeReturnCount
        apply tsum_congr
        intro n
        simp [beforeReturnTime, hT]
      have hright : visitsBeforeReturn X T y ω =
          ∑' n : ℕ, if n < t ∧ X n ω = y then (1 : ℝ≥0∞) else 0 := by
        unfold visitsBeforeReturn
        apply tsum_congr
        intro n
        simp [beforeReturnTime, hT]
      rw [hleft, hright]
      exact le_of_eq (finite_shifted_count_eq_original X x y t ω hx0 hxt)

/-- If the first return is finite almost surely, the shifted and original
occupation counts agree almost surely. -/
theorem shiftedVisitsBeforeReturnCount_ae_eq
    {Ω E : Type*} [MeasurableSpace Ω] [DecidableEq E] (P : Measure Ω)
    (X : ℕ → Ω → E) (x y : E) (T : Ω → Option ℕ)
    (hFirst : IsFirstReturnTime X x T)
    (hReturnFinite : ∀ᵐ ω ∂P, ∃ t, T ω = some t) :
    shiftedVisitsBeforeReturnCount X T y =ᵐ[P] visitsBeforeReturn X T y := by
  filter_upwards [hReturnFinite] with ω hfinite
  obtain ⟨t, hT⟩ := hfinite
  obtain ⟨hx0, hReturn⟩ := hFirst ω
  simp only [hT] at hReturn
  obtain ⟨_htpos, hxt, _hNoEarlierReturn⟩ := hReturn
  unfold shiftedVisitsBeforeReturnCount visitsBeforeReturn
  simp only [hT, beforeReturnTime]
  exact finite_shifted_count_eq_original X x y t ω hx0 hxt

/-- Expectation form of the source comparison. The stopped visit counts are
explicitly required to be measurable. -/
theorem expected_shiftedVisits_le_expected_visits
    {Ω E : Type*} [MeasurableSpace Ω] [DecidableEq E] (P : Measure Ω)
    (X : ℕ → Ω → E) (x y : E) (T : Ω → Option ℕ)
    (hFirst : IsFirstReturnTime X x T)
    (_hShiftMeas : AEMeasurable (shiftedVisitsBeforeReturnCount X T y) P)
    (_hVisitMeas : AEMeasurable (visitsBeforeReturn X T y) P) :
    ∫⁻ ω, shiftedVisitsBeforeReturnCount X T y ω ∂P ≤
      ∫⁻ ω, visitsBeforeReturn X T y ω ∂P := by
  exact lintegral_mono (fun ω => shiftedVisitsBeforeReturnCount_le X x y T hFirst ω)

/-- In the recurrent case `T*_x<∞` almost surely, the two expectations in
the source comparison are equal. -/
theorem expected_shiftedVisits_eq_expected_visits_of_recurrent
    {Ω E : Type*} [MeasurableSpace Ω] [DecidableEq E] (P : Measure Ω)
    (X : ℕ → Ω → E) (x y : E) (T : Ω → Option ℕ)
    (hFirst : IsFirstReturnTime X x T)
    (hReturnFinite : ∀ᵐ ω ∂P, ∃ t, T ω = some t)
    (_hShiftMeas : AEMeasurable (shiftedVisitsBeforeReturnCount X T y) P)
    (_hVisitMeas : AEMeasurable (visitsBeforeReturn X T y) P) :
    ∫⁻ ω, shiftedVisitsBeforeReturnCount X T y ω ∂P =
      ∫⁻ ω, visitsBeforeReturn X T y ω ∂P := by
  apply lintegral_congr_ae
  exact shiftedVisitsBeforeReturnCount_ae_eq P X x y T hFirst hReturnFinite

end ProSto.Markov
