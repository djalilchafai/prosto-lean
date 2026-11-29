import ProSto.Markov.SourceGamblerRuinClasses
import ProSto.Markov.SourceAbsorptionLeastSolutions

/-! Harmonic ruin probabilities and the fair game on the whole half-line,
Markov chapter lines 1295–1309. -/

open MeasureTheory Set
open scoped ENNReal
namespace ProSto.Markov

private theorem ruin_row_action (p : ℝ≥0∞) (v : ℕ → ℝ≥0∞) (k : ℕ) :
    (∑' y, ruinWalkKernel p (k+1) y * v y) = p*v (k+2) + (1-p)*v k := by
  simp [ruinWalkKernel,add_mul,ite_mul,ENNReal.tsum_add]

/-- The point-start probability of eventual ruin is the least nonnegative
solution of the elementary half-line recurrence and the unit boundary. -/
theorem ruin_probability_least_solution (p : ℝ≥0∞) (hp : p ≤ 1) :
    let a := sourceFirstHitProbability (ruinWalkKernel p) (ruinWalkKernel_row_sum p hp) {0}
    IsLeast {v : ℕ → ℝ≥0∞ | v 0 = 1 ∧ ∀ k, v (k+1) = p*v (k+2) + (1-p)*v k} a := by
  let K := ruinWalkKernel p
  let row := ruinWalkKernel_row_sum p hp
  let h := absorption_full_source_theorem K row {0}
  refine ⟨⟨h.probability_boundary 0 rfl,fun k => ?_⟩,fun v hv => ?_⟩
  · exact (h.probability_step (k+1) (by simp)).trans (ruin_row_action p _ k)
  · apply h.probability_minimal
    · rintro x rfl
      exact hv.1
    · intro x hx
      cases x with
      | zero => exact (hx rfl).elim
      | succ k => exact (hv.2 k).trans (ruin_row_action p v k).symm

/-- The positive class leading to the singleton recurrent class does not by
itself imply almost-sure absorption. With p=2/3 the harmonic competitor
(1/2)^x bounds the ruin probability at one by 1/2. -/
theorem ruin_upward_bias_counterexample :
    let p := ENNReal.ofReal (2/3)
    let a := sourceFirstHitProbability (ruinWalkKernel p) (ruinWalkKernel_row_sum p (by dsimp [p]; norm_num)) {0}
    sourceIsTransientClass (ruinWalkKernel p) (ruinWalkKernel_row_sum p (by dsimp [p]; norm_num)) {x : ℕ | 0 < x} ∧
      (∀ x : ℕ, 0 < x → sourceKernelLeads (ruinWalkKernel p) x 0) ∧
      a 1 ≤ ENNReal.ofReal (1/2) ∧ a 1 < 1 := by
  let p := ENNReal.ofReal (2/3)
  have hp : 0 < p := ENNReal.ofReal_pos.mpr (by norm_num)
  have h1 : p < 1 := by exact_mod_cast (show ENNReal.ofReal (2/3) < 1 by norm_num)
  let v := fun k : ℕ => ENNReal.ofReal ((1/2 : ℝ)^k)
  have hgood : v 0 = 1 ∧ ∀ k, v (k+1) = p*v (k+2) + (1-p)*v k := by
    refine ⟨by simp [v],fun k => ?_⟩
    have hq : 1-p = ENNReal.ofReal (1/3) := by
      rw [show (1:ℝ≥0∞) = ENNReal.ofReal 1 by simp,← ENNReal.ofReal_sub _ (by norm_num : 0 ≤ (2/3:ℝ))]
      norm_num
    rw [hq]
    change ENNReal.ofReal _ = ENNReal.ofReal (2/3)*ENNReal.ofReal _ + ENNReal.ofReal (1/3)*ENNReal.ofReal _
    rw [← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    simp only [pow_succ]
    ring
  have hv := (ruin_probability_least_solution p h1.le).2 hgood 1
  have he : v 1 = ENNReal.ofReal (1/2) := by simp [v]
  rw [he] at hv
  have cl := ruin_walk_communication_classes p hp h1
  exact ⟨cl.2.2.1,cl.2.2.2.2,hv,hv.trans_lt (by norm_num)⟩

/-- Every real solution of the fair second-order recurrence is affine, and
every affine sequence solves the recurrence. -/
theorem fair_ruin_harmonic_iff_affine (a : ℕ → ℝ) :
    (∀ n, a (n+1) = (a (n+2) + a n)/2) ↔
      ∃ α β : ℝ, ∀ n : ℕ, a n = α + β*n := by
  constructor
  · intro h
    let β := a 1 - a 0
    have hd (n : ℕ) : a (n+1) - a n = β := by
      induction n with
      | zero => rfl
      | succ n ih => linarith [h n]
    refine ⟨a 0,β,fun n => ?_⟩
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ,mul_add,mul_one]; linarith [hd n]
  · rintro ⟨α,β,ha⟩ n
    simp only [ha,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    ring

/-- A normalized affine probability profile on all natural fortunes has
intercept one and slope zero. -/
theorem bounded_ruin_affine_coefficients (α β : ℝ)
    (h0 : α + β*(0:ℝ) = 1) (hb : ∀ n : ℕ, α + β*n ∈ Icc 0 1) : α = 1 ∧ β = 0 := by
  have hα : α = 1 := by simpa using h0
  refine ⟨hα,le_antisymm ?_ ?_⟩
  · have := (hb 1).2
    simpa [hα] using this
  · by_contra! hneg
    obtain ⟨n,hn⟩ := exists_nat_gt (1 / (-β))
    have hn' := (div_lt_iff₀ (neg_pos.mpr hneg)).1 hn
    have h := (hb n).1
    nlinarith

/-- At p=1/2 the ruin probability equals one at every finite fortune,
including zero. -/
theorem fair_ruin_probability_one (x : ℕ) :
    sourceFirstHitProbability (ruinWalkKernel (ENNReal.ofReal (1/2)))
      (ruinWalkKernel_row_sum _ (by norm_num)) {0} x = 1 := by
  let p := ENNReal.ofReal (1/2)
  have hp : p ≤ 1 := by dsimp [p]; norm_num
  let a := sourceFirstHitProbability (ruinWalkKernel p) (ruinWalkKernel_row_sum _ hp) {0}
  have h := (ruin_probability_least_solution p hp).1
  have hab (n : ℕ) : a n ≤ 1 := prob_le_one
  have haf (n : ℕ) : a n ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hab n)
  have hp' : 1-p = p := by
    rw [show (1:ℝ≥0∞) = ENNReal.ofReal 1 by simp,← ENNReal.ofReal_sub _ (by norm_num : 0 ≤ (1/2:ℝ))]
    norm_num [p]
  let v := fun n => (a n).toReal
  have hv (n : ℕ) : v (n+1) = (v (n+2) + v n)/2 := by
    have hn : a (n+1) = p*a (n+2) + p*a n := by simpa only [hp'] using h.2 n
    have hn' := congrArg ENNReal.toReal hn
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp [p]) (haf _))
      (ENNReal.mul_ne_top (by simp [p]) (haf _))] at hn'
    simp only [ENNReal.toReal_mul, p, ENNReal.toReal_ofReal (by norm_num : 0 ≤ (1/2:ℝ))] at hn'
    dsimp [v]
    linarith
  obtain ⟨α,β,he⟩ := (fair_ruin_harmonic_iff_affine v).1 hv
  have hb := bounded_ruin_affine_coefficients α β (by simpa [v,show a 0 = 1 from h.1] using (he 0).symm)
    (fun n => by rw [← he n]; exact ⟨ENNReal.toReal_nonneg,by simpa [v] using ENNReal.toReal_mono ENNReal.one_ne_top (hab n)⟩)
  have hx : (a x).toReal = 1 := by simpa [hb.1,hb.2] using he x
  change a x = 1
  rw [← ENNReal.ofReal_toReal (haf x),hx,ENNReal.ofReal_one]

/-- Every original realization of the fair stopped game started at any x
eventually reaches zero with probability one. -/
theorem fair_ruin_original_point_start {Ω : Type*} [MeasurableSpace Ω] (S : SourceMarkovProcess Ω ℕ)
    (x : ℕ) (hinit : S.initialLaw = constructCmPointInitialLaw x)
    (hK : S.transition = ruinWalkKernel (ENNReal.ofReal (1/2))) :
    S.measure {ω | ∃ n, S.trajectory ω n = 0} = 1 := by
  have h := (absorption_source_process_values S _ (ruinWalkKernel_row_sum _ (by norm_num)) {0} x hinit hK).1
  rw [fair_ruin_probability_one] at h
  have he : {ω | ∃ n, S.trajectory ω n = 0} =
      {ω | sourcePathFirstHit ({0} : Set ℕ) (S.trajectory ω) < ⊤} := by
    ext ω
    exact Set.ext_iff.mp (everHitSet_eq_firstHit_finite ({0} : Set ℕ)) (S.trajectory ω)
  rw [he,h]

/-- Under one and the same fair point-start path law, ruin occurs almost
surely and every higher fortune is possible from a positive initial fortune. -/
theorem fair_ruin_and_possible_high_wealth (x : ℕ) :
    let p := ENNReal.ofReal (1/2)
    let row := ruinWalkKernel_row_sum p (by dsimp [p]; norm_num)
    let P := (canonicalSourceLawFrom (ruinWalkKernel p) row x).measure
    P {w | ∃ n, w n = 0} = 1 ∧
      (0 < x → ∀ y, x < y → ∃ n : ℕ, 0 < P {w | w n = y}) := by
  dsimp only
  constructor
  · rw [sourceDirichlet_canonical_eq_IT]
    change (homogeneousMarkovPathMeasure _ _ _) (everHitSet {0}) = 1
    rw [everHitSet_eq_firstHit_finite]
    exact fair_ruin_probability_one x
  · intro hx y hy
    exact ruin_walk_arbitrarily_high _ (by norm_num) (by norm_num) x y hx hy

end ProSto.Markov
