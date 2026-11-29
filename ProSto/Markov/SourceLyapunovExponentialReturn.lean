import ProSto.Markov.ActualReturnKilledMarginal
import ProSto.Markov.SourceMeetingMomentRate

/-! A geometric Lyapunov bound on the kernel killed at a specified state
gives an exponential moment of the actual positive return to that state. -/
open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

theorem geometric_lyapunov_exponential_return (K : E → E → ℝ≥0∞) (rows : ∀ x, ∑' y,K x y=1)
    (x : E) (V : E → ℝ≥0) (hV : ∀ y, 1 ≤ V y) (r b : ℝ≥0) (hb : 1<b) (hbr : b*r<1)
    (drift : ∀ z, (∑' y, if y=x then 0 else K z y * (V y:ℝ≥0∞)) ≤ (r:ℝ≥0∞)*V z) :
    let P := (canonicalSourceLawFrom K rows x).measure
    let T := actualPositiveHitTime x
    (∀ n : ℕ, P {ω | (n:WithTop ℕ)<T ω} ≤ (r:ℝ≥0∞)^n*V x) ∧
    (∫⁻ ω, extendedMeetingCost (fun n => (b:ℝ≥0∞)^n) (T ω) ∂P) < ⊤ := by
  classical
  intro P T
  let m := actualReturnKilledMarginal K rows x
  let A := fun n => {ω : ℕ → E | beforeReturnTime (actualFirstReturn x) n ω}
  have hA (n) : MeasurableSet (A n) := measurableSet_before_actualFirstReturn x n
  have same (ω : ℕ → E) (n : ℕ) : ω∈A n ↔ (n:WithTop ℕ)<T ω := by
    change beforeReturnTime _ _ _ ↔ _
    rw [←not_le,actualPositiveHitTime_le_iff_not_before,not_not]
  have mass (n) : P (A n) = ∑' y, m n y := by
    let D := fun y => A n ∩ {ω : ℕ → E | ω n=y}
    have eu : A n = ⋃ y, D y := by ext ω; simp [D]
    rw [eu]
    apply measure_iUnion
    · intro y z hyz
      rw [Function.onFun,disjoint_left]
      exact fun _ h₁ h₂ => hyz (h₁.2.symm.trans h₂.2)
    · exact fun y => (hA n).inter ((measurableSet_singleton y).preimage (measurable_pi_apply n))
  have weighted (n : ℕ) : (∑' y,m n y * (V y:ℝ≥0∞)) ≤ (r:ℝ≥0∞)^n * V x := by
    induction n with
    | zero =>
      simp [m,actualReturnKilledMarginal_zero,ite_mul]
    | succ n ih =>
      have term (y) : m (n+1) y * (V y:ℝ≥0∞) =
          ∑' z, m n z * (if y=x then 0 else K z y * (V y:ℝ≥0∞)) := by
        by_cases e : y=x
        · simp [m,actualReturnKilledMarginal_succ,e]
        · simp only [m,actualReturnKilledMarginal_succ,ite_eq_right e,← ENNReal.tsum_mul_right]
          exact tsum_congr fun z => by ac_rfl
      calc
        _ = ∑' z, m n z * (∑' y, if y=x then 0 else K z y * (V y:ℝ≥0∞)) := by
          simp_rw [term,← ENNReal.tsum_mul_left]
          exact ENNReal.tsum_comm
        _ ≤ ∑' z, m n z * ((r:ℝ≥0∞)*V z) := ENNReal.tsum_le_tsum fun z => mul_le_mul_right (drift z) _
        _ = (r:ℝ≥0∞) * ∑' z,m n z * (V z:ℝ≥0∞) := by
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun _ => by ac_rfl
        _ ≤ _ := (mul_le_mul_right ih _).trans_eq (by rw [pow_succ]; ac_rfl)
  have tail (n) : P (A n) ≤ (r:ℝ≥0∞)^n * V x := by
    rw [mass]
    refine (ENNReal.tsum_le_tsum fun y => ?_).trans (weighted n)
    exact (mul_one _).symm.le.trans (mul_le_mul_right (by exact_mod_cast hV y) _)
  refine ⟨fun n => by simpa only [show {ω | (n:WithTop ℕ)<T ω}=A n by ext ω; exact (same ω n).symm] using tail n,?_⟩
  let u := fun n => (A n).indicator (fun _ : ℕ → E => (b:ℝ≥0∞)^(n+1))
  have point (ω) : extendedMeetingCost (fun n => (b:ℝ≥0∞)^n) (T ω) ≤ ∑' n, u n ω := by
    have first := actualFirstReturn_isFirstHitFamily x ω
    cases e : actualFirstReturn x ω with
    | none =>
      have et : T ω = ⊤ := by simp [T,actualPositiveHitTime,e]
      rw [et]
      change ⊤ ≤ _
      rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) (one_ne_zero : (1:ℝ≥0∞)≠0)]
      apply ENNReal.tsum_le_tsum
      intro n
      rw [show u n ω = (b:ℝ≥0∞)^(n+1) from indicator_of_mem ((same ω n).mpr (et ▸ WithTop.coe_lt_top _)) _]
      exact one_le_pow₀ (by exact_mod_cast hb.le)
    | some t =>
      simp only [IsFirstHitTime,e] at first
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero first.1.ne'
      have et : T ω = (↑(j+1):WithTop ℕ) := by simp [T,actualPositiveHitTime,e]
      rw [et]
      apply le_trans _ (ENNReal.le_tsum j)
      have hj := (same ω j).mpr (et ▸ WithTop.coe_lt_coe.mpr (Nat.lt_succ_self j))
      change (b:ℝ≥0∞)^(j+1) ≤ (A j).indicator (fun _ : ℕ → E => (b:ℝ≥0∞)^(j+1)) ω
      rw [indicator_of_mem hj]
  refine (lintegral_mono point).trans_lt ?_
  rw [lintegral_tsum (fun n => (measurable_const.indicator (hA n)).aemeasurable)]
  calc
    _ = ∑' n, (b:ℝ≥0∞)^(n+1)*P (A n) := by
      exact tsum_congr fun n => lintegral_indicator_const (hA n) _
    _ ≤ ∑' n, (b:ℝ≥0∞)^(n+1)*((r:ℝ≥0∞)^n*V x) := ENNReal.tsum_le_tsum fun n => mul_le_mul_right (tail n) _
    _ = ((b:ℝ≥0∞)*V x)*∑' n : ℕ, ((b:ℝ≥0∞)*r)^n := by
      rw [←ENNReal.tsum_mul_left]
      exact tsum_congr fun n => by rw [pow_succ,mul_pow]; ac_rfl
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top) (tsum_geometric_lt_top.mpr (by exact_mod_cast hbr))

theorem geometric_lyapunov_gives_exponential_moment (K : E → E → ℝ≥0∞)
    (rows : ∀ x, ∑' y,K x y=1) (x : E) (V : E → ℝ≥0) (hV : ∀ y, 1 ≤ V y)
    (r : ℝ≥0) (hr : r<1)
    (drift : ∀ z, (∑' y, if y=x then 0 else K z y * (V y:ℝ≥0∞)) ≤ (r:ℝ≥0∞)*V z) :
    ∃ b : ℝ≥0, 1<b ∧ (∫⁻ ω, extendedMeetingCost (fun n => (b:ℝ≥0∞)^n)
      (actualPositiveHitTime x ω) ∂(canonicalSourceLawFrom K rows x).measure) < ⊤ := by
  have ex : ∃ b : ℝ≥0, 1<b ∧ b*r<1 := by
    by_cases hz : r=0
    · exact ⟨2,by norm_num,by simp [hz]⟩
    · have pos := pos_iff_ne_zero.mpr hz
      obtain ⟨b,hb,hu⟩ := exists_between ((one_lt_inv₀ pos).mpr hr)
      exact ⟨b,hb,(lt_div_iff₀ pos).mp ((one_div r).symm ▸ hu : b < 1 / r)⟩
  obtain ⟨b,hb,hm⟩ := ex
  exact ⟨b,hb,(geometric_lyapunov_exponential_return K rows x V hV r b hb hm drift).2⟩

end ProSto.Markov
