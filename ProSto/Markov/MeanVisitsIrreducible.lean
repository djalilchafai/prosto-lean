import ProSto.Markov.MeanVisitsSourceChainAssembly
import ProSto.Markov.KernelIteratesAndPaths

/-!
# Irreducible mean occupation and the invariant measure

Source: `ch-markov.tex:rec-mux-inv`, (iii)–(iv), lines 1802–1816.
The proof follows the source: normalize the mass at `x`, iterate the
subinvariance inequality, and use positive transitions in both directions.
-/

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
/-- There is precisely one visit to `x` before its actual first positive
return, on every path starting at `x`. -/
theorem visitsBefore_actualFirstReturn_self (x : E) (ω : ℕ → E)
    (hzero : ω 0 = x) :
    visitsBeforeReturn (fun n ω => ω n) (actualFirstReturn x) x ω = 1 := by
  classical
  unfold visitsBeforeReturn
  rw [tsum_eq_single 0]
  · simp [hzero, before_actualFirstReturn_iff]
  · intro n hn
    apply ite_eq_right
    rintro ⟨hb, hx⟩
    exact (before_actualFirstReturn_iff x ω n).mp hb n (Nat.pos_of_ne_zero hn)
      le_rfl hx

omit [Countable E] in
/-- The source normalization `μₓ(x)=1`, derived from the actual return time. -/
theorem sourceChain_meanVisits_self
    (L : SourceHomogeneousMarkovPathLaw (E := E)) (x : E)
    (hx : L.initialLaw x = 1) :
    meanVisitsBeforeReturn L.measure (fun n ω => ω n) (actualFirstReturn x) x = 1 := by
  let := L.probability
  unfold meanVisitsBeforeReturn
  calc
    (∫⁻ ω, visitsBeforeReturn (fun n ω => ω n) (actualFirstReturn x) x ω ∂L.measure)
        = ∫⁻ _ : ℕ → E, 1 ∂L.measure := by
          apply lintegral_congr_ae
          filter_upwards [sourceChain_actualFirstReturn_ae L x hx] with ω hω
          exact visitsBefore_actualFirstReturn_self x ω hω.1
    _ = 1 := by simp

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
/-- Repetition of subinvariance, in exactly the orientation used in the
source proof. Infinite masses and zero transition entries remain totalized. -/
theorem subinvariantWeight_mul_kernelPower_le [DecidableEq E]
    (K : E → E → ℝ≥0∞) (μ : E → ℝ≥0∞)
    (hsub : ∀ y, (∑' z, K z y * μ z) ≤ μ y) (n : ℕ) (u v : E) :
    μ u * countableKernelPower K n u v ≤ μ v := by
  induction n generalizing v with
  | zero =>
      by_cases huv : u = v
      · subst v; simp [countableKernelPower]
      · simp [countableKernelPower, huv]
  | succ n ih =>
      change μ u * (∑' z, countableKernelPower K n u z * K z v) ≤ μ v
      rw [← ENNReal.tsum_mul_left]
      calc
        (∑' z, μ u * (countableKernelPower K n u z * K z v)) ≤
            ∑' z, K z v * μ z := by
          apply ENNReal.tsum_le_tsum
          intro z
          calc
            μ u * (countableKernelPower K n u z * K z v) =
                K z v * (μ u * countableKernelPower K n u z) := by ac_rfl
            _ ≤ K z v * μ z := mul_le_mul_right (ih z) _
        _ ≤ μ v := hsub v

/-- Source (iii): under irreducibility, every state has strictly positive
finite expected occupation before return. Irreducibility uses the source's
positive-length power convention. -/
theorem sourceChain_meanVisits_pos_finite [DecidableEq E]
    (L : SourceHomogeneousMarkovPathLaw (E := E)) (x : E)
    (hx : L.initialLaw x = 1)
    (hirr : ∀ u v : E, ∃ n : ℕ, 0 < n ∧ 0 < countableKernelPower L.transition n u v)
    (y : E) :
    0 < meanVisitsBeforeReturn L.measure (fun n ω => ω n) (actualFirstReturn x) y ∧
      meanVisitsBeforeReturn L.measure (fun n ω => ω n) (actualFirstReturn x) y < ⊤ := by
  let μ : E → ℝ≥0∞ := meanVisitsBeforeReturn L.measure (fun n ω => ω n)
    (actualFirstReturn x)
  have hnorm : μ x = 1 := sourceChain_meanVisits_self L x hx
  have hbound := subinvariantWeight_mul_kernelPower_le L.transition μ
    (sourceChain_meanVisits_subinvariant L x hx)
  obtain ⟨n₁, _, hxy⟩ := hirr x y
  obtain ⟨n₂, _, hyx⟩ := hirr y x
  constructor
  · have h := hbound n₁ x y
    rw [hnorm, one_mul] at h
    exact lt_of_lt_of_le hxy h
  · have h := hbound n₂ y x
    rw [hnorm] at h
    apply lt_top_iff_ne_top.mpr
    intro htop
    change μ y = ⊤ at htop
    rw [htop, ENNReal.top_mul (ne_of_gt hyx)] at h
    exact (not_le_of_gt (by norm_num : (1 : ℝ≥0∞) < ⊤)) h

/-- Source (iv): irreducible recurrence gives an invariant measure charging
every state with finite mass. Total mass may still be infinite. -/
theorem sourceChain_meanVisits_irreducible_recurrent [DecidableEq E]
    (L : SourceHomogeneousMarkovPathLaw (E := E)) (x : E)
    (hx : L.initialLaw x = 1)
    (hirr : ∀ u v : E, ∃ n : ℕ, 0 < n ∧ 0 < countableKernelPower L.transition n u v)
    (hrec : ∀ᵐ ω ∂L.measure, ∃ n : ℕ, 0 < n ∧ ω n = x) :
    (∀ y, 0 < meanVisitsBeforeReturn L.measure (fun n ω => ω n) (actualFirstReturn x) y ∧
      meanVisitsBeforeReturn L.measure (fun n ω => ω n) (actualFirstReturn x) y < ⊤) ∧
    (∀ y, (∑' z : E, L.transition z y * meanVisitsBeforeReturn L.measure
      (fun n ω => ω n) (actualFirstReturn x) z) =
      meanVisitsBeforeReturn L.measure (fun n ω => ω n) (actualFirstReturn x) y) := by
  exact ⟨sourceChain_meanVisits_pos_finite L x hx hirr,
    sourceChain_meanVisits_invariant_of_recurrent L x hx hrec⟩

end ProSto.Markov
