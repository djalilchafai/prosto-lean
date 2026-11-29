import ProSto.Poisson.CtmcActualDiscreteExitMeasurable
import ProSto.Poisson.GeometricExponentialSumFullSourceTheorem

/-! Actual first-run count and destination law. The normalization below is
proved from stochasticity, and the joint atoms from original cylinder weights. -/
open MeasureTheory ProbabilityTheory Set Filter Classical
open scoped ENNReal Topology
set_option autoImplicit false
noncomputable section
namespace ProSto.Poisson
open ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

def sourceCtmcDiscreteExitRow (K : E → E → ℝ≥0∞) (x y : E) : ℝ≥0∞ :=
  if y = x then 0 else K x y / (1 - K x x)

theorem sourceCtmc_off_diagonal_sum (K : E → E → ℝ≥0∞)
    (hK : ∀ x, ∑' y, K x y = 1) (x : E) :
    (∑' y, if y = x then 0 else K x y) = 1 - K x x := by
  have hxx : K x x ≠ ∞ := ne_of_lt ((ENNReal.le_tsum x).trans_lt (by rw [hK]; exact ENNReal.one_lt_top))
  exact (ENNReal.sub_eq_of_eq_add_rev hxx ((hK x).symm.trans (ENNReal.tsum_eq_add_tsum_ite x))).symm

theorem sourceCtmcDiscreteExitRow_sum (K : E → E → ℝ≥0∞)
    (hK : ∀ x, ∑' y, K x y = 1) (x : E) (hx : K x x < 1) :
    ∑' y, sourceCtmcDiscreteExitRow K x y = 1 := by
  have hp : 1 - K x x ≠ 0 := ne_of_gt (tsub_pos_iff_lt.mpr hx)
  have hpfin : 1 - K x x ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  calc
    (∑' y, sourceCtmcDiscreteExitRow K x y) =
        (∑' y, if y = x then 0 else K x y) / (1 - K x x) := by
      simp only [sourceCtmcDiscreteExitRow, div_eq_mul_inv]
      rw [← ENNReal.tsum_mul_right]
      apply tsum_congr
      intro y
      split_ifs <;> simp
    _ = 1 := by rw [sourceCtmc_off_diagonal_sum K hK x, ENNReal.div_self hp hpfin]

/-- Original start-at-x law has a finite positive actual first exit when
P(x,x)<1. The exceptional complement has measure zero, not a new premise. -/
theorem sourceCtmc_canonical_exit_good_ae (K : E → E → ℝ≥0∞)
    (hK : ∀ x, ∑' y, K x y = 1) (x : E) (hx : K x x < 1) :
    ∀ᵐ z ∂(canonicalSourceLawFrom K hK x).measure,
      z 0 = x ∧ sourceCtmcFirstExitIndex z ≠ ⊤ := by
  let L := canonicalSourceLawFrom K hK x
  letI := L.probability
  have hi : ∀ᵐ z ∂L.measure, z 0 = x := by
    rw [ae_iff]
    have hset : MeasurableSet {z : ℕ → E | z 0 = x} :=
      (measurableSet_singleton x).preimage (measurable_pi_apply 0)
    change L.measure {z : ℕ → E | z 0 = x}ᶜ = 0
    rw [measure_compl hset (measure_ne_top _ _), L.initial_atom]
    simp [L]
  have hz : L.measure {z | z 0 = x ∧ sourceCtmcFirstExitIndex z = ⊤} = 0 := by
    apply sourceCtmcFirstExit_infinite_mass_zero
    exact hx
  have he : ∀ᵐ z ∂L.measure, ¬ (z 0 = x ∧ sourceCtmcFirstExitIndex z = ⊤) := by
    rw [ae_iff]
    simpa only [not_not] using hz
  filter_upwards [hi, he] with z h0 hh
  exact ⟨h0, fun ht => hh ⟨h0, ht⟩⟩

theorem sourceCtmcFirstExitCount_pos {z : ℕ → E} (h : sourceCtmcFirstExitIndex z ≠ ⊤) :
    0 < sourceCtmcFirstExitCount z := by
  cases hu : sourceCtmcFirstExitIndex z with
  | top => exact (h hu).elim
  | coe u =>
    have hle := (sourceCtmcFirstExitIndex_le_iff z u).mp (hu ▸ le_rfl)
    have hb := sourceCtmcChangeCount_le z u
    have hc : sourceCtmcFirstExitCount z = u := by
      unfold sourceCtmcFirstExitCount
      rw [hu]
      rfl
    rw [hc]
    omega

theorem sourceCtmcFirstExitCount_index {z : ℕ → E} (h : sourceCtmcFirstExitIndex z ≠ ⊤) :
    sourceCtmcFirstExitIndex z = (sourceCtmcFirstExitCount z : WithTop ℕ) := by
  cases hu : sourceCtmcFirstExitIndex z with
  | top => exact (h hu).elim
  | coe u =>
    unfold sourceCtmcFirstExitCount
    rw [hu]
    rfl

/-- Joint atom calculation for actual failure count and actual destination.
It is the factorization from which the printed independence will follow. -/
theorem sourceCtmc_actual_exit_pair_atom (K : E → E → ℝ≥0∞)
    (hK : ∀ x, ∑' y, K x y = 1) (x : E) (hx : K x x < 1)
    (m : ℕ) (y : E) :
    (canonicalSourceLawFrom K hK x).measure
      {z | (sourceCtmcFirstExitCount z).pred = m ∧ sourceCtmcFirstExitDestination z = y} =
      K x x ^ m * (if y = x then 0 else K x y) := by
  let L := canonicalSourceLawFrom K hK x
  have hgood := sourceCtmc_canonical_exit_good_ae K hK x hx
  have he : L.measure {z | (sourceCtmcFirstExitCount z).pred = m ∧ sourceCtmcFirstExitDestination z = y} =
      L.measure (sourceCtmcFirstExitAtom x y m) := by
    apply measure_congr
    filter_upwards [hgood] with z hz
    apply propext
    change ((sourceCtmcFirstExitCount z).pred = m ∧ sourceCtmcFirstExitDestination z = y) ↔
      z 0 = x ∧ sourceCtmcFirstExitIndex z = ((m+1 : ℕ) : WithTop ℕ) ∧ z (m+1) = y
    have hp := sourceCtmcFirstExitCount_pos hz.2
    have hind := sourceCtmcFirstExitCount_index hz.2
    have hiff : (sourceCtmcFirstExitCount z).pred = m ↔ sourceCtmcFirstExitCount z = m+1 := by
      rw [Nat.pred_eq_sub_one]
      omega
    have hi : sourceCtmcFirstExitIndex z = ((m+1 : ℕ) : WithTop ℕ) ↔
        sourceCtmcFirstExitCount z = m+1 := by
      constructor
      · intro h
        unfold sourceCtmcFirstExitCount
        rw [h]
        rfl
      · intro h
        exact hind.trans (congrArg (fun a : ℕ => (a : WithTop ℕ)) h)
    rw [hiff, hi]
    constructor
    · rintro ⟨hc, hd⟩
      exact ⟨hz.1, hc, by simpa [sourceCtmcFirstExitDestination, hc] using hd⟩
    · rintro ⟨_, hc, hd⟩
      exact ⟨hc, by simpa [sourceCtmcFirstExitDestination, hc] using hd⟩
  rw [he]
  by_cases hy : y = x
  · subst y
    have hset : sourceCtmcFirstExitAtom x x m = ∅ := by
      ext z
      constructor
      · rintro ⟨h0, he, hm⟩
        have hne := ((sourceCtmcFirstExitIndex_eq_succ_iff z m).mp he).2
        exact hne (hm.trans h0.symm)
      · simp
    simp [hset]
  · rw [sourceCtmcFirstExitAtom_measure L x y hy m]
    simp [L, canonicalSourceLawFrom, canonicalSourceLaw, hy]

end ProSto.Poisson
