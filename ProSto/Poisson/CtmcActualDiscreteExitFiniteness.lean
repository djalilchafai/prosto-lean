import ProSto.Poisson.CtmcActualDiscreteExitAtoms

/-! The missing-exit and absorbing boundaries are consequences of original
cylinder weights; in particular finiteness of the embedded jump is derived. -/
open MeasureTheory Set Filter Classical
open scoped ENNReal Topology
set_option autoImplicit false
noncomputable section
namespace ProSto.Poisson
open ProSto.Markov

theorem sourceCtmcFirstExitIndex_eq_top_iff {E : Type*} (z : ℕ → E) :
    sourceCtmcFirstExitIndex z = ⊤ ↔ ∀ j, z j = z 0 := by
  constructor
  · intro ht j
    have hz : sourceCtmcChangeCount z j = 0 := by
      by_contra hn
      have hle := (sourceCtmcFirstExitIndex_le_iff z j).mpr (show 1 ≤ sourceCtmcChangeCount z j by omega)
      simp [ht] at hle
    exact sourceCtmc_state_constant_of_zero_changes z j hz j le_rfl
  · intro hc
    cases hu : sourceCtmcFirstExitIndex z with
    | top => rfl
    | coe u =>
      have hle := (sourceCtmcFirstExitIndex_le_iff z u).mp (hu ▸ le_rfl)
      have hz := (sourceCtmcChangeCount_zero_iff_constant z u).mpr (fun j _ => hc j)
      omega

variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

theorem sourceCtmc_constant_history_mass (L : SourceHomogeneousMarkovPathLaw (E := E))
    (x : E) (m : ℕ) :
    L.measure (pathHistoryCylinder m (fun _ => x)) = L.initialLaw x * L.transition x x ^ m := by
  rw [sourceMarkovPathLaw_historyCylinder_eq_weight]
  simp [constructCmEFinitePathWeight]

/-- A state with P(x,x)<1 has an actual finite first exit, even when the
initial-state fiber is null. No irreducibility or finite-state premise. -/
theorem sourceCtmcFirstExit_infinite_mass_zero (L : SourceHomogeneousMarkovPathLaw (E := E))
    (x : E) (hx : L.transition x x < 1) :
    L.measure {z | z 0 = x ∧ sourceCtmcFirstExitIndex z = ⊤} = 0 := by
  letI := L.probability
  have hν : L.initialLaw x ≤ 1 := by
    rw [← L.initialLaw_sum]
    exact ENNReal.le_tsum x
  have hb (m : ℕ) : L.measure {z | z 0 = x ∧ sourceCtmcFirstExitIndex z = ⊤} ≤
      L.transition x x ^ m := by
    calc
      _ ≤ L.measure (pathHistoryCylinder m (fun _ => x)) := by
        apply measure_mono
        rintro z ⟨h0, ht⟩ i
        exact ((sourceCtmcFirstExitIndex_eq_top_iff z).mp ht i.val).trans h0
      _ = L.initialLaw x * L.transition x x ^ m := sourceCtmc_constant_history_mass L x m
      _ ≤ 1 * L.transition x x ^ m := mul_le_mul_left hν _
      _ = _ := one_mul _
  exact le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hx) hb) bot_le

/-- At a diagonal-one state the actual first exit is infinity almost surely
under the actual canonical law from that state. -/
theorem sourceCtmcFirstExit_absorbing_ae (K : E → E → ℝ≥0∞)
    (hK : ∀ x, ∑' y, K x y = 1) (x : E) (hx : K x x = 1) :
    ∀ᵐ z ∂(canonicalSourceLawFrom K hK x).measure, sourceCtmcFirstExitIndex z = ⊤ := by
  let L := canonicalSourceLawFrom K hK x
  letI := L.probability
  have hc (m : ℕ) : ∀ᵐ z ∂L.measure, z m = x := by
    have hm : L.measure (pathHistoryCylinder m (fun _ => x)) = 1 := by
      rw [sourceCtmc_constant_history_mass]
      simp [L, canonicalSourceLawFrom, canonicalSourceLaw, hx]
    have hset : MeasurableSet (pathHistoryCylinder m (fun _ => x)) := by
      have he : pathHistoryCylinder m (fun _ => x) = ⋂ i : Fin (m+1), {z : ℕ → E | z i.val = x} := by
        ext z
        simp [pathHistoryCylinder]
      rw [he]
      exact MeasurableSet.iInter fun i => (measurableSet_singleton x).preimage (measurable_pi_apply i.val)
    have hae : ∀ᵐ z ∂L.measure, z ∈ pathHistoryCylinder m (fun _ => x) := by
      rw [ae_iff]
      change L.measure (pathHistoryCylinder m (fun _ => x))ᶜ = 0
      rw [measure_compl hset (measure_ne_top _ _), hm, measure_univ, tsub_self]
    filter_upwards [hae] with z hz
    exact hz (Fin.last m)
  have hall := ae_all_iff.mpr hc
  filter_upwards [hall] with z hz
  exact (sourceCtmcFirstExitIndex_eq_top_iff z).mpr (fun j => (hz j).trans (hz 0).symm)

end ProSto.Poisson
