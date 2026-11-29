import ProSto.Martingales.ContinuousLocalGlobalDyadicLeftProcess

/-! Actual global dyadic sums are martingales on the original filtration.
Finite-horizon consistency avoids any artificial integer-horizon stopping
or change of the underlying process. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}

lemma continuousLocal_globalDyadicLeft_martingale (hM : Martingale M F P)
    (K : ℝ) (hbM : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ K) (n : ℕ) :
    Martingale (continuousLocal_globalDyadicLeft M n) F P := by
  refine ⟨continuousLocal_globalDyadicLeft_stronglyAdapted F M hM.stronglyAdapted n,?_⟩
  intro s t hst
  let T := Nat.ceil (t : ℝ)
  have ht : t ≤ (T : ℝ≥0) := by exact_mod_cast Nat.le_ceil (t : ℝ)
  have hs := continuousLocal_globalDyadicLeft_on_horizon M n T s (hst.trans ht)
  have he := continuousLocal_globalDyadicLeft_on_horizon M n T t ht
  rw [hs,he]
  exact (continuousLocal_physicalLeftProcess_martingale hM K hbM T n).2 s t hst

lemma continuousLocal_globalDyadicLeft_memLp_two (hM : Martingale M F P)
    (K : ℝ) (hK : 0 ≤ K) (hbM : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ K) (n : ℕ) (t : ℝ≥0) :
    MemLp (continuousLocal_globalDyadicLeft M n t) 2 P :=
  continuousLocal_physicalLeftProcess_memLp_two hM K hK hbM (Nat.ceil (t : ℝ)) n t

end
end ProSto.Martingales
