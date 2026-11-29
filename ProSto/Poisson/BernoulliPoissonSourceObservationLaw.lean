import ProSto.Poisson.BernoulliPoissonSourceDisjointBlocks
import ProSto.Poisson.BernoulliPoissonSourceGridPartition
import ProSto.Poisson.BernoulliPoissonSourceFiniteIncrementLimit

/-! The actual original Bernoulli observation vector is the cumulative
image of the derived disjoint-block product law. This is the reconstruction
step in the source finite-dimensional convergence proof. -/
open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
set_option linter.style.haveILetI false
noncomputable section
namespace ProSto.Poisson

def sourceBernoulliCount {Ω : Type*} (X : ℕ → Ω → ℕ) (m : ℕ) (ω : Ω) : ℕ :=
  ∑ i ∈ Finset.range m, X i ω

@[fun_prop] theorem sourceBernoulliCount_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℕ) (hX : ∀ i, Measurable (X i)) (m : ℕ) :
    Measurable (sourceBernoulliCount X m) := by
  unfold sourceBernoulliCount
  fun_prop

theorem sourceIidBernoulli_grid_observation_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℕ) (hX : ∀ i, Measurable (X i)) (p : unitInterval)
    (hlaw : ∀ i, HasLaw (X i) (Ber(1, 0, p)) P) (hind : iIndepFun X P)
    {k : ℕ} (a : Fin (k+1) → ℕ) (ha : Monotone a) (ha0 : a 0=0) :
    HasLaw (fun ω (i : Fin k) => sourceBernoulliCount X (a i.succ) ω)
      ((Measure.pi (fun i : Fin k => Bin(a i.succ-a i.castSucc, p))).map sourceNatPrefixSum) P := by
  have hj := sourceIidBernoulli_disjoint_blocks_law P X hX p hlaw hind
    (sourceNatGridBlock a) (sourceNatGridBlock_pairwiseDisjoint a ha)
  have hcard (i : Fin k) : (sourceNatGridBlock a i).card = a i.succ-a i.castSucc := by
    simp [sourceNatGridBlock]
  simp_rw [hcard] at hj
  have hp := (hasLaw_map (P := Measure.pi (fun i : Fin k => Bin(a i.succ-a i.castSucc, p)))
    (X := sourceNatPrefixSum) (by fun_prop)).comp hj
  have he : (sourceNatPrefixSum ∘ (fun ω (j : Fin k) => ∑ i ∈ sourceNatGridBlock a j, X i ω)) =
      fun ω (i : Fin k) => sourceBernoulliCount X (a i.succ) ω := by
    funext ω i
    exact sourceNatGridBlock_sum_prefix a ha ha0 (fun l => X l ω) i
  rwa [he] at hp

theorem sourceIidBernoulli_floor_observation_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℕ) (hX : ∀ i, Measurable (X i))
    (p : ℕ → unitInterval) (n : ℕ)
    (hlaw : ∀ i, HasLaw (X i) (Ber(1, 0, p n)) P) (hind : iIndepFun X P)
    {k : ℕ} (t : Fin (k+1) → ℝ) (ht : Monotone t) (ht0 : t 0=0) :
    HasLaw (fun ω (i : Fin k) => sourceBernoulliCount X (sourceBernoulliFloorTime (t i.succ) n) ω)
      ((sourceBernoulliFiniteIncrementLaw t p n).map sourceNatPrefixSum) P := by
  have ha : Monotone (fun i => sourceBernoulliFloorTime (t i) n) :=
    fun i j hij => sourceBernoulliFloorTime_mono _ _ (ht hij) n
  have ha0 : sourceBernoulliFloorTime (t 0) n=0 := by simp [ht0, sourceBernoulliFloorTime]
  exact sourceIidBernoulli_grid_observation_law P X hX (p n) hlaw hind _ ha ha0

end ProSto.Poisson
