import ProSto.Poisson.BernoulliPoissonSourcePoissonObservationLaw

/-! Full `th:ber-poi`, ch-poisson.tex1077–1103: actual original Bernoulli
processes, under only (n+1)p_n→rate>0, converge in every finite-dimensional
law to the actual iid-waiting PPS. The underlying probability space may
even vary with n; no independence between the approximating processes is
assumed. Source n>=1 is array index n-1. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ProbabilityTheory
set_option linter.style.haveILetI false
noncomputable section
namespace ProSto.Poisson

theorem bernoulli_poisson_grid_full_source
    {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)]
    (Pn : ∀ n, Measure (Ωn n)) [∀ n, IsProbabilityMeasure (Pn n)]
    (X : ∀ n, ℕ → Ωn n → ℕ) (hX : ∀ n i, Measurable (X n i))
    (p : ℕ → unitInterval)
    (hXlaw : ∀ n i, HasLaw (X n i) (Ber(1, 0, p n)) (Pn n))
    (hXi : ∀ n, iIndepFun (X n) (Pn n))
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i)) (rate : ℝ) (hr : 0 < rate)
    (hElaw : ∀ i, HasLaw (E i) (expMeasure rate) Q) (hEi : iIndepFun E Q)
    (hp : Tendsto (fun n : ℕ => ((n : ℝ)+1)*(p n : ℝ)) atTop (𝓝 rate))
    {k : ℕ} (t : Fin (k+1) → ℝ) (ht0 : t 0=0) (ht : Monotone t) :
    Tendsto (fun n => ((Pn n).map (fun ω (i : Fin k) =>
      sourceBernoulliCount (X n) (sourceBernoulliFloorTime (t i.succ) n) ω)).toProbabilityMeasure)
      atTop (𝓝 (Q.map (sourcePoissonObservationVector E t)).toProbabilityMeasure) := by
  have hlim := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (fun n => (sourceBernoulliFiniteIncrementLaw t p n).toProbabilityMeasure)
    (sourcePoissonFiniteIncrementLaw t rate).toProbabilityMeasure
    (sourceBernoulliPoisson_finite_increment_limit t ht0 ht p rate hr hp)
    (f := sourceNatPrefixSum) continuous_of_discreteTopology
  have hn (n : ℕ) : ((Pn n).map (fun ω (i : Fin k) =>
      sourceBernoulliCount (X n) (sourceBernoulliFloorTime (t i.succ) n) ω)).toProbabilityMeasure =
      ((sourceBernoulliFiniteIncrementLaw t p n).toProbabilityMeasure).map sourceNatPrefixSum := by
    apply Subtype.ext
    exact (sourceIidBernoulli_floor_observation_law (Pn n) (X n) (hX n) p n
      (hXlaw n) (hXi n) t ht ht0).map_eq
  have hq : (Q.map (sourcePoissonObservationVector E t)).toProbabilityMeasure =
      ((sourcePoissonFiniteIncrementLaw t rate).toProbabilityMeasure).map sourceNatPrefixSum := by
    apply Subtype.ext
    exact (sourcePoisson_grid_observation_law Q E hE rate hr hElaw hEi t ht ht0).map_eq
  have heq : (fun n => ((Pn n).map (fun ω (i : Fin k) =>
      sourceBernoulliCount (X n) (sourceBernoulliFloorTime (t i.succ) n) ω)).toProbabilityMeasure) =
      fun n => ((sourceBernoulliFiniteIncrementLaw t p n).toProbabilityMeasure).map sourceNatPrefixSum :=
    funext hn
  rw [heq, hq]
  exact hlim

def sourceBernoulliObservationGrid {k : ℕ} (t : Fin k → ℝ) : Fin (k+1) → ℝ := Fin.cases 0 t

theorem sourceBernoulliObservationGrid_mono {k : ℕ} (t : Fin k → ℝ)
    (ht0 : ∀ i, 0 ≤ t i) (ht : Monotone t) : Monotone (sourceBernoulliObservationGrid t) := by
  intro i j hij
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact le_rfl
    | succ j => exact ht0 j
  | succ i =>
    cases j using Fin.cases with
    | zero => exact False.elim (Nat.not_succ_le_zero i.val hij)
    | succ j => exact ht (Fin.succ_le_succ_iff.mp hij)

/-- Literal observation times t_1<=...<=t_k, with no added zero observation
or coupling assumption on the original Bernoulli processes. -/
theorem bernoulli_poisson_full_source_theorem
    {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)]
    (Pn : ∀ n, Measure (Ωn n)) [∀ n, IsProbabilityMeasure (Pn n)]
    (X : ∀ n, ℕ → Ωn n → ℕ) (hX : ∀ n i, Measurable (X n i))
    (p : ℕ → unitInterval)
    (hXlaw : ∀ n i, HasLaw (X n i) (Ber(1, 0, p n)) (Pn n))
    (hXi : ∀ n, iIndepFun (X n) (Pn n))
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i)) (rate : ℝ) (hr : 0 < rate)
    (hElaw : ∀ i, HasLaw (E i) (expMeasure rate) Q) (hEi : iIndepFun E Q)
    (hp : Tendsto (fun n : ℕ => ((n : ℝ)+1)*(p n : ℝ)) atTop (𝓝 rate))
    {k : ℕ} (t : Fin k → ℝ) (ht0 : ∀ i, 0 ≤ t i) (ht : Monotone t) :
    Tendsto (fun n => ((Pn n).map (fun ω (i : Fin k) =>
      sourceBernoulliCount (X n) (sourceBernoulliFloorTime (t i) n) ω)).toProbabilityMeasure)
      atTop (𝓝 (Q.map (fun ω (i : Fin k) => sourcePoissonCount (fun l => E l ω) (t i))).toProbabilityMeasure) := by
  have h := bernoulli_poisson_grid_full_source Pn X hX p hXlaw hXi Q E hE rate hr hElaw hEi hp
    (sourceBernoulliObservationGrid t) rfl (sourceBernoulliObservationGrid_mono t ht0 ht)
  have he : sourcePoissonObservationVector E (sourceBernoulliObservationGrid t) =
      fun ω (i : Fin k) => sourcePoissonCount (fun l => E l ω) (t i) := by
    funext ω i
    rfl
  rw [he] at h
  simpa only [sourceBernoulliObservationGrid, Fin.cases_succ] using h

end ProSto.Poisson
