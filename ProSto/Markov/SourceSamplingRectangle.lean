import ProSto.Markov.SourceLongTimeReplicaSampling

/-! Finite time-by-replica rectangles for the two sampling directions. -/
open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov

def replicaMean (m : ℕ) (v : ℕ → ℝ) : ℝ := (∑ j ∈ Finset.range m,v j)/m

private lemma finite_mean_limit (l : ℕ) (u : ℕ → ℕ → ℝ) (v : ℕ → ℝ)
    (h : ∀ j, Tendsto (u j) atTop (𝓝 (v j))) :
    Tendsto (fun n => replicaMean l (fun j => u j n)) atTop (𝓝 (replicaMean l v)) :=
  (tendsto_finsetSum (Finset.range l) (fun j _ => h j)).div_const _

private lemma mean_const (l : ℕ) (hl : 0<l) (c : ℝ) : replicaMean l (fun _ => c)=c := by
  have h : (l:ℝ)≠0 := by exact_mod_cast hl.ne'
  simp [replicaMean,h]

variable {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Countable E]
  [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

theorem original_time_replica_rectangle (S : SourceMarkovProcess Ω E) (K : E → E → ℝ)
    (hn : ∀ x y,0≤K x y) (hr : ∀ x,∑' y,K x y=1) (hi : RealKernelIrreducible K)
    (z : E) (aper : sourceKernelPeriod K z=1) (sk : S.transition=realKernelENN K)
    (μ : Measure E) [IsProbabilityMeasure μ] (inv : InvariantENNWeight (realKernelENN K) (fun x => μ {x}))
    (P : Measure Ω') [IsProbabilityMeasure P] (W : ℕ → Ω' → ℕ → E) (meas : ∀ j, Measurable (W j))
    (law : ∀ j,P.map (W j)=S.measure.map S.trajectory) (ind : iIndepFun W P) :
    let ℓ := fun n => S.measure.map (fun ω => S.trajectory ω n)
    ∀ᵐ ω ∂P, ∀ x, let A := fun j n => if W j ω n=x then (1:ℝ) else 0
      (∀ m : ℕ, 0 < m → Tendsto (fun L => replicaMean m (fun j => replicaMean L (A j))) atTop (𝓝 (μ {x}).toReal)) ∧
      (∀ B L, Tendsto (fun m => replicaMean L (fun t => replicaMean m (fun j => A j (B+t))))
        atTop (𝓝 (replicaMean L (fun t => (ℓ (B+t) {x}).toReal)))) ∧
      (∀ L, 0<L → Tendsto (fun B => replicaMean L (fun t => (ℓ (B+t) {x}).toReal))
        atTop (𝓝 (μ {x}).toReal)) := by
  intro ℓ
  obtain ⟨long,obs⟩ := long_time_independent_replica_sampling S K hn hr hi z aper sk μ inv P W meas law ind
  filter_upwards [obs] with ω ho
  intro x A
  refine ⟨?_,fun B L => finite_mean_limit L _ _ (fun t => ho.2 (B+t) x),?_⟩
  · intro m hm
    rw [←mean_const m hm (μ {x}).toReal]
    apply finite_mean_limit
    intro j
    simpa [replicaMean,A,singletonVisitCount,Nat.cast_ite] using ho.1 j x
  · intro L hL
    rw [←mean_const L hL (μ {x}).toReal]
    exact finite_mean_limit L _ _ (fun t => (long x).comp (tendsto_add_atTop_nat t))

end ProSto.Markov
