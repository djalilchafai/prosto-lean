import ProSto.Poisson.SourcePoissonNaturalPast

/-! Arrival and count identities on a single full-measure event for iid exponential waits. -/
open MeasureTheory ProbabilityTheory Filter Set
noncomputable section
namespace ProSto.Poisson

/-- The source identities use all positive arrival indices, including an arrival at the upper
endpoint of the time interval. -/
def SourcePoissonArrivalCountIdentities (w : ℕ → ℝ) : Prop :=
  let T := sourcePoissonArrival w
  let N := sourcePoissonCount w
  T 0 = 0 ∧ (∀ n, T n = ∑ i ∈ Finset.range n, w i) ∧ StrictMono T ∧
  Tendsto T atTop atTop ∧ N 0=0 ∧ (∀ n, N (T n)=n) ∧
  ∀ t : ℝ, 0≤t →
    (T (N t)≤t ∧ t<T (N t+1)) ∧
    (∀ n, (N t=n ↔ T n≤t ∧ t<T (n+1)) ∧ (N t=n ↔ T n≤t ∧ ¬T (n+1)≤t)) ∧
    N t=sSup {n | T n≤t} ∧ N t=sInf {n | t<T (n+1)} ∧
    (N t:ℝ) = ∑' n, (if t∈Ico (T n) (T (n+1)) then (n:ℝ) else 0) ∧
    (N t:ℝ) = ∑' n : ℕ, (if t∈Ici (T (n+1)) then (1:ℝ) else 0) ∧
    (N t:ℝ) = ∑' n : ℕ, (if T (n+1)∈Icc 0 t then (1:ℝ) else 0) ∧
    {n : ℕ | 0<n ∧ T n∈Icc 0 t}.Finite ∧
    N t={n : ℕ | 0<n ∧ T n∈Icc 0 t}.ncard

theorem source_poisson_good_path_count_displays (w : ℕ → ℝ)
    (hw : ∀ i, 0<w i) (hunbounded : ∀ x : ℝ, ∃ n, x<sourcePoissonArrival w n) :
    SourcePoissonArrivalCountIdentities w := by
  let T := sourcePoissonArrival w
  let N := sourcePoissonCount w
  have m : StrictMono T := sourcePoissonArrival_strictMono w hw
  have t₀ : T 0=0 := by simp [T,sourcePoissonArrival]
  have onn (n) : 0≤T n := t₀ ▸ m.monotone (Nat.zero_le n)
  refine ⟨t₀,fun n => rfl,m,tendsto_atTop.mpr (fun b => ?_),sourcePoissonCount_zero w hw hunbounded,
    sourcePoissonCount_at_arrival w hw hunbounded,?_⟩
  · obtain ⟨k,hk⟩ := hunbounded b
    exact eventually_atTop.mpr ⟨k,fun n hn => hk.le.trans (m.monotone hn)⟩
  intro t ht
  let k := N t
  have bracket n := sourcePoissonCount_eq_iff_bracket w t ht hw hunbounded n
  have current : T k≤t ∧ t<T (k+1) := (bracket k).mp rfl
  have le (n) : T n≤t ↔ n≤k := by
    constructor
    · intro ha
      by_contra! hn
      exact current.2.not_ge ((m.monotone hn).trans ha)
    · intro hn
      exact (m.monotone hn).trans current.1
  have less (n) : t<T (n+1) ↔ k≤n := by
    rw [← not_le,le]; omega
  have seg (n) : t∈Ico (T n) (T (n+1)) ↔ n=k := by
    change (T n ≤ t ∧ t<T (n+1)) ↔ _
    rw [le,less,le_antisymm_iff]
  have ind (n) : t∈Ici (T (n+1)) ↔ n<k := le (n+1)
  have inside (n) : T n∈Icc 0 t ↔ n≤k := by simp [mem_Icc,onn,le]
  have seteq : {n : ℕ | 0<n ∧ T n∈Icc 0 t} = ↑(Finset.Icc 1 k) := by
    ext n
    simp [inside];omega
  have sum : (∑' n : ℕ, (if n<k then (1:ℝ) else 0)) = k := by
    rw [tsum_eq_sum (s:=Finset.range k) (fun n hn => ite_eq_right (by simpa using hn))]
    calc
      _ = ∑ _ ∈ Finset.range k, (1:ℝ) := Finset.sum_congr rfl fun n hn => ite_eq_left (Finset.mem_range.mp hn)
      _ = _ := by simp
  refine ⟨current,fun n => ⟨bracket n,by simpa using bracket n⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · have hg : IsGreatest {n : ℕ | T n ≤ t} k := ⟨current.1,fun n hn => (le n).mp hn⟩
    exact hg.csSup_eq.symm
  · have hg : IsLeast {n : ℕ | t<T (n+1)} k := ⟨current.2,fun n hn => (less n).mp hn⟩
    exact hg.csInf_eq.symm
  · change (k:ℝ) = ∑' n : ℕ, (if t∈Ico (T n) (T (n+1)) then (n:ℝ) else 0)
    simp_rw [seg]
    simp
  · change (k:ℝ) = ∑' n : ℕ, (if t∈Ici (T (n+1)) then (1:ℝ) else 0)
    simpa only [ind] using sum.symm
  · change (k:ℝ) = ∑' n : ℕ, (if T (n+1)∈Icc 0 t then (1:ℝ) else 0)
    simpa only [inside,Nat.succ_le_iff] using sum.symm
  · rw [seteq]
    exact Finset.finite_toSet _
  · rw [seteq,Set.ncard_coe_finset,Nat.card_Icc]
    change k = k+1-1
    omega

theorem source_poisson_iid_count_displays {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (E : ℕ → Ω → ℝ) (r : ℝ)
    (hr : 0<r) (hLaw : ∀ i, HasLaw (E i) (expMeasure r) μ) (hi : iIndepFun E μ) :
    ∀ᵐ ω ∂μ, SourcePoissonArrivalCountIdentities (fun i => E i ω) := by
  filter_upwards [sourcePoisson_clock_good_ae μ E r hr hLaw hi] with ω hω
  exact source_poisson_good_path_count_displays _ hω.1 hω.2

end ProSto.Poisson
