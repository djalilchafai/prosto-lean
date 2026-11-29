import ProSto.Markov.DirichletSourceExistence
import ProSto.Markov.ConstructCmCanonicalMarginals

/-! Archived distinction between a first hit and boundary occupancy at a
later deterministic time, French Markov lines 1532–1533. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

/-- In the deterministic two-state alternating chain, the first boundary
entrance from the interior is one almost surely. At every even time the
ordinary transition kernel instead places all its mass in the interior. -/
theorem archived_dirichlet_eventual_boundary_counterexample :
    let K := fun x y : Bool => if y = !x then (1 : ℝ≥0∞) else 0
    let D : Set Bool := {false}
    let B := sourceOuterBoundary K D
    ∃ hK : ∀ x, ∑' y, K x y = 1,
      B = {true} ∧ (∀ x ∈ D ∪ B, ∀ᵐ ω ∂homogeneousMarkovPathMeasure K hK x, sourcePathFirstHit B ω < ⊤) ∧
      (∀ᵐ ω ∂homogeneousMarkovPathMeasure K hK false, sourcePathFirstHit B ω = (1 : ℕ)) ∧
      (∀ k : ℕ, countableKernelPower K (2*k) false true = 0 ∧
        countableKernelPower K (2*k) false false = 1) ∧
      ¬ (∀ᶠ n : ℕ in atTop, 0 < countableKernelPower K n false true) := by
  intro K D B
  have row : ∀ x, ∑' y, K x y = 1 := by intro x; simp [K]
  have b : B = {true} := by
    ext y
    cases y <;> simp [B,D,sourceOuterBoundary,K]
  have first (x : Bool) : ∀ᵐ ω ∂homogeneousMarkovPathMeasure K row x, ω 0=x ∧ ω 1 = !x := by
    have h0 := sourceMarkovProcess_initial_point_ae (absorptionSourceProcess K row x) x rfl
    have h1 := sourceDirichlet_firstStep_atom K row x (!x)
    have hm : MeasurableSet {ω : ℕ → Bool | ω 1 = !x} :=
      (measurableSet_singleton _).preimage (measurable_pi_apply 1)
    have hp := (mem_ae_iff_prob_eq_one hm).mpr (by simpa [K] using h1)
    exact h0.and hp
  have hit : ∀ᵐ ω ∂homogeneousMarkovPathMeasure K row false, sourcePathFirstHit B ω = (1:ℕ) := by
    filter_upwards [first false] with ω hw
    apply (sourcePathFirstHit_eq_coe_iff _ _ 1).mpr
    refine ⟨by simp [b,hw.2],?_⟩
    intro k hk
    have : k=0 := by omega
    simp [this,b,hw.1]
  have succ (n : ℕ) (x y : Bool) :
      countableKernelPower K (n+1) x y = countableKernelPower K n x (!y) := by
    cases y <;> simp [countableKernelPower,countableKernelComp,K]
  have even (k : ℕ) (x y : Bool) :
      countableKernelPower K (2*k) x y = if x = y then 1 else 0 := by
    induction k with
    | zero => simp [countableKernelPower]
    | succ k ih => rw [Nat.mul_succ,show 2*k+2=(2*k+1)+1 by omega,succ,succ,Bool.not_not,ih]
  refine ⟨row,b,?_,hit,fun k => ⟨by simp [even],by simp [even]⟩,?_⟩
  · intro x _
    cases x with
    | false => exact hit.mono fun ω h => by simp [h]
    | true =>
      filter_upwards [first true] with ω hw
      have z : sourcePathFirstHit B ω = (0:ℕ) := (sourcePathFirstHit_eq_coe_iff _ _ 0).mpr
        ⟨by simp [b,hw.1],by simp⟩
      simp [z]
  · intro h
    obtain ⟨N,hN⟩ := eventually_atTop.mp h
    have := hN (2*N) (by omega)
    simp [even] at this

/-- Corrected occupancy conclusion. Almost-sure finite entrance guarantees a
positive boundary occupancy at some deterministic time. A strict upper
contraction of a maximum yields a contradiction only for positive maximum. -/
theorem archived_dirichlet_some_boundary_occupancy {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] [Countable E] [DecidableEq E]
    (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1) (x : E) (B : Set E)
    (hh : ∀ᵐ ω ∂homogeneousMarkovPathMeasure K hK x, sourcePathFirstHit B ω < ⊤) :
    (∃ n, ∃ y ∈ B, 0 < countableKernelPower K n x y) ∧
      (∀ M q : ℝ, 0 < M → q < 1 → ¬ M ≤ M*q) ∧
      (∀ q : ℝ, (0:ℝ) ≤ 0*q) := by
  refine ⟨?_,fun M q hM hq => not_le.mpr (by nlinarith [mul_lt_mul_of_pos_left hq hM]),by simp⟩
  by_contra! hn
  let P := homogeneousMarkovPathMeasure K hK x
  have havo (n : ℕ) (y : B) : ∀ᵐ ω ∂P, ω n ≠ y.val := by
    have hm : P {ω | ω n = y.val} = 0 := by
      dsimp only [P]
      rw [← sourceDirichlet_canonical_eq_IT,canonicalSourceLawFrom_marginal]
      exact nonpos_iff_eq_zero.mp (hn n y.val y.prop)
    exact ae_iff.mpr (by simpa using hm)
  obtain ⟨ω,hfinite,hno⟩ := (hh.and (ae_all_iff.mpr (fun n => ae_all_iff.mpr (havo n)))).exists
  obtain ⟨n,ht⟩ := WithTop.ne_top_iff_exists.mp hfinite.ne
  have hmem := ((sourcePathFirstHit_eq_coe_iff B ω n).mp ht.symm).1
  exact hno n ⟨ω n,hmem⟩ rfl

/-- Even arbitrarily late positive boundary occupation can fail. The path
0→1→2→2… leaves the singleton domain at the first step and never returns
to its outer boundary after that step. -/
theorem archived_dirichlet_no_late_boundary_visits :
    let step := fun x : Fin 3 => if x=0 then (1 : Fin 3) else 2
    let K := fun x y => if y = step x then (1 : ℝ≥0∞) else 0
    let B := sourceOuterBoundary K ({0} : Set (Fin 3))
    ∃ hK : ∀ x, ∑' y, K x y = 1, B = {1} ∧
      (∀ x ∈ ({0} : Set (Fin 3)) ∪ B, ∀ᵐ ω ∂homogeneousMarkovPathMeasure K hK x,
        sourcePathFirstHit B ω < ⊤) ∧
      countableKernelPower K 1 0 1 = 1 ∧ ∀ n : ℕ, 2 ≤ n → countableKernelPower K n 0 1 = 0 := by
  intro step K B
  have hr : ∀ x, ∑' y, K x y = 1 := by intro x; simp [K]
  have hB : B = {1} := by ext y; fin_cases y <;> simp [B,sourceOuterBoundary,K,step]
  have hz (n : ℕ) (x : Fin 3) : countableKernelPower K (n+1) x 0 = 0 := by
    change (∑' y, countableKernelPower K n x y * K y 0) = 0
    have he (y : Fin 3) : K y 0 = 0 := by fin_cases y <;> simp [K,step]
    simp [he]
  have ho (n : ℕ) (x : Fin 3) : countableKernelPower K (n+1) x 1 = countableKernelPower K n x 0 := by
    change (∑' y, countableKernelPower K n x y * K y 1) = _
    have he (y : Fin 3) : K y 1 = if y=0 then 1 else 0 := by fin_cases y <;> simp [K,step]
    simp [he,mul_ite]
  refine ⟨hr,hB,?_,by simpa [countableKernelPower] using ho 0 0,?_⟩
  · intro x hx
    rcases hx with h | h
    · have hx : x=0 := h
      subst x
      have h1 := sourceDirichlet_firstStep_atom K hr 0 1
      have hm : MeasurableSet {ω : ℕ → Fin 3 | ω 1 = 1} :=
        (measurableSet_singleton _).preimage (measurable_pi_apply 1)
      have hp := (mem_ae_iff_prob_eq_one hm).mpr (by simpa [K,step] using h1)
      filter_upwards [hp] with ω hω
      rw [lt_top_iff_ne_top,ne_eq,sourcePathFirstHit_eq_top_iff,not_not]
      exact ⟨1,hB ▸ hω⟩
    · have hx : x=1 := by simpa [hB] using h
      subst x
      filter_upwards [sourceMarkovProcess_initial_point_ae (absorptionSourceProcess K hr 1) 1 rfl] with ω hω
      rw [lt_top_iff_ne_top,ne_eq,sourcePathFirstHit_eq_top_iff,not_not]
      exact ⟨0,hB ▸ hω⟩
  · intro n hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show 2+k=(k+1)+1 by omega,ho,hz]

end ProSto.Markov
