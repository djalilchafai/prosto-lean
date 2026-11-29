import ProSto.Markov.KernelPowerGreenCommunication

/-! The source communication relation, including its explicit equality case.
No positive self-return or irreducibility is built into reflexivity. -/
open Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [DecidableEq E]

/-- Source x→y means a strictly positive-time kernel power is positive. -/
def sourceKernelLeads (K : E → E → ℝ≥0∞) (x y : E) : Prop :=
  ∃ n : ℕ, 0<n ∧ 0<countableKernelPower K n x y

/-- Equality is included even when there is no positive-time self-return. -/
def sourceKernelCommunicates (K : E → E → ℝ≥0∞) (x y : E) : Prop :=
  x=y ∨ (sourceKernelLeads K x y ∧ sourceKernelLeads K y x)

theorem sourceKernelLeads_trans (K : E → E → ℝ≥0∞) {x y z : E}
    (hxy : sourceKernelLeads K x y) (hyz : sourceKernelLeads K y z) :
    sourceKernelLeads K x z := by
  obtain ⟨n,hn,hxy⟩ := hxy
  obtain ⟨m,hm,hyz⟩ := hyz
  refine ⟨n+m,by omega,?_⟩
  rw [greenCountableKernelPower_add]
  change 0 < ∑' w,countableKernelPower K n x w*countableKernelPower K m w z
  exact (pos_iff_ne_zero.mpr (mul_ne_zero (ne_of_gt hxy) (ne_of_gt hyz))).trans_le (ENNReal.le_tsum (f:=fun w =>
    countableKernelPower K n x w*countableKernelPower K m w z) y)

theorem sourceKernelCommunicates_refl (K : E → E → ℝ≥0∞) (x : E) :
    sourceKernelCommunicates K x x := Or.inl rfl

theorem sourceKernelCommunicates_symm (K : E → E → ℝ≥0∞) {x y : E}
    (h : sourceKernelCommunicates K x y) : sourceKernelCommunicates K y x := by
  rcases h with h|⟨hxy,hyx⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨hyx,hxy⟩

theorem sourceKernelCommunicates_trans (K : E → E → ℝ≥0∞) {x y z : E}
    (hxy : sourceKernelCommunicates K x y) (hyz : sourceKernelCommunicates K y z) :
    sourceKernelCommunicates K x z := by
  rcases hxy with rfl|⟨hxy,hyx⟩
  · exact hyz
  rcases hyz with rfl|⟨hyz,hzy⟩
  · exact Or.inr ⟨hxy,hyx⟩
  exact Or.inr ⟨sourceKernelLeads_trans K hxy hyz,sourceKernelLeads_trans K hzy hyx⟩

/-- Actual equivalence relation from the source power definition. -/
def sourceCommunicationSetoid (K : E → E → ℝ≥0∞) : Setoid E where
  r := sourceKernelCommunicates K
  iseqv := ⟨sourceKernelCommunicates_refl K,@sourceKernelCommunicates_symm _ _ K,
    @sourceKernelCommunicates_trans _ _ K⟩

/-- Its literal equivalence class. -/
def sourceCommunicationClass (K : E → E → ℝ≥0∞) (x : E) : Set E :=
  {y | sourceKernelCommunicates K x y}

theorem sourceCommunicationClass_self (K : E → E → ℝ≥0∞) (x : E) :
    x∈sourceCommunicationClass K x := sourceKernelCommunicates_refl K x

theorem sourceCommunicationClass_eq_iff (K : E → E → ℝ≥0∞) (x y : E) :
    sourceCommunicationClass K x=sourceCommunicationClass K y ↔ sourceKernelCommunicates K x y := by
  constructor
  · intro h
    have hy : y∈sourceCommunicationClass K x := by
      rw [h]
      exact sourceCommunicationClass_self K y
    exact hy
  · intro h
    ext z
    exact ⟨fun hx => sourceKernelCommunicates_trans K (sourceKernelCommunicates_symm K h) hx,
      fun hy => sourceKernelCommunicates_trans K h hy⟩

/-- These classes cover the state space and any two are equal or disjoint. -/
theorem sourceCommunicationClass_partition (K : E → E → ℝ≥0∞) :
    (⋃ x,sourceCommunicationClass K x)=Set.univ ∧
      ∀ x y, sourceCommunicationClass K x=sourceCommunicationClass K y ∨
        Disjoint (sourceCommunicationClass K x) (sourceCommunicationClass K y) := by
  constructor
  · ext x
    simp only [Set.mem_iUnion,Set.mem_univ,iff_true]
    exact ⟨x,sourceCommunicationClass_self K x⟩
  · intro x y
    by_cases h : sourceKernelCommunicates K x y
    · exact Or.inl ((sourceCommunicationClass_eq_iff K x y).mpr h)
    · right
      apply Set.disjoint_left.mpr
      intro z hx hy
      exact h (sourceKernelCommunicates_trans K hx (sourceKernelCommunicates_symm K hy))

end ProSto.Markov
