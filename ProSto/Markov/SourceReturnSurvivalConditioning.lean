import ProSto.Markov.SourcePreReturnOccupation
import ProSto.Markov.SourceMarkovActualEdgeSupport
import Mathlib.Probability.ConditionalProbability

/-! The survival event is in the observed past, and the exact event
conditionals in the stopped forward equation (French lines 1784–1804). -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

theorem return_survival_past (K : E → E → ℝ≥0∞) (hr : ∀ x, ∑' y,K x y=1)
    (x : E) (n : ℕ) :
    let A := {ω : ℕ → E | beforeReturnTime (actualFirstReturn x) n ω}
    A = ⋂ k ∈ Icc 1 n, {ω : ℕ → E | ω k ≠ x} ∧
      MeasurableSet[constructCmNaturalPathFiltration (E := E) n] A := by
  intro A
  have he : A = ⋂ k ∈ Icc 1 n, {ω : ℕ → E | ω k ≠ x} := by
    ext ω; simp only [A,mem_ofPred_eq,mem_iInter,mem_Icc,before_actualFirstReturn_iff]; tauto
  refine ⟨he,?_⟩; rw [he]
  apply MeasurableSet.iInter; intro k; apply MeasurableSet.iInter; intro hk
  have hm : Measurable[constructCmNaturalPathFiltration (E := E) n] (fun ω : ℕ → E => ω k) :=
    (sourceMarkovProcess_coordinate_adapted (finiteSetCanonicalSourceProcess K hr x) k).mono
      ((constructCmNaturalPathFiltration (E := E)).mono hk.2) le_rfl
  exact (hm (measurableSet_singleton x)).compl

/-- Event factors also hold at null histories. Conditional probabilities
alone are identified with the kernel at every occupied history. -/
theorem return_previous_state_slices (K : E → E → ℝ≥0∞) (hr : ∀ x, ∑' y,K x y=1)
    (x y : E) :
    let L := canonicalSourceLawFrom K hr x
    let P := L.measure
    let A := fun n => {ω : ℕ → E | beforeReturnTime (actualFirstReturn x) n ω}
    let C := fun n z => {ω : ℕ → E | ω n=z}
    let D := fun n z => A n ∩ C n z
    (∀ n : ℕ, P (A n ∩ C (n+1) y)=∑' z, P (D n z ∩ C (n+1) y)) ∧
    (∀ n z, P (D n z ∩ C (n+1) y)=P[C (n+1) y | D n z]*P (D n z) ∧
      P[C (n+1) y | D n z]*P (D n z)=P[C (n+1) y | C n z]*P (D n z) ∧
      P[C (n+1) y | C n z]*P (D n z)=K z y*P (D n z) ∧
      (P (D n z) ≠ 0 → P[C (n+1) y | D n z]=K z y)) ∧
    (∑' n, P (A n ∩ C (n+1) y))=∑' z, K z y * canonicalReturnOccupationWeight K hr x z := by
  intro L P A C D
  let := L.probability
  have hmC (n : ℕ) (z : E) : MeasurableSet (C n z) := (measurableSet_singleton z).preimage (measurable_pi_apply n)
  have hmD (n : ℕ) (z : E) : MeasurableSet (D n z) := (measurableSet_before_actualFirstReturn x n).inter (hmC n z)
  have slice (n : ℕ) (z : E) : P (D n z ∩ C (n+1) y) = K z y*P (D n z) := by
    have hh := sourceChain_actualFirstReturn_step L x (canonicalSourceLawFrom_initial_self K hr x) n z y
    have hset : D n z ∩ C (n+1) y = {ω | beforeReturnTime (actualFirstReturn x) n ω ∧ ω n=z ∧ ω (n+1)=y} := by ext ω; simp [D,C,A,and_assoc]
    rw [hset]; exact hh
  have plain (n : ℕ) (z : E) : P (C n z ∩ C (n+1) y)=K z y*P (C n z) :=
    sourceMarkovProcess_adjacent_joint (finiteSetCanonicalSourceProcess K hr x) n z y
  have per (n : ℕ) : P (A n ∩ C (n+1) y)=∑' z, P (D n z ∩ C (n+1) y) := by
    have hset : A n ∩ C (n+1) y=⋃ z, D n z ∩ C (n+1) y := by ext ω; simp [D,A,C]
    rw [hset]
    apply measure_iUnion
    · intro j k hjk; change Disjoint (D n j ∩ C (n+1) y) (D n k ∩ C (n+1) y); rw [Set.disjoint_left]; exact fun _ hj hk => hjk (hj.1.2.symm.trans hk.1.2)
    · exact fun z => (hmD n z).inter (hmC (n+1) y)
  refine ⟨per,fun n z => ?_,?_⟩
  · have condD := cond_mul_eq_inter (hmD n z) (C (n+1) y) P
    have condC := cond_mul_eq_inter (hmC n z) (C (n+1) y) P
    have fac := condD.trans (slice n z)
    have occupied {a b t : ℝ≥0∞} (h : a*t=b*t) (ht : t ≠ 0) (hf : t ≠ ⊤) : a=b := by
      have := congrArg (fun v => v*t⁻¹) h
      simpa only [mul_assoc,ENNReal.mul_inv_cancel ht hf,mul_one] using this
    have plainCond : P (D n z) ≠ 0 → P[C (n+1) y | C n z]=K z y := by
      intro hD
      have hC : P (C n z) ≠ 0 := fun hh => hD (measure_mono_null inter_subset_right hh)
      exact occupied (condC.trans (plain n z)) hC (measure_ne_top L.measure _)
    have hprod : P[C (n+1) y | C n z]*P (D n z)=K z y*P (D n z) := by
      by_cases hz : P (D n z)=0
      · simp [hz]
      · rw [plainCond hz]
    exact ⟨condD.symm,fac.trans hprod.symm,hprod,fun hD => occupied fac hD (measure_ne_top L.measure _)⟩
  · calc
      _ = ∑' n, ∑' z, P (D n z ∩ C (n+1) y) := tsum_congr per
      _ = ∑' z, ∑' n, P (D n z ∩ C (n+1) y) := ENNReal.tsum_comm
      _ = _ := by
        apply tsum_congr; intro z
        simp_rw [slice,ENNReal.tsum_mul_left]
        rw [show canonicalReturnOccupationWeight K hr x z = ∑' n,P (D n z) from meanVisits_eq_tsum_actualReturnKilledMarginal K hr x z]

/-- The archived diagonal null-event claim has an exception at the first
transition. At every later transition it is true already pathwise. -/
theorem archived_survival_diagonal_boundary (K : E → E → ℝ≥0∞) (hr : ∀ x, ∑' y,K x y=1) (x : E) :
    let P := (canonicalSourceLawFrom K hr x).measure
    (∀ z ≠ x, ∀ n : ℕ, {ω : ℕ → E | ω n=z ∧ ω n≠x}={ω | ω n=z}) ∧
    P {ω | ω 0=x ∧ beforeReturnTime (actualFirstReturn x) 0 ω}=1 ∧
    (∀ n : ℕ, 0<n → {ω : ℕ → E | ω n=x ∧ beforeReturnTime (actualFirstReturn x) n ω}=∅) := by
  intro P
  refine ⟨fun z hz n => by ext ω; simp; exact fun he h => hz (he.symm.trans h),?_,?_⟩
  · have hset : {ω : ℕ → E | ω 0=x ∧ beforeReturnTime (actualFirstReturn x) 0 ω}={ω | ω 0=x} := by
      ext ω; simp [before_actualFirstReturn_iff]; omega
    rw [hset]; exact ((canonicalSourceLawFrom K hr x).initial_atom x).trans (canonicalSourceLawFrom_initial_self K hr x)
  · intro n hn; ext ω; simp only [mem_ofPred_eq,notMem_empty,iff_false,not_and]
    intro he hb; exact (before_actualFirstReturn_iff x ω n).mp hb n hn le_rfl he
end ProSto.Markov
