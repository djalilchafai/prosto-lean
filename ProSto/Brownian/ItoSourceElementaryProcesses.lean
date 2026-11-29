import ProSto.Brownian.ItoSourceElementaryAtomMartingale
import ProSto.Brownian.ItoSourceElementaryProductEnergy

/-! Actual finite elementary Itô processes: adapted L2 martingales with
AE continuous paths and the genuine time×probability terminal isometry.
This is the elementary stage, not a completed general integral. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology BigOperators
namespace ProSto.Brownian
noncomputable section

def itoSourceElementaryProcess {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (τ : ℕ → ℝ≥0) (U : ℕ → Ω → ℝ) (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, itoSourceAtomProcess B (τ i) (τ (i+1)) (U i) t ω

lemma itoSourceElementaryProcess_zero {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (τ : ℕ → ℝ≥0) (U : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    itoSourceElementaryProcess B τ U n 0 ω = 0 := by
  simp [itoSourceElementaryProcess, itoSourceAtomProcess]

lemma itoSourceElementaryProcess_terminal {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (τ : ℕ → ℝ≥0) (hτ : Monotone τ) (U : ℕ → Ω → ℝ) (n : ℕ) :
    itoSourceElementaryProcess B τ U n (τ n) = itoSourceElementarySum B τ U n := by
  funext ω
  apply Finset.sum_congr rfl
  intro i hi
  exact congrFun (itoSourceAtomProcess_after B (hτ (Nat.le_succ i))
    (hτ (Nat.succ_le_of_lt (Finset.mem_range.mp hi))) (U i)) ω

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}

lemma itoSourceElementaryProcess_memLp
    (hB : IsSourceFilteredBrownianFromStart d P F B)
    (j : Fin d) (τ : ℕ → ℝ≥0) (hτ : Monotone τ)
    (U : ℕ → Ω → ℝ) (hU : ∀ i, Measurable[F (τ i)] (U i))
    (hU2 : ∀ i, MemLp (U i) 2 P) (n : ℕ) (t : ℝ≥0) :
    MemLp (itoSourceElementaryProcess (fun t ω => B t ω j) τ U n t) 2 P := by
  induction n with
  | zero =>
      convert (memLp_const (0 : ℝ) : MemLp (fun _ : Ω => (0 : ℝ)) 2 P) using 1
      funext ω
      simp [itoSourceElementaryProcess]
  | succ n ih =>
      have hd := itoSourceAtomProcess_memLp hB j (hτ (Nat.le_succ n)) (hU n) (hU2 n) t
      convert ih.add hd using 1
      funext ω
      simp [itoSourceElementaryProcess, Finset.sum_range_succ]

lemma itoSourceElementaryProcess_martingale
    (hB : IsSourceFilteredBrownianFromStart d P F B)
    (j : Fin d) (τ : ℕ → ℝ≥0) (hτ : Monotone τ)
    (U : ℕ → Ω → ℝ) (hU : ∀ i, Measurable[F (τ i)] (U i))
    (hU2 : ∀ i, MemLp (U i) 2 P) (n : ℕ) :
    Martingale (itoSourceElementaryProcess (fun t ω => B t ω j) τ U n) F P := by
  induction n with
  | zero =>
      convert (martingale_const F P (0 : ℝ)) using 1
      funext t ω
      simp [itoSourceElementaryProcess]
  | succ n ih =>
      have hd := itoSourceAtomProcess_martingale hB j (hτ (Nat.le_succ n)) (hU n) (hU2 n)
      convert ih.add hd using 1
      funext t ω
      simp [itoSourceElementaryProcess, Finset.sum_range_succ]

lemma itoSourceElementaryProcess_continuous_ae
    (hB : IsSourceFilteredBrownianFromStart d P F B)
    (j : Fin d) (τ : ℕ → ℝ≥0) (U : ℕ → Ω → ℝ) (n : ℕ) :
    ∀ᵐ ω ∂P, Continuous (fun t => itoSourceElementaryProcess (fun t ω => B t ω j) τ U n t ω) := by
  have hc := ae_all_iff.mpr fun i : ℕ => itoSourceAtomProcess_continuous_ae hB j (τ i) (τ (i+1)) (U i)
  filter_upwards [hc] with ω hω
  exact continuous_finsetSum _ fun i hi => hω i

/-- All elementary-process conclusions are derived from the original
filtered Brownian model and actual adapted L2 coefficients. -/
theorem itoSourceElementaryProcess_full_elementary
    (hB : IsSourceFilteredBrownianFromStart d P F B)
    (j : Fin d) (τ : ℕ → ℝ≥0) (hτ : Monotone τ)
    (U : ℕ → Ω → ℝ) (hU : ∀ i, Measurable[F (τ i)] (U i))
    (hU2 : ∀ i, MemLp (U i) 2 P) (n : ℕ) :
    Martingale (itoSourceElementaryProcess (fun t ω => B t ω j) τ U n) F P ∧
    (∀ t, MemLp (itoSourceElementaryProcess (fun t ω => B t ω j) τ U n t) 2 P) ∧
    (∀ᵐ ω ∂P, Continuous (fun t => itoSourceElementaryProcess (fun t ω => B t ω j) τ U n t ω)) ∧
    (∀ ω, itoSourceElementaryProcess (fun t ω => B t ω j) τ U n 0 ω = 0) ∧
    (∫ ω, (itoSourceElementaryProcess (fun t ω => B t ω j) τ U n (τ n) ω)^2 ∂P) =
      ∫ q : ℝ × Ω, (itoSourceElementaryIntegrand τ U n q.1 q.2)^2
        ∂(volume : Measure ℝ).prod P := by
  refine ⟨itoSourceElementaryProcess_martingale hB j τ hτ U hU hU2 n,
    itoSourceElementaryProcess_memLp hB j τ hτ U hU hU2 n,
    itoSourceElementaryProcess_continuous_ae hB j τ U n,
    itoSourceElementaryProcess_zero _ τ U n, ?_⟩
  rw [itoSourceElementaryProcess_terminal _ τ hτ U n]
  exact itoSourceElementarySum_product_isometry hB j τ hτ U hU hU2 n

end
end ProSto.Brownian
