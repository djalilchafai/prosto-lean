import ProSto.Brownian.ItoSourceDisjointAtomProducts
import ProSto.Brownian.ItoSourceElementaryProcesses

/-! The actual square compensator of every finite adapted elementary Itô
process is an original-filtration L1 martingale, derived from the genuine
atom and disjoint-product identities. Coefficients require only L2. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
namespace ProSto.Brownian
noncomputable section

lemma itoSource_finite_sum_martingale
    {Ω ι : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} (s : Finset ι) (M : ι → ℝ≥0 → Ω → ℝ)
    (hM : ∀ i ∈ s, Martingale (M i) F P) :
    Martingale (fun t ω => ∑ i ∈ s, M i t ω) F P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using (martingale_const F P (0 : ℝ))
  | @insert i s hi ih =>
    have hMi := hM i (Finset.mem_insert_self i s)
    have hMs := ih (fun k hk => hM k (Finset.mem_insert_of_mem hk))
    convert hMi.add hMs using 1
    funext t ω
    simp only [Finset.sum_insert hi,Pi.add_apply]

def sourceItoElementaryCompensator {Ω : Type*} (τ : ℕ → ℝ≥0)
    (U : ℕ → Ω → ℝ) (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, (U i ω)^2*((min t (τ (i+1)) : ℝ≥0)-(min t (τ i) : ℝ≥0) : ℝ)

def sourceItoElementaryCompensatedSquare {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (τ : ℕ → ℝ≥0) (U : ℕ → Ω → ℝ) (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (itoSourceElementaryProcess B τ U n t ω)^2-sourceItoElementaryCompensator τ U n t ω

theorem sourceItoElementaryCompensatedSquare_martingale
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (τ : ℕ → ℝ≥0) (hτ : Monotone τ) (U : ℕ → Ω → ℝ)
    (hU : ∀ i, Measurable[F (τ i)] (U i)) (hU2 : ∀ i, MemLp (U i) 2 P) (n : ℕ) :
    Martingale (sourceItoElementaryCompensatedSquare (fun t ω => B t ω j) τ U n) F P := by
  induction n with
  | zero =>
    convert (martingale_const F P (0 : ℝ)) using 1
    funext t ω
    simp [sourceItoElementaryCompensatedSquare,sourceItoElementaryCompensator,itoSourceElementaryProcess]
  | succ n ih =>
    let M (i : ℕ) := itoSourceAtomProcess (fun t ω => B t ω j) (τ i) (τ (i+1)) (U i)
    have hcross : Martingale (fun t ω => ∑ i ∈ Finset.range n, M i t ω*M n t ω) F P := by
      apply itoSource_finite_sum_martingale
      intro i hi
      exact itoSource_disjoint_atom_product_martingale hB j (hτ (Nat.le_succ i))
        (hτ (Nat.succ_le_of_lt (Finset.mem_range.mp hi))) (hτ (Nat.le_succ n))
        (hU i) (hU2 i) (hU n) (hU2 n)
    have hatom := sourceItoAtomCompensatedSquare_martingale hB j (hτ (Nat.le_succ n)) (hU n) (hU2 n)
    have hh := (ih.add hatom).add (Martingale.smul (2 : ℝ) hcross)
    convert hh using 1
    funext t ω
    simp only [sourceItoElementaryCompensatedSquare,sourceItoElementaryCompensator,
      itoSourceElementaryProcess,sourceItoAtomCompensatedSquare,Finset.sum_range_succ,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    change ((∑ i ∈ Finset.range n, M i t ω)+M n t ω)^2-
      ((∑ i ∈ Finset.range n, (U i ω)^2*((min t (τ (i+1)) : ℝ≥0)-(min t (τ i) : ℝ≥0) : ℝ))+
        (U n ω)^2*((min t (τ (n+1)) : ℝ≥0)-(min t (τ n) : ℝ≥0) : ℝ)) = _
    rw [← Finset.sum_mul]
    ring

end
end ProSto.Brownian
