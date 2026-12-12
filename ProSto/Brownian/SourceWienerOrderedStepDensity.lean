import ProSto.Brownian.WienerIntegralStepEvaluation
import Mathlib.Data.Finset.Sort

/-! The printed space of step functions on strictly ordered partitions
starting at zero is precisely the step subspace used for Wiener completion. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology InnerProductSpace
noncomputable section
namespace ProSto.Brownian

def sourceWienerPartitionIntegrand {n : ℕ} (u : Fin (n+1) → ℝ≥0) (a : Fin n → ℝ) :
    SourceWienerHilbert := ∑ i, a i • sourceWienerInterval (u i.castSucc) (u i.succ)

def sourceWienerOrderedSteps : Set SourceWienerHilbert :=
  {f | ∃ (n : ℕ) (u : Fin (n+1) → ℝ≥0), StrictMono u ∧ u 0 = 0 ∧
    ∃ a : Fin n → ℝ, sourceWienerPartitionIntegrand u a = f}

private lemma timeZero : sourceWienerTimeVector 0 = 0 := by
  apply norm_eq_zero.mp
  rw [norm_eq_sqrt_real_inner, sourceWienerTimeVector_inner]
  simp

theorem source_wiener_ordered_steps_eq_range :
    sourceWienerOrderedSteps = (sourceWienerStepIntegrand.range : Set SourceWienerHilbert) := by
  classical
  ext f
  constructor
  · rintro ⟨n, u, hu, _, a, rfl⟩
    have ht (t : ℝ≥0) : sourceWienerTimeVector t ∈ sourceWienerStepIntegrand.range :=
      ⟨Finsupp.single t 1, by simp [sourceWienerStepIntegrand]⟩
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    rw [sourceWienerInterval_eq_time_sub (hu.monotone (Fin.castSucc_le_succ i))]
    exact Submodule.sub_mem _ (ht _) (ht _)
  · rintro ⟨b, rfl⟩
    let S : Finset ℝ≥0 := insert 0 b.support
    have h0 : (0 : ℝ≥0) ∈ S := Finset.mem_insert_self _ _
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr ⟨0,h0⟩)
    let e : Fin (n+1) ≃o S := S.orderIsoOfFin hn
    let u := fun j : Fin (n+1) => (e j).val
    have hu : StrictMono u := fun _ _ h => e.strictMono h
    have hu0 : u 0 = 0 := by
      have h := hu.monotone (Fin.zero_le (e.symm ⟨0,h0⟩))
      simpa only [u,e.apply_symm_apply,nonpos_iff_eq_zero] using h
    let v := fun i : Fin n => sourceWienerInterval (u i.castSucc) (u i.succ)
    let V := Submodule.span ℝ (Set.range v)
    have hpre (j : Fin (n+1)) : sourceWienerTimeVector (u j) ∈ V := by
      induction j using Fin.induction with
      | zero => rw [hu0, timeZero]; exact V.zero_mem
      | succ i ih =>
        have hv : v i ∈ V := Submodule.subset_span ⟨i, rfl⟩
        have hsum := V.add_mem hv ih
        simpa only [v, sourceWienerInterval_eq_time_sub (hu.monotone (Fin.castSucc_le_succ i)),
          sub_add_cancel] using hsum
    have hb : sourceWienerStepIntegrand b ∈ V := by
      change ∑ t ∈ b.support, b t • sourceWienerTimeVector t ∈ V
      apply V.sum_mem
      intro t ht
      apply V.smul_mem
      simpa only [u, e.apply_symm_apply] using hpre (e.symm ⟨t, Finset.mem_insert_of_mem ht⟩)
    obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hb
    exact ⟨n, u, hu, hu0, a, ha⟩

theorem source_wiener_ordered_steps_dense : Dense sourceWienerOrderedSteps := by
  rw [source_wiener_ordered_steps_eq_range]
  exact sourceWienerStepIntegrand_dense

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P)

def sourceWienerPartitionSum {n : ℕ} (u : Fin (n+1) → ℝ≥0) (a : Fin n → ℝ) : Ω → ℝ :=
  fun ω => ∑ i, a i * (B (u i.succ) ω - B (u i.castSucc) ω)

theorem source_wiener_ordered_step_formula {n : ℕ} (u : Fin (n+1) → ℝ≥0) (hu : StrictMono u)
    (a : Fin n → ℝ) :
    (sourceWienerIntegral P B hB (sourceWienerPartitionIntegrand u a) : Ω → ℝ)
      =ᵐ[P] sourceWienerPartitionSum B u a :=
  sourceWienerIntegral_actual_step_formula P B hB Finset.univ a (fun i => u i.castSucc)
    (fun i => u i.succ) (fun i _ => hu.monotone (Fin.castSucc_le_succ i))

include hB in
theorem source_wiener_ordered_step_decomposition {n m : ℕ} (u : Fin (n+1) → ℝ≥0)
    (v : Fin (m+1) → ℝ≥0) (hu : StrictMono u) (hv : StrictMono v) (a : Fin n → ℝ) (b : Fin m → ℝ)
    (hsame : sourceWienerPartitionIntegrand u a = sourceWienerPartitionIntegrand v b) :
    sourceWienerPartitionSum B u a =ᵐ[P] sourceWienerPartitionSum B v b := by
  have h := source_wiener_ordered_step_formula P B hB u hu a
  rw [hsame] at h
  exact h.symm.trans (source_wiener_ordered_step_formula P B hB v hv b)

/-- The actual step-integral map is linear on the subspace just identified
with all strictly ordered finite partitions. -/
theorem source_wiener_ordered_step_linearity (f g : sourceWienerStepIntegrand.range) (c : ℝ) :
    sourceWienerStepIntegral P B hB (f+g) = sourceWienerStepIntegral P B hB f +
      sourceWienerStepIntegral P B hB g ∧
    sourceWienerStepIntegral P B hB (c • f) = c • sourceWienerStepIntegral P B hB f :=
  ⟨map_add _ _ _, map_smul _ _ _⟩

end ProSto.Brownian
