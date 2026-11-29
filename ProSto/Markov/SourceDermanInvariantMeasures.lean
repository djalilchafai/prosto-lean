import ProSto.Markov.SourceInvariantMeasureEquilibrium
import ProSto.Markov.DermanInvariantConeEmpty

/-! The full Derman example for arbitrary source probabilities pₓ and positive
infinite product, French lines 1689–1699. The index n labels p_(n+1). -/
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov

def sourceDermanKernel (p : ℕ → ℝ) : ℕ → ℕ → ℝ≥0∞
  | 0,y => if y=1 then 1 else 0
  | n+1,y => (if y=n+2 then ENNReal.ofReal (p n) else 0) +
      (if y=0 then ENNReal.ofReal (1-p n) else 0)

theorem derman_transition_and_irreducibility (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Ioo 0 1) :
    let K := sourceDermanKernel p
    K 0 1=1 ∧ (∀ n, K (n+1) (n+2)=ENNReal.ofReal (p n) ∧
      K (n+1) 0=ENNReal.ofReal (1-p n)) ∧ (∀ x, ∑' y, K x y=1) ∧
      ∀ x y, ∃ n : ℕ, 0<n ∧ 0<countableKernelPower K n x y := by
  intro K
  have hi (n : ℕ) : K (n+1) (n+2)=ENNReal.ofReal (p n) ∧ K (n+1) 0=ENNReal.ofReal (1-p n) := by
    simp [K,sourceDermanKernel]
  refine ⟨by simp [K,sourceDermanKernel],hi,?_,?_⟩
  · intro x
    cases x with
    | zero => simp [K,sourceDermanKernel]
    | succ n =>
      simp [K,sourceDermanKernel,ENNReal.tsum_add,←ENNReal.ofReal_add (hp n).1.le (sub_nonneg.mpr (hp n).2.le)]
  · apply naturalResetUpward_irreducible
    · intro x
      cases x with
      | zero => simp [K,sourceDermanKernel]
      | succ n => exact (hi n).1 ▸ ENNReal.ofReal_pos.mpr (hp n).1
    · intro x hx
      cases x with
      | zero => omega
      | succ n => rw [(hi n).2]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (hp n).2)

private theorem derman_singleton_balances (p : ℕ → ℝ) (μ : Measure ℕ)
    (h : InvariantENNWeight (sourceDermanKernel p) (fun n => μ {n})) :
    μ {1}=μ {0} ∧ (∀ n, μ {n+2}=ENNReal.ofReal (p n)*μ {n+1}) ∧
    μ {0}=∑' n : ℕ, ENNReal.ofReal (1-p n)*μ {n+1} := by
  have one (x : ℕ) : sourceDermanKernel p x 1=if x=0 then 1 else 0 := by
    cases x <;> simp [sourceDermanKernel]
  have h0 := (h 1).symm
  simp_rw [one,ite_mul,one_mul,zero_mul] at h0
  refine ⟨by simpa only [tsum_ite_eq] using h0,?_,?_⟩
  · intro n
    have two (x : ℕ) : sourceDermanKernel p x (n+2)=if x=n+1 then ENNReal.ofReal (p n) else 0 := by
      cases x with
      | zero => simp [sourceDermanKernel,show n+2 ≠ 1 by omega]
      | succ k =>
        by_cases he : k=n
        · subst k; simp [sourceDermanKernel]
        · simp [sourceDermanKernel,he,Ne.symm he]
    have hs := (h (n+2)).symm
    simp_rw [two,ite_mul,zero_mul] at hs
    simpa only [tsum_ite_eq] using hs
  · have hz := (h 0).symm
    rw [tsum_eq_zero_add' ENNReal.summable] at hz
    simpa [sourceDermanKernel] using hz

/-- The archived balance at state one also identifies the sole incoming edge. -/
theorem derman_one_only_predecessor (p : ℕ → ℝ) (μ : Measure ℕ)
    (h : InvariantENNWeight (sourceDermanKernel p) (fun n => μ {n})) :
    μ {1}=μ {0} ∧ ∀ x, 0<sourceDermanKernel p x 1 ↔ x=0 := by
  exact ⟨(derman_singleton_balances p μ h).1,fun x => by cases x <;> simp [sourceDermanKernel]⟩

/-- Product recursion, both infinite reset sums, telescoping and the
limiting positive-product obstruction for arbitrary locally finite weights. -/
theorem derman_invariant_reset_series (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Ioo 0 1)
    (L : ℝ) (hL : Tendsto (fun n => ∏ j ∈ Finset.range n, p j) atTop (𝓝 L))
    (μ : Measure ℕ) (hf : ∀ n : ℕ, μ {n} ≠ ⊤)
    (h : InvariantENNWeight (sourceDermanKernel p) (fun n => μ {n})) :
    let v := fun n : ℕ => (μ {n}).toReal
    (∀ n, v (n+2)=v (n+1)*p n) ∧
    (∀ n, v (n+1)=v 1*∏ j ∈ Finset.range n, p j) ∧
    HasSum (fun n => v (n+1)*(1-p n)) (v 1) ∧
    HasSum (fun n => v (n+1)-v (n+2)) (v 1) ∧
    Tendsto (fun n => v (n+1)) atTop (𝓝 (v 1*L)) ∧
    v 1=v 1-v 1*L := by
  intro v
  obtain ⟨hone,hs,hz⟩ := derman_singleton_balances p μ h
  have hstep (n : ℕ) : v (n+2)=v (n+1)*p n := by
    dsimp [v]; rw [hs,ENNReal.toReal_mul,ENNReal.toReal_ofReal (hp n).1.le,mul_comm]
  have prod (n : ℕ) : v (n+1)=v 1*∏ j ∈ Finset.range n, p j := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.prod_range_succ,show n+1+1=n+2 by omega,hstep,ih,mul_assoc]
  let reset := fun n : ℕ => ENNReal.ofReal (1-p n)*μ {n+1}
  have he : (∑' n, reset n)=μ {1} := hz.symm.trans hone.symm
  have hfin : (∑' n,reset n) ≠ ⊤ := he ▸ hf 1
  have hsum := ENNReal.hasSum_toReal hfin
  have hreset : HasSum (fun n => v (n+1)*(1-p n)) (v 1) := by
    convert hsum using 1
    · funext n; dsimp [v,reset]; rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (sub_nonneg.mpr (hp n).2.le),mul_comm]
    · rw [← ENNReal.tsum_toReal_eq (fun n => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf (n+1))),he]
  have hdif : HasSum (fun n => v (n+1)-v (n+2)) (v 1) := by
    convert hreset using 1
    funext n; rw [hstep]; ring
  have lim : Tendsto (fun n => v (n+1)) atTop (𝓝 (v 1*L)) := by
    exact ((tendsto_const_nhds (x := v 1)).mul hL).congr (fun n => (prod n).symm)
  have tel (n : ℕ) : (∑ k ∈ Finset.range n, (v (k+1)-v (k+2)))=v 1-v (n+1) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,ih]; ring
  refine ⟨hstep,prod,hreset,hdif,lim,?_⟩
  have sums := hdif.tendsto_sum_nat
  simp only [tel] at sums
  exact tendsto_nhds_unique sums (tendsto_const_nhds.sub lim)

theorem derman_no_invariant_measure (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Ioo 0 1)
    (L : ℝ) (hL : Tendsto (fun n => ∏ j ∈ Finset.range n, p j) atTop (𝓝 L)) (hpos : 0<L) :
    ¬ ∃ μ : Measure ℕ, chapterInvariantMeasure (sourceDermanKernel p) μ := by
  rintro ⟨μ,hμ⟩
  have he := (derman_invariant_reset_series p hp L hL μ hμ.2.1 hμ.2.2).2.2.2.2.2
  have hv : ∃ z : ℕ, 0 < μ {z} := by
    by_contra! hz
    exact hμ.1 (Measure.ext_of_singleton (fun n => by simpa using nonpos_iff_eq_zero.mp (hz n)))
  have h1 := invariantENNWeight_pos_of_irreducible _ _ hμ.2.2 hv (derman_transition_and_irreducibility p hp).2.2.2 1
  have h1r := ENNReal.toReal_pos h1.ne' (hμ.2.1 1)
  dsimp at he
  linarith [mul_pos h1r hpos]
end ProSto.Markov
