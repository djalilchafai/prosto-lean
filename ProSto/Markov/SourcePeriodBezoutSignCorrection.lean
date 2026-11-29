import ProSto.Markov.SourceModuloCyclePeriod
import ProSto.Markov.PeriodSourceGcd

/-! An unshifted negative Bézout sum may be zero. A common positive return
makes both sums genuine positive returns and preserves their difference. -/
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [DecidableEq E]

theorem period_raw_negative_part_counterexample :
    let K := fun a b : ZMod 1 => (moduloCycleMatrix 1 a b).toReal
    let times := fun _ : Fin 1 => (1 : ℕ)
    let coeff := fun _ : Fin 1 => (1 : ℤ)
    (∀ i, times i ∈ PositiveRealReturnTime K 0) ∧
    (∑ i, (times i : ℤ)*coeff i) = (sourceKernelPeriod K 0 : ℤ) ∧
    (∑ i, returnCoeffPositive (coeff i)*times i) ∈ PositiveRealReturnTime K 0 ∧
    (∑ i, returnCoeffNegative (coeff i)*times i) = 0 ∧
    (∑ i, returnCoeffNegative (coeff i)*times i) ∉ PositiveRealReturnTime K 0 := by
  intro K times coeff
  obtain ⟨mem,hd⟩ := moduloCycle_exact_period 1 0
  simp [K,times,coeff,mem,hd,returnCoeffPositive,returnCoeffNegative]

theorem period_bezout_positive_common_shift (K : E → E → ℝ) (hk : ∀ x y,0≤K x y)
    (hr : ∀ x, ∑' y,K x y=1) (x : E) (F : Finset ℕ) (times : ℕ → ℕ)
    (coeff : ℕ → ℤ) (ht : ∀ j ∈ F, times j ∈ PositiveRealReturnTime K x)
    (hb : (sourceKernelPeriod K x : ℤ) = ∑ j ∈ F,(times j:ℤ)*coeff j)
    (t : ℕ) (hret : t ∈ PositiveRealReturnTime K x) :
    let D := PositiveRealReturnTime K x
    let pos := ∑ j ∈ F, returnCoeffPositive (coeff j)*times j
    let neg := ∑ j ∈ F, returnCoeffNegative (coeff j)*times j
    (sourceKernelPeriod K x : ℤ) = (pos:ℤ)-(neg:ℤ) ∧
    (pos=0 ∨ pos∈D) ∧ (neg=0 ∨ neg∈D) ∧
    pos+t∈D ∧ neg+t∈D ∧ 0<neg+t ∧ pos+t=sourceKernelPeriod K x+(neg+t) := by
  intro D pos neg
  have hadd {a b : ℕ} (ha : a∈D) (hb : b∈D) : a+b∈D :=
    positiveRealReturnTime_add_closed K hk hr x ha hb
  let M : AddSubmonoid ℕ :=
    { carrier := {n | n=0 ∨ n∈D}
      zero_mem' := Or.inl rfl
      add_mem' := by
        rintro a b (rfl|ha) (rfl|hb) <;> simp_all [hadd] }
  have sums (u : ℕ → ℕ) : ∑ j ∈ F,u j * times j ∈ M :=
    M.sum_mem (fun j hj => by simpa [nsmul_eq_mul] using M.nsmul_mem (Or.inr (ht j hj) : times j ∈ M) (u j))
  have hp : pos=0 ∨ pos∈D := sums _
  have hn : neg=0 ∨ neg∈D := sums _
  have decomp : (sourceKernelPeriod K x : ℤ) = (pos:ℤ)-(neg:ℤ) := by
    rw [hb]
    dsimp [pos,neg]
    push_cast
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have hs := returnCoeff_split (coeff j)
    linear_combination -(times j:ℤ)*hs
  refine ⟨decomp,hp,hn,?_,?_,by have := hret.1;omega,by omega⟩
  · rcases hp with h|h
    · simpa [h] using hret
    · exact hadd h hret
  · rcases hn with h|h
    · simpa [h] using hret
    · exact hadd h hret

end ProSto.Markov
