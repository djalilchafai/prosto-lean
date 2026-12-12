import ProSto.Markov.SourceLazyKernelPerturbation

/-! The Bernoulli holding decision and the actual probability of staying in place. -/
open scoped ENNReal NNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [DecidableEq E]

theorem lazy_kernel_coin_row (K : E → E → ℝ) (hk : ∀ x y, 0≤K x y)
    (hr : ∀ x, ∑' y,K x y=1) (e : ℝ≥0) (he : e≤1) (x : E) :
    ∃ (coin : PMF Bool) (transition : PMF E), coin true=e ∧ coin false=1-(e:ℝ≥0∞) ∧
      (∀ y, transition y=ENNReal.ofReal (K x y)) ∧
      ∀ y, (coin.bind (fun hold => if hold then PMF.pure x else transition)) y =
        ENNReal.ofReal (lazyRowKernel K (fun _ => (e:ℝ)) x y) := by
  let coin := PMF.bernoulli e he
  let trans : PMF E := ⟨fun y => realKernelENN K x y,CompleteLattice.summable.hasSum_iff.mpr (sourcePeriodENN_rows K hk hr x)⟩
  have yes : coin true=e := by simp [coin,PMF.bernoulli_apply]
  have no : coin false=1-(e:ℝ≥0∞) := by simp [coin,PMF.bernoulli_apply]
  refine ⟨coin,trans,yes,no,fun _ => rfl,?_⟩
  intro y
  have le : (e:ℝ)≤1 := by exact_mod_cast he
  have c : ENNReal.ofReal (1-(e:ℝ))=1-(e:ℝ≥0∞) := by simpa only [ENNReal.ofReal_one,ENNReal.ofReal_coe_nnreal] using (ENNReal.ofReal_sub (1:ℝ) (q:=(e:ℝ)) e.2)
  have t (y : E) : trans y=ENNReal.ofReal (K x y) := rfl
  rw [PMF.bind_apply,tsum_fintype,Fintype.sum_bool,yes,no]
  by_cases eq : x=y
  · subst y
    simp only [ite_eq_left (rfl : true=true),ite_eq_right (by decide : ¬ false=true),PMF.pure_apply_self,mul_one,t]
    simp only [lazyRowKernel,ite_eq_left rfl,ite_true,PMF.pure_apply_self,mul_one]
    have split : ENNReal.ofReal ((1-(e:ℝ))*K x x+(e:ℝ)) =
        ENNReal.ofReal ((1-(e:ℝ))*K x x)+ENNReal.ofReal (e:ℝ) :=
      ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr le) (hk x x)) e.2
    rw [split,ENNReal.ofReal_mul (sub_nonneg.mpr le),c,ENNReal.ofReal_coe_nnreal,add_comm]
  · simp [lazyRowKernel,eq,Ne.symm eq,PMF.pure_apply,ENNReal.ofReal_mul (sub_nonneg.mpr le),c,t]

end ProSto.Markov
