import ProSto.Markov.SourcePeriodLongConnections
import ProSto.Markov.SourcePeriodEuclideanDivision
import Mathlib.Data.Nat.Nth

/-! Increasing enumeration of the positive return semigroup, its eventual prefix PGCD,
and the corresponding finite Bézout identity. -/
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [DecidableEq E]

theorem source_return_semigroup_and_threshold (K : E → E → ℝ) (hk : ∀ x y, 0 ≤ K x y)
    (hr : ∀ x, ∑' y, K x y = 1) (hir : RealKernelIrreducible K) (x : E) :
    let D := PositiveRealReturnTime K x
    let d := sourceKernelPeriod K x
    (∀ m ∈ D, ∀ n ∈ D, m+n ∈ D ∧ 0 < realKernelPower K n x x * realKernelPower K m x x ∧
       realKernelPower K n x x * realKernelPower K m x x ≤ realKernelPower K (n+m) x x) ∧
    ∃ N : ℕ, 0 < N ∧ (∀ n ≥ N, d∣n → n∈D) ∧ ∀ n ≥ N, 0 < realKernelPower K (n*d) x x := by
  intro D d
  refine ⟨fun m hm n hn => ⟨positiveRealReturnTime_add_closed K hk hr x hm hn,
    mul_pos hn.2 hm.2,realKernelPower_product_le_composition K hk hr n m x x x⟩,?_⟩
  obtain ⟨u,v,hu,_,_,_,_,_,large⟩ := source_period_euclidean_division K hk hr hir x
  have hd : 0 < d := sourceKernelPeriod_pos K hir x
  refine ⟨u*(u+d),Nat.mul_pos hu (by omega),large,fun n hn => ?_⟩
  exact (large (n*d) (hn.trans (Nat.le_mul_of_pos_right n hd)) (dvd_mul_left _ _)).2

theorem source_sorted_returns_and_finite_bezout (K : E → E → ℝ) (hk : ∀ x y, 0 ≤ K x y)
    (hr : ∀ x, ∑' y, K x y = 1) (hir : RealKernelIrreducible K) (x : E) :
    let D := PositiveRealReturnTime K x
    let d := sourceKernelPeriod K x
    D.Infinite ∧ ∃ times : ℕ → ℕ, StrictMono times ∧ Set.range times = D ∧
      Antitone (returnPrefixGcd times) ∧
      ∃ N : ℕ, (∀ n ≥ N, returnPrefixGcd times n=d) ∧
        d=(Finset.range (N+1)).gcd times ∧
        ∃ c : ℕ → ℤ, (d:ℤ) = ∑ j ∈ Finset.range (N+1),(times j:ℤ)*c j := by
  intro D d
  obtain ⟨t,ht⟩ := positiveRealReturnTime_nonempty_of_irreducible K hir x
  have htpos := ht.1
  have multiples : ∀ n : ℕ, (n+1)*t ∈ D := by
    intro n
    induction n with
    | zero => simpa using ht
    | succ n ih =>
      simpa only [Nat.succ_mul] using positiveRealReturnTime_add_closed K hk hr x ih ht
  have inf : D.Infinite := Set.infinite_of_forall_exists_gt fun n =>
    ⟨(n+1)*t,multiples n,lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_mul_of_pos_right _ htpos)⟩
  let times := Nat.nth (· ∈ D)
  have memb (i) : times i ∈ D := Nat.nth_mem_of_infinite (p := (· ∈ D)) inf i
  have covers : Set.range times = D := Nat.range_nth_of_infinite (p := (· ∈ D)) inf
  have pos (i) := (memb i).1
  have eq : d=returnPeriodGcd times := sourceKernelPeriod_eq_of_enumeration K hir x times memb
    (fun n hn => by change n ∈ Set.range times; rw [covers]; exact hn) pos
  obtain ⟨N,hN⟩ := exists_returnPrefixGcd_stable times pos
  rw [← eq] at hN
  obtain ⟨c, hc⟩ := finset_gcd_int_linear_combination (Finset.range (N+1)) times
  refine ⟨inf,times,Nat.nth_strictMono (p := (· ∈ D)) inf,covers,fun a b hab =>
    Nat.le_of_dvd (returnPrefixGcd_pos times pos a) (returnPrefixGcd_dvd_of_le times hab),
    N,hN,(hN N le_rfl).symm,c,?_⟩
  rw [←hN N le_rfl]
  exact hc

theorem source_finite_family_bezout (F : Finset ℕ) :
    ∃ c : ℕ → ℤ, ((F.gcd id : ℕ) : ℤ) = ∑ t ∈ F,(t:ℤ)*c t :=
  finset_gcd_int_linear_combination F id

end ProSto.Markov
