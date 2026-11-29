import ProSto.Markov.SourceInvariantMeasureEquilibrium
import ProSto.Markov.PeriodSourceCommunication
import ProSto.Markov.PeriodSourceTheorem

/-! Adding an independent holding decision, either in every row or at one state. -/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [DecidableEq E]

def lazyRowKernel (K : E → E → ℝ) (ε : E → ℝ) (x y : E) : ℝ :=
  (1-ε x)*K x y + (if x=y then ε x else 0)

theorem lazy_row_kernel_stochastic_irreducible (K : E → E → ℝ) (hk : ∀ x y, 0≤K x y)
    (hr : ∀ x, ∑' y, K x y=1) (ε : E → ℝ) (he : ∀ x, 0≤ε x ∧ ε x<1) :
    let L := lazyRowKernel K ε
    (∀ x y, 0≤L x y) ∧ (∀ x, ∑' y, L x y=1) ∧
    (∀ x y, 0<K x y → 0<L x y) ∧ (RealKernelIrreducible K → RealKernelIrreducible L) := by
  intro L
  have idnn (x y : E) : 0≤(if x=y then ε x else 0) := by split <;> simp [he]
  have nn (x y : E) : 0≤L x y := add_nonneg (mul_nonneg (sub_nonneg.mpr (he x).2.le) (hk x y)) (idnn x y)
  have rows (x : E) : ∑' y, L x y=1 := by
    have s : Summable (K x) := by
      by_contra h
      have := tsum_eq_zero_of_not_summable h
      rw [hr] at this
      norm_num at this
    let diag := fun y : E => if x=y then ε x else 0
    have ds : Summable diag := summable_of_ne_finset_zero (s:={x}) (by simp [diag];aesop)
    change ∑' y, ((1-ε x)*K x y + diag y)=1
    rw [Summable.tsum_add (s.mul_left _) ds,tsum_mul_left,hr]
    simp [diag]
  have edge (x y : E) (h : 0<K x y) : 0<L x y := add_pos_of_pos_of_nonneg
    (mul_pos (sub_pos.mpr (he x).2) h) (idnn x y)
  refine ⟨nn,rows,edge,?_⟩
  intro irr x y
  have old := (real_iterate_criterion_iff_positive_sequence K hk
    (realKernelPower_bounds_and_convolution_summable K hk hr).2 x y).mp (irr x y)
  apply (real_iterate_criterion_iff_positive_sequence L nn
    (realKernelPower_bounds_and_convolution_summable L nn rows).2 x y).mpr
  obtain ⟨n,hn,path⟩ := old
  refine ⟨n,hn,?_⟩
  clear hn
  induction path with
  | nil => exact .nil _
  | snoc p last ih => exact .snoc ih (edge _ _ last)

theorem lazy_kernel_and_one_site_aperiodicity (K : E → E → ℝ) (hk : ∀ x y, 0≤K x y)
    (hr : ∀ x, ∑' y, K x y=1) (e : ℝ) (he : 0<e) (hunit : e<1) (z : E) :
    let L := lazyRowKernel K (fun _ => e)
    let S := lazyRowKernel K (fun x => if x=z then e else 0)
    (∀ x, e ≤ L x x ∧ sourceKernelPeriod L x=1) ∧
      (∀ x y, x≠z → S x y=K x y) ∧ e ≤ S z z ∧
      (RealKernelIrreducible K → RealKernelIrreducible S ∧ ∀ x, sourceKernelPeriod S x=1) := by
  intro L S
  have diag (x : E) : e≤L x x := by
    simp [L,lazyRowKernel];exact mul_nonneg (sub_nonneg.mpr hunit.le) (hk x x)
  refine ⟨fun x => ⟨diag x,?_⟩,fun x y h => by simp [S,lazyRowKernel,h],?_,?_⟩
  · have loop : 1∈PositiveRealReturnTime L x :=
      ⟨by decide,by simpa [realKernelPower,realKernelComp] using he.trans_le (diag x)⟩
    exact Nat.eq_one_of_dvd_one ((sourceKernelPeriod_gcd_of_nonempty L x ⟨1,loop⟩ _).mpr dvd_rfl _ loop)
  · simpa [S,L,lazyRowKernel] using diag z
  · intro irr
    let ε : E → ℝ := fun x => if x=z then e else 0
    have good (x) : 0≤ε x ∧ ε x<1 := by dsimp [ε]; split <;> simp [he.le,hunit]
    obtain ⟨nn,rows,_,liftIrr⟩ := lazy_row_kernel_stochastic_irreducible K hk hr ε good
    have pos : 0<S z z := by simpa [L,S,lazyRowKernel] using he.trans_le (diag z)
    exact ⟨liftIrr irr,fun x => sourceKernelPeriod_one_of_self_loop S nn rows (liftIrr irr) pos x⟩

theorem lazy_kernel_stay_probability (K : E → E → ℝ) (e : ℝ) (he : e<1) (x : E) :
    lazyRowKernel K (fun _ => e) x x = e+(1-e)*K x x ∧
    (lazyRowKernel K (fun _ => e) x x=e ↔ K x x=0) := by
  simp [lazyRowKernel,add_comm,show 1-e≠0 from (sub_pos.mpr he).ne']

theorem lazy_kernel_stay_probability_counterexample :
    let K := fun _ _ : Unit => (1:ℝ)
    (∀ x, ∑' y,K x y=1) ∧ RealKernelIrreducible K ∧
    lazyRowKernel K (fun _ => 1/2) () ()=1 ∧ lazyRowKernel K (fun _ => 1/2) () ()≠1/2 := by
  intro K
  refine ⟨by simp [K],fun x y => ⟨1,by decide,by simp [K,realKernelPower,realKernelComp]⟩,?_,?_⟩ <;>
    norm_num [K,lazyRowKernel]

end ProSto.Markov
