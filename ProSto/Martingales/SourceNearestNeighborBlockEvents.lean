import ProSto.Martingales.SourceCenteredNearestNeighborStakes
import ProSto.Martingales.SourceThreeSuccessBlocks
import Mathlib.Probability.BorelCantelli

/-! Finite blocks realizing the maximum-displacement events in the French
interval-exit proof. Variables are evaluated on the original sample paths. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Martingales

def intervalBlockPrefix {N : ℕ} (v : Fin N → ℤ) (j : ℕ) : ℤ :=
  ∑ i ∈ Finset.range j, if h : i<N then v ⟨i,h⟩ else 0

def intervalBlockEvent (N : ℕ) (width : ℤ) : Set (Fin N → ℤ) :=
  {v | ∃ j : Fin N, width < |intervalBlockPrefix v j.val|}

theorem interval_block_event_parameter (N : ℕ) (width : ℤ) (hw : 0<width)
    (hN : width.toNat+1<N) :
    let p : unitInterval := ⟨1/2,by norm_num⟩
    let Q := Measure.infinitePi (fun _ : Fin N => bernoulliMeasure (1:ℤ) (-1) p)
    let B := intervalBlockEvent N width
    0<Q B ∧ Q B<1 := by
  classical
  intro p Q B
  let plus := fun _ : Fin N => (1:ℤ)
  let alt := fun i : Fin N => if i.val%2=0 then (1:ℤ) else -1
  let ν := bernoulliMeasure (1:ℤ) (-1) p
  have pos (v : Fin N → ℤ) (hv : ∀ i, v i=1 ∨ v i = -1) : 0<Q {v} := by
    simp only [Q,Measure.infinitePi_eq_pi,Measure.pi_singleton,pos_iff_ne_zero,Finset.prod_ne_zero_iff]
    intro i _
    rcases hv i with h|h <;> rw [h] <;> norm_num [bernoulliMeasure_apply,p,measurableSet_singleton] <;>
      intro h <;> have hh := congrArg NNReal.toReal h <;> norm_num [unitInterval.toNNReal,unitInterval.symm] at hh <;> change (1/2:ℝ)=0 at hh <;> norm_num at hh
  have yes : plus∈B := by
    let j := width.toNat+1
    refine ⟨⟨j,hN⟩,?_⟩
    have he : intervalBlockPrefix plus j=(j:ℤ) := by
      rw [intervalBlockPrefix,Finset.sum_congr rfl (g:=fun _ => (1:ℤ)) (fun i hi => by simp [plus,(Finset.mem_range.mp hi).trans hN])]
      simp
    change width < |intervalBlockPrefix plus j|
    rw [he,abs_of_nonneg (Int.natCast_nonneg _)]; dsimp [j]; omega
  have no : alt∉B := by
    rintro ⟨j,hj⟩
    have he (i : ℕ) (hi : i≤N) : intervalBlockPrefix alt i=(i%2:ℕ) := by
      induction i with
      | zero => simp [intervalBlockPrefix]
      | succ i ih =>
        have step : intervalBlockPrefix alt (i+1)=intervalBlockPrefix alt i+alt ⟨i,hi⟩ := by
          simp [intervalBlockPrefix,Finset.sum_range_succ,show i<N from hi]
        rw [step,ih (by omega)]
        rcases Nat.mod_two_eq_zero_or_one i with h|h
        · have g : (i+1)%2=1 := by omega
          simp [alt,h,g]
        · have g : (i+1)%2=0 := by omega
          norm_num [alt,h,g]
    rw [he j.val j.isLt.le,abs_of_nonneg (Int.natCast_nonneg _)] at hj
    omega
  have posB := (pos plus (fun _ => Or.inl rfl)).trans_le (measure_mono (singleton_subset_iff.mpr yes))
  have posC : 0<Q Bᶜ := (pos alt (fun i => by dsimp [alt]; split <;> simp)).trans_le
    (measure_mono (singleton_subset_iff.mpr (show alt∈Bᶜ from no)))
  have full : Q B+Q Bᶜ=1 := measure_add_measure_compl (μ:=Q) ((Set.to_countable B).measurableSet)
    |>.trans (measure_univ : Q univ=1)
  exact ⟨posB,by rw [←full]; exact ENNReal.lt_add_right (measure_ne_top Q B) posC.ne'⟩

theorem source_before_interval_boundary {Ω : Type*} (M : ℕ → Ω → ℤ) (a b : ℤ) (ω : Ω)
    (h0 : a≤M 0 ω ∧ M 0 ω≤b) (hs : ∀ n, M (n+1) ω-M n ω ∈ ({-1,0,1}:Set ℤ)) :
    let T := hittingAfter M {a,b} 0
    ∀ n : ℕ, (n:WithTop ℕ)<T ω → a<M n ω ∧ M n ω<b := by
  intro T n
  induction n with
  | zero =>
    intro hn
    have no : M 0 ω∉({a,b}:Set ℤ) := fun h => hn.not_ge (hittingAfter_le_of_mem le_rfl h)
    simp only [mem_insert_iff,mem_singleton_iff,not_or] at no
    omega
  | succ n ih =>
    intro hn
    have old := ih (lt_trans (by exact_mod_cast n.lt_succ_self) hn)
    have no : M (n+1) ω∉({a,b}:Set ℤ) := fun h => hn.not_ge (hittingAfter_le_of_mem (Nat.zero_le _) h)
    have step := hs n
    simp only [mem_insert_iff,mem_singleton_iff,not_or] at no step
    omega

theorem source_interval_block_displacement {Ω : Type*} (M : ℕ → Ω → ℤ) (a b : ℤ) (N : ℕ) (ω : Ω) (k : ℕ) :
    let D := fun n => M (n+1) ω-M n ω
    let W := fun j : Fin N => D (N*k+j.val)
    W∈intervalBlockEvent N (b-a) ↔ ∃ j : Fin N, b-a < |M (N*k+j.val) ω-M (N*k) ω| := by
  intro D W
  have prefixSum (j : ℕ) (hj : j≤N) : intervalBlockPrefix W j=M (N*k+j) ω-M (N*k) ω := by
    induction j with
    | zero => simp [intervalBlockPrefix]
    | succ j ih =>
      have eq : intervalBlockPrefix W (j+1)=intervalBlockPrefix W j+W ⟨j,hj⟩ := by
        simp [intervalBlockPrefix,Finset.sum_range_succ,show j<N from hj]
      rw [eq,ih (by omega)]; dsimp [W,D]; rw [Nat.add_assoc]; ring
  change (∃ j : Fin N, b-a < |intervalBlockPrefix W j.val|) ↔ _
  simp only [fun j : Fin N => prefixSum j.val j.isLt.le]

theorem source_block_exit_forced {Ω : Type*} (M : ℕ → Ω → ℤ) (a b : ℤ) (N : ℕ)
    (ω : Ω) (h0 : a≤M 0 ω ∧ M 0 ω≤b) (hs : ∀ n, M (n+1) ω-M n ω ∈ ({-1,0,1}:Set ℤ)) :
    let D := fun n => M (n+1) ω-M n ω
    let T := hittingAfter M {a,b} 0
    ∀ k, let W := fun j : Fin N => D (N*k+j.val)
         (W∈intervalBlockEvent N (b-a) ↔ ∃ j : Fin N, b-a < |M (N*k+j.val) ω - M (N*k) ω|) ∧
         (W∈intervalBlockEvent N (b-a) → T ω ≤ ((N*k+(N-1):ℕ):WithTop ℕ)) := by
  intro D T k W
  have equiv := source_interval_block_displacement M a b N ω k
  refine ⟨equiv,fun hw => ?_⟩
  obtain ⟨j,hj⟩ := equiv.mp hw
  by_contra! ht
  have before := source_before_interval_boundary M a b ω h0 hs
  have h₁ := before (N*k) ((WithTop.coe_le_coe.mpr (Nat.le_add_right _ _)).trans_lt ht)
  have h₂ := before (N*k+j.val) ((WithTop.coe_le_coe.mpr (by omega : N*k+j.val ≤ N*k+(N-1))).trans_lt ht)
  rw [lt_abs] at hj
  omega

end ProSto.Martingales
