import ProSto.Markov.FiniteSetTraceTransition
import ProSto.Markov.NaturalPositivePaths

/-! `critrecpos`: irreducibility of the literal return-trace transition,
proved by splitting an original finite positive path at its first visit to F.
No embedded-chain irreducibility premise is assumed. -/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

/-- Every positive power contains a genuine finite positive transition path. -/
theorem finite_positive_path_of_power (K : E → E → ℝ≥0∞) (n : ℕ) (x y : E)
    (hp : 0<countableKernelPower K n x y) :
    ∃ w : ℕ → E,w 0=x ∧ w n=y ∧ ∀ i,i<n → 0<K (w i) (w (i+1)) := by
  induction n generalizing x y with
  | zero =>
    have hxy : x=y := by
      by_contra h
      simp [countableKernelPower,h] at hp
    subst y
    exact ⟨fun _ => x,rfl,rfl,by intro i hi; omega⟩
  | succ n ih =>
    have hex : ∃ z,0<countableKernelPower K n x z*K z y := by
      by_contra hn
      push Not at hn
      have hz : ∀ z,countableKernelPower K n x z*K z y=0 :=
        fun z => le_antisymm (hn z) bot_le
      have he : countableKernelPower K (n+1) x y=0 := ENNReal.tsum_eq_zero.mpr hz
      rw [he] at hp
      exact (lt_irrefl _ hp)
    obtain ⟨z,hz⟩ := hex
    have hleft : 0<countableKernelPower K n x z := by
      by_contra hn
      have he := le_antisymm (le_of_not_gt hn) bot_le
      simp [he] at hz
    have hright : 0<K z y := by
      by_contra hn
      have he := le_antisymm (le_of_not_gt hn) bot_le
      simp [he] at hz
    obtain ⟨w,hw0,hwn,hw⟩ := ih x z hleft
    refine ⟨fun i => if i≤n then w i else y,by simpa using hw0,by simp,?_⟩
    intro i hi
    by_cases hin : i<n
    · simpa [show i≤n by omega,show i+1≤n by omega] using hw i hin
    · have hei : i=n := by omega
      subst i
      simpa [hwn] using hright

/-- A positive path with no intermediate F visit has a positive trace transition. -/
theorem finiteSetTraceTransition_pos_of_first_hit_path
    (K : E → E → ℝ≥0∞) (hK : ∀ z,∑' y,K z y=1) (F : Set E)
    (x y : F) (w : ℕ → E) (t : ℕ) (ht : 0<t)
    (hw0 : w 0=x) (hwt : w t=y)
    (havoid : ∀ k,0<k → k<t → w k∉F)
    (hedge : ∀ i,i<t → 0<K (w i) (w (i+1))) :
    0<finiteSetTraceTransition K hK F x y := by
  let L := canonicalSourceLawFrom K hK x
  let a : Fin (t+1) → E := fun i => w i.val
  have hp : 0<L.measure (pathHistoryCylinder t a) := by
    rw [sourceMarkovPathLaw_historyCylinder_eq_weight L t a]
    have hinit : L.initialLaw (a 0)=1 := by
      change L.initialLaw (w 0)=1
      rw [hw0]
      exact canonicalSourceLawFrom_initial_self K hK x
    change 0 < L.initialLaw (a 0) * ∏ i : Fin t, K (a ⟨i.val,by omega⟩) (a ⟨i.val+1,by omega⟩)
    rw [hinit,one_mul]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr
      (fun i _ => (hedge i.val i.isLt).ne'))
  apply hp.trans_le
  apply measure_mono
  intro ω hω
  have hfirst : actualFirstPositiveSetHit F ω=some t := by
    apply (actualFirstPositiveSetHit_eq_some_iff F ω t).mpr
    refine ⟨ht,?_,?_⟩
    · rw [show ω t=w t from hω (Fin.last t),hwt]
      exact y.prop
    · intro k hk hkt
      rw [show ω k=w k from hω ⟨k,by omega⟩]
      exact havoid k hk hkt
  exact ⟨t,hfirst,(hω (Fin.last t)).trans hwt⟩

/-- Compressing a positive path into its successive F visits preserves positive reachability. -/
theorem finiteSetTraceTransition_leads_of_path
    (K : E → E → ℝ≥0∞) (hK : ∀ z,∑' y,K z y=1) (F : Set E)
    (n : ℕ) (hn : 0<n) (x y : F) (w : ℕ → E)
    (hw0 : w 0=x) (hwn : w n=y)
    (hedge : ∀ i,i<n → 0<K (w i) (w (i+1))) :
    ∃ m : ℕ,0 < m ∧ 0<countableKernelPower (finiteSetTraceTransition K hK F) m x y := by
  classical
  induction n using Nat.strong_induction_on generalizing x y w with
  | h n ih =>
    have hex : ∃ t : ℕ,0<t ∧ w t∈F := ⟨n,hn,by rw [hwn]; exact y.prop⟩
    let t := Nat.find hex
    have ht : 0<t := (Nat.find_spec hex).1
    have htf : w t∈F := (Nat.find_spec hex).2
    have htn : t≤n := Nat.find_min' hex ⟨hn,by rw [hwn]; exact y.prop⟩
    let z : F := ⟨w t,htf⟩
    have hstep : 0<finiteSetTraceTransition K hK F x z :=
      finiteSetTraceTransition_pos_of_first_hit_path K hK F x z w t ht hw0 rfl
        (fun k hk hkt hkF => Nat.find_min hex hkt ⟨hk,hkF⟩)
        (fun i hi => hedge i (lt_of_lt_of_le hi htn))
    by_cases hte : t=n
    · have hzy : z=y := Subtype.ext (by simpa only [z,hte] using hwn)
      refine ⟨1,by omega,?_⟩
      simpa only [countableKernelPower_one,hzy] using hstep
    · have hlt : t<n := lt_of_le_of_ne htn hte
      obtain ⟨m,hm,hmp⟩ := ih (n-t) (by omega) (by omega) z y
        (fun i => w (t+i)) (by simp [z]) (by simpa [Nat.add_sub_of_le htn] using hwn)
        (fun i hi => by simpa [Nat.add_assoc] using hedge (t+i) (by omega))
      refine ⟨1+m,by omega,?_⟩
      exact countableKernelPower_pos_concat _ 1 m x z y
        (by simpa only [countableKernelPower_one] using hstep) hmp

/-- Original irreducibility implies actual trace-kernel irreducibility. -/
theorem finiteSetTraceTransition_irreducible
    (K : E → E → ℝ≥0∞) (hK : ∀ z,∑' y,K z y=1) (F : Set E)
    (hirr : ∀ x y : E,∃ n : ℕ,0<n ∧ 0<countableKernelPower K n x y) :
    ∀ x y : F,∃ n : ℕ,0<n ∧ 0<countableKernelPower (finiteSetTraceTransition K hK F) n x y := by
  intro x y
  obtain ⟨n,hn,hp⟩ := hirr x y
  obtain ⟨w,hw0,hwn,hedge⟩ := finite_positive_path_of_power K n x y hp
  exact finiteSetTraceTransition_leads_of_path K hK F n hn x y w hw0 hwn hedge

end ProSto.Markov
