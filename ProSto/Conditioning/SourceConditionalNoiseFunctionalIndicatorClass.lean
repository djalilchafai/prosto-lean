import ProSto.Conditioning.SourceConditionalNoiseFunctionalApproximation
import Mathlib.MeasureTheory.PiSystem

/-! Functional monotone-class prerequisite583–587: linear classes closed
under bounded monotone limits contain all measurable indicators once they
contain a generating pi-system. Every disjoint-union approximant below is
constructed, with its bound, monotonicity and actual pointwise limit proved. -/
open MeasureTheory Set Filter
open scoped Topology Function
noncomputable section
namespace ProSto.Conditioning

def sourceNoiseFunctionalPrefix {α : Type*} (A : ℕ → Set α) (N : ℕ) : Set α :=
  {x | ∃ i, i<N ∧ x ∈ A i}

 theorem sourceNoiseFunctionalPrefix_zero {α : Type*} (A : ℕ → Set α) :
    sourceNoiseFunctionalPrefix A 0=∅ := by ext x; simp [sourceNoiseFunctionalPrefix]

 theorem sourceNoiseFunctionalPrefix_succ {α : Type*} (A : ℕ → Set α) (N : ℕ) :
    sourceNoiseFunctionalPrefix A (N+1)=sourceNoiseFunctionalPrefix A N ∪ A N := by
  ext x
  constructor
  · rintro ⟨i,hi,hx⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
    · exact Or.inl ⟨i,hi,hx⟩
    · exact Or.inr hx
  · rintro (⟨i,hi,hx⟩|hx)
    · exact ⟨i,Nat.lt_succ_of_lt hi,hx⟩
    · exact ⟨N,Nat.lt_succ_self N,hx⟩

 theorem sourceNoiseFunctionalPrefix_measurable {α : Type*} [MeasurableSpace α]
    (A : ℕ → Set α) (hA : ∀ i, MeasurableSet (A i)) (N : ℕ) :
    MeasurableSet (sourceNoiseFunctionalPrefix A N) := by
  have he : sourceNoiseFunctionalPrefix A N=⋃ i : Fin N, A i.val := by
    ext x
    constructor
    · rintro ⟨i,hi,hx⟩
      exact Set.mem_iUnion.mpr ⟨⟨i,hi⟩,hx⟩
    · intro h
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
      exact ⟨i.val,i.isLt,hi⟩
  rw [he]
  exact MeasurableSet.iUnion fun i => hA i.val

 theorem sourceNoiseFunctionalPrefix_disjoint {α : Type*} (A : ℕ → Set α)
    (hA : Pairwise (Disjoint on A)) (N : ℕ) :
    Disjoint (sourceNoiseFunctionalPrefix A N) (A N) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨i,hi,hx⟩ hxN
  exact Set.disjoint_left.mp (hA (Nat.ne_of_lt hi)) hx hxN

 theorem sourceNoiseFunctional_indicator_add {α : Type*} (A D : Set α) (hd : Disjoint A D) :
    (A ∪ D).indicator (fun _ => (1:ℝ))=
      fun x => A.indicator (fun _ => (1:ℝ)) x+D.indicator (fun _ => (1:ℝ)) x := by
  funext x
  by_cases ha : x ∈ A <;> by_cases hb : x ∈ D
  · exact False.elim (Set.disjoint_left.mp hd ha hb)
  all_goals simp [Set.indicator,ha,hb]

 theorem sourceNoiseFunctional_disjoint_union
    {α : Type*} [MeasurableSpace α] (L : (α → ℝ) → Prop)
    (hconst : ∀ c : ℝ, L (fun _ => c))
    (hadd : ∀ f g, L f → L g → L (fun x => f x+g x))
    (hlim : ∀ (f : ℕ → α → ℝ) (g : α → ℝ) (C : ℝ),
      (∀ n, Measurable (f n)) → Measurable g → Monotone f →
      (∀ n x, ‖f n x‖ ≤ C) → (∀ n, L (f n)) →
      (∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) → L g)
    (A : ℕ → Set α) (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Disjoint on A))
    (hL : ∀ i, L ((A i).indicator (fun _ => (1:ℝ)))) :
    L ((⋃ i, A i).indicator (fun _ => (1:ℝ))) := by
  classical
  let f : ℕ → α → ℝ := fun N => (sourceNoiseFunctionalPrefix A N).indicator (fun _ => 1)
  have hLf (N : ℕ) : L (f N) := by
    induction N with
    | zero => simpa [f,sourceNoiseFunctionalPrefix_zero] using hconst 0
    | succ N ih =>
      change L ((sourceNoiseFunctionalPrefix A (N+1)).indicator (fun _ => (1:ℝ)))
      rw [sourceNoiseFunctionalPrefix_succ,sourceNoiseFunctional_indicator_add _ _
        (sourceNoiseFunctionalPrefix_disjoint A hd N)]
      exact hadd _ _ ih (hL N)
  have hmono : Monotone f := by
    intro i j hij x
    by_cases hi : x ∈ sourceNoiseFunctionalPrefix A i
    · have hj : x ∈ sourceNoiseFunctionalPrefix A j := by
        obtain ⟨k,hk,hx⟩ := hi
        exact ⟨k,lt_of_lt_of_le hk hij,hx⟩
      simp [f,hi,hj]
    · by_cases hj : x ∈ sourceNoiseFunctionalPrefix A j <;> simp [f,hi,hj]
  have hb (n : ℕ) (x : α) : ‖f n x‖ ≤ 1 := by
    by_cases h : x ∈ sourceNoiseFunctionalPrefix A n <;> simp [f,h]
  have ht (x : α) : Tendsto (fun n => f n x) atTop (𝓝 ((⋃ i, A i).indicator (fun _ => (1:ℝ)) x)) := by
    by_cases hx : x ∈ ⋃ i, A i
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
      have he : ∀ᶠ n in atTop, f n x=1 := by
        filter_upwards [eventually_ge_atTop (i+1)] with n hn
        have hmem : x ∈ sourceNoiseFunctionalPrefix A n := ⟨i,lt_of_lt_of_le (Nat.lt_succ_self i) hn,hi⟩
        simp [f,hmem]
      simpa only [Set.indicator_of_mem hx] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)).congr' (Filter.EventuallyEq.symm he)
    · have he (n : ℕ) : f n x=0 := by
        have hn : x ∉ sourceNoiseFunctionalPrefix A n := by
          rintro ⟨i,hi,hmem⟩
          exact hx (Set.mem_iUnion.mpr ⟨i,hmem⟩)
        simp [f,hn]
      simpa only [he,Set.indicator_of_notMem hx] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
  exact hlim f _ 1 (fun n => measurable_const.indicator (sourceNoiseFunctionalPrefix_measurable A hA n))
    (measurable_const.indicator (MeasurableSet.iUnion hA)) hmono hb hLf ht

end ProSto.Conditioning
