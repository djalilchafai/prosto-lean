import ProSto.Markov.SourcePeriodicEdgeDirections
import ProSto.Markov.SourceLatticeWalkTransition

/-! Parity of returns for the discrete circle and the simple integer-lattice walk. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [DecidableEq E]

private theorem real_positive_path_iff (K : E → E → ℝ) (hk : ∀ x y, 0≤K x y)
    (hr : ∀ x, ∑' y, K x y=1) (n : ℕ) (a b : E) :
    0 < realKernelPower K n a b ↔ PositiveTransitionSequence K a b n := by
  rw [realKernelPower_pos_iff_countableKernelPower_pos K hk
    (realKernelPower_bounds_and_convolution_summable K hk hr).2]
  exact ⟨positive_transition_sequence_of_iterate_pos K n a b,iterate_pos_of_positive_transition_sequence K⟩

private theorem period_of_two_color (K : E → E → ℝ) (hk : ∀ x y, 0≤K x y)
    (hr : ∀ x, ∑' y, K x y=1) (x : E) (two : 2 ∈ PositiveRealReturnTime K x)
    (bit : E → ZMod 2) (flip : ∀ a b, 0<K a b → bit b=bit a+1) : sourceKernelPeriod K x=2 := by
  have path {a b n} (h : PositiveTransitionSequence K a b n) : bit b = bit a+n := by
    induction h with
    | nil => simp
    | snoc h he ih => rw [flip _ _ he,ih,Nat.cast_succ,add_assoc]
  have gcd := sourceKernelPeriod_gcd_of_nonempty K x ⟨2,two⟩
  refine Nat.dvd_antisymm ((gcd _).mpr dvd_rfl 2 two) ((gcd _).mp ?_)
  intro n hn
  have h := path ((real_positive_path_iff K hk hr n x x).mp hn.2)
  simpa [ZMod.natCast_eq_zero_iff] using h

theorem simple_discrete_circle_period (d : ℕ) [NeZero d] (x : ZMod d) :
    let K := fun a b : ZMod d => (discreteCircleKernel d (1/2) a {b}).toReal
    (Even d → sourceKernelPeriod K x=2) ∧ (Odd d → sourceKernelPeriod K x=1) := by
  intro K
  have hmark := discreteCircleKernel_markov d (1/2) (by norm_num)
  have hk (a b : ZMod d) : 0≤K a b := ENNReal.toReal_nonneg
  have hr (a : ZMod d) : ∑' b, K a b=1 :=
    (ProSto.Appendices.sourceProbabilityMass_hasSum (discreteCircleKernel d (1/2) a)).tsum_eq
  have edge (a b : ZMod d) : 0<K a b ↔ b=a+1 ∨ b=a-1 := by
    change 0 < (discreteCircleKernel d (1/2) a {b}).toReal ↔ _
    rw [discreteCircleKernel_atom]
    split_ifs with h h' <;> simp_all <;> norm_num [ENNReal.toReal_add]
  have two : 2 ∈ PositiveRealReturnTime K x := by
    apply And.intro (by decide)
    apply (real_positive_path_iff K hk hr 2 x x).mpr
    exact ((PositiveTransitionSequence.nil x).snoc ((edge _ _).mpr (Or.inl rfl))).snoc
      ((edge _ _).mpr (Or.inr (by simp)))
  constructor
  · intro hd
    let bit := ZMod.castHom (even_iff_two_dvd.mp hd) (ZMod 2)
    apply period_of_two_color K hk hr x two bit
    intro a b hb
    obtain h|h := (edge a b).mp hb
    · rw [h,map_add,map_one]
    · rw [h,map_sub,map_one]
      exact (show ∀ c : ZMod 2, c-1=c+1 by decide) _
  · intro odd
    have walk (n : ℕ) : PositiveTransitionSequence K x (x+n) n := by
      induction n with
      | zero => simpa using PositiveTransitionSequence.nil (K:=K) x
      | succ n ih =>
        exact ih.snoc ((edge _ _).mpr (Or.inl (by simp [add_assoc])))
    have hd : d ∈ PositiveRealReturnTime K x :=
      ⟨NeZero.pos d,(real_positive_path_iff K hk hr d x x).mpr (by simpa using walk d)⟩
    have gcd := sourceKernelPeriod_gcd_of_nonempty K x ⟨2,two⟩
    rcases (Nat.dvd_prime Nat.prime_two).mp ((gcd _).mpr dvd_rfl 2 two) with h|h
    · exact h
    · have he := (gcd _).mpr dvd_rfl d hd
      rw [h] at he
      obtain ⟨k,hk⟩ := odd
      omega

theorem simple_integer_lattice_period (d : ℕ) (hd : 0<d) (x : Fin d → ℤ) :
    let K := fun a b : Fin d → ℤ => (latticeWalkStepKernel d hd a {b}).toReal
    sourceKernelPeriod K x=2 := by
  intro K
  have hmark := latticeWalkStepKernel_markov d hd
  have hk (a b : Fin d → ℤ) : 0≤K a b := ENNReal.toReal_nonneg
  have hr (a : Fin d → ℤ) : ∑' b, K a b=1 :=
    (ProSto.Appendices.sourceProbabilityMass_hasSum (latticeWalkStepKernel d hd a)).tsum_eq
  have edge (a b : Fin d → ℤ) : 0<K a b ↔ b-a ∈ latticeStepDirections d := by
    change 0 < (latticeWalkStepKernel d hd a {b}).toReal ↔ _
    rw [latticeWalkStepKernel_displacement,latticeStepUniformLaw_atom]
    by_cases h : b-a ∈ latticeStepDirections d <;> simp [h] <;> positivity
  let i : Fin d := ⟨0,hd⟩
  let v := signedCoordinateStep (i,true)
  have plus : v ∈ latticeStepDirections d := Finset.mem_image.mpr ⟨(i,true),by simp,rfl⟩
  have minus : -v ∈ latticeStepDirections d := Finset.mem_image.mpr ⟨(i,false),by simp,by
    ext j; by_cases h : j=i <;> simp [v,signedCoordinateStep,h]⟩
  have two : 2 ∈ PositiveRealReturnTime K x := by
    apply And.intro (by decide)
    apply (real_positive_path_iff K hk hr 2 x x).mpr
    exact ((PositiveTransitionSequence.nil x).snoc
      ((edge x (x+v)).mpr (by simpa using plus))).snoc ((edge (x+v) x).mpr (by simpa using minus))
  let bit := fun a : Fin d → ℤ => ∑ j, (a j : ZMod 2)
  apply period_of_two_color K hk hr x two bit
  intro a b hab
  obtain ⟨⟨j,sgn⟩,_,he⟩ := Finset.mem_image.mp ((edge a b).mp hab)
  have hb : b=a+signedCoordinateStep (j,sgn) := by rw [he];abel
  rw [hb]
  simp only [bit,Pi.add_apply,Int.cast_add,Finset.sum_add_distrib]
  cases sgn <;> simp [signedCoordinateStep,apply_ite,show -(1:ZMod 2)=1 by decide]

end ProSto.Markov
