import ProSto.Brownian.SimpleWalkReflectionInputLaws

/-! D17 original-space transport. The finite-word law and the path/sum
identities are derived from the actual independent symmetric increments. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
namespace ProSto.Brownian.SimpleWalkReflection

def increments {Ω : Type*} (X : ℕ → Ω → ℤ) (i : ℕ) (ω : Ω) : ℤ := X (i+1) ω-X i ω

def pathMaximum {Ω : Type*} (X : ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) : ℤ :=
  (Finset.range (n+1)).sup' (range_nonempty n) (fun k => X k ω)

theorem pathMaximum_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℤ) (hX : ∀ k, Measurable (X k)) (n : ℕ) : Measurable (pathMaximum X n) := by
  change Measurable (fun ω => (Finset.range (n+1)).sup' (range_nonempty n) (fun k => X k ω))
  exact Finset.measurable_range_sup'' (fun k _ => hX k)

theorem sum_increments {Ω : Type*} (X : ℕ → Ω → ℤ) (ω : Ω) (k : ℕ) :
    (∑ i ∈ Finset.range k, increments X i ω)=X k ω-X 0 ω := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ,ih];unfold increments;ring

theorem encoded_position_sum {Ω : Type*} (Z : ℕ → Ω → ℤ) (n : ℕ) (ω : Ω)
    (hs : ∀ i, Z i ω = -1 ∨ Z i ω=1) (k : ℕ) (hk : k ≤ n) :
    position (encodedWord Z n ω) k=∑ i ∈ Finset.range k, Z i ω := by
  apply Finset.sum_congr rfl
  intro i hi
  have hin : i<n := lt_of_lt_of_le (Finset.mem_range.mp hi) hk
  simp only [step,dite_eq_left hin,encodedWord]
  exact sign_encode (Z i ω) (hs i)

theorem encoded_position_process {Ω : Type*} (X : ℕ → Ω → ℤ) (n : ℕ) (ω : Ω)
    (h0 : X 0 ω=0) (hs : ∀ i, increments X i ω = -1 ∨ increments X i ω=1)
    (k : ℕ) (hk : k ≤ n) : position (encodedWord (increments X) n ω) k=X k ω := by
  rw [encoded_position_sum (increments X) n ω hs k hk,sum_increments,h0,sub_zero]

theorem encoded_maximum_process {Ω : Type*} (X : ℕ → Ω → ℤ) (n : ℕ) (ω : Ω)
    (h0 : X 0 ω=0) (hs : ∀ i, increments X i ω = -1 ∨ increments X i ω=1) :
    maximum (encodedWord (increments X) n ω)=pathMaximum X n ω := by
  apply Finset.sup'_congr (range_nonempty n) rfl
  intro k hk
  exact encoded_position_process X n ω h0 hs k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))

theorem original_reflection {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℤ)
    (h0 : X 0 =ᵐ[P] 0)
    (hind : iIndepFun (increments X) P)
    (hlaw : ∀ i, HasLaw (increments X i) incrementLaw P)
    (n : ℕ) (a : ℤ) (ha : 0 ≤ a) :
    P {ω | a ≤ pathMaximum X n ω}=P {ω | a ≤ X n ω}+P {ω | a<X n ω} := by
  have hs (i : ℕ) : ∀ᵐ ω ∂P, increments X i ω = -1 ∨ increments X i ω=1 :=
    ((hlaw i).ae_iff (by fun_prop)).mpr incrementLaw_support
  have hg : ∀ᵐ ω ∂P, X 0 ω=0 ∧ ∀ i, increments X i ω = -1 ∨ increments X i ω=1 :=
    h0.and (ae_all_iff.mpr hs)
  have hw := encodedWord_hasLaw P (increments X) hind hlaw n
  have hm : {ω | a ≤ pathMaximum X n ω} =ᵐ[P]
      {ω | a ≤ maximum (encodedWord (increments X) n ω)} := by
    filter_upwards [hg] with ω hω
    simp only [encoded_maximum_process X n ω hω.1 hω.2]
  have hge : {ω | a ≤ X n ω} =ᵐ[P]
      {ω | a ≤ position (encodedWord (increments X) n ω) n} := by
    filter_upwards [hg] with ω hω
    simp only [encoded_position_process X n ω hω.1 hω.2 n le_rfl]
  have hgt : {ω | a<X n ω} =ᵐ[P]
      {ω | a<position (encodedWord (increments X) n ω) n} := by
    filter_upwards [hg] with ω hω
    simp only [encoded_position_process X n ω hω.1 hω.2 n le_rfl]
  rw [measure_congr hm,measure_congr hge,measure_congr hgt]
  rw [hw.measure_eq (show MeasurableSet {w : Word n | a ≤ maximum w} from MeasurableSet.of_discrete),
    hw.measure_eq (show MeasurableSet {w : Word n | a ≤ position w n} from MeasurableSet.of_discrete),
    hw.measure_eq (show MeasurableSet {w : Word n | a<position w n} from MeasurableSet.of_discrete)]
  exact wordLaw_reflection n a ha
end ProSto.Brownian.SimpleWalkReflection
