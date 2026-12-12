import ProSto.Martingales.SourceGamblerRuinStoppedMoments
import Mathlib.Probability.Independence.InfinitePi

/-! The two stopped compensated walks need not be uniformly bounded, even essentially. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Martingales

theorem source_ruin_stopped_not_necessarily_bounded :
    let p : unitInterval := ⟨3/4,by norm_num⟩
    let ν := bernoulliMeasure (1:ℝ) (-1) p
    let P := Measure.infinitePi (fun _ : ℕ => ν)
    let Z := fun n (ω : ℕ → ℝ) => ω n
    let S := simpleWalkPath Z
    let T := hittingAfter S {(-2:ℝ),2} 1
    let A := fun n ω => S n ω-(n:ℝ)/2
    let B := fun n ω => (A n ω)^2-(n:ℝ)*(3/4)
    iIndepFun Z P ∧ (∀ n, HasLaw (Z n) ν P) ∧
      UniformIntegrable (stoppedProcess A T) 1 P ∧ UniformIntegrable (stoppedProcess B T) 1 P ∧
      ∀ c : ℝ, ∃ n, 0 < P {ω | c < |stoppedProcess A T n ω| ∧ c < |stoppedProcess B T n ω|} := by
  classical
  intro p ν P Z S T A B
  have hi : iIndepFun Z P := iIndepFun_infinitePi (X:=fun _ => id) (fun _ => measurable_id)
  have hl (n : ℕ) : HasLaw (Z n) ν P :=
    ⟨(measurable_pi_apply n).aemeasurable,Measure.infinitePi_map_eval _ n⟩
  have mom := source_ruin_stopped_moments P Z (fun n => measurable_pi_apply n) hi p
    (by norm_num [p]) hl 2 2 (by decide) (by decide)
  have hA : (fun n ω => S n ω-(n:ℝ)*(2*(p:ℝ)-1)) = A := by
    funext n ω; dsimp [p,A]; ring
  have hv : 4*(p:ℝ)*(1-p)=3/4 := by norm_num [p]
  have uiA := mom.2.2.1
  have uiB := mom.2.2.2.1
  change UniformIntegrable (stoppedProcess (fun n ω => S n ω-(n:ℝ)*(2*(p:ℝ)-1)) T) 1 P at uiA
  rw [hA] at uiA
  change UniformIntegrable (stoppedProcess (fun n ω => ((fun k ω => S k ω-(k:ℝ)*(2*(p:ℝ)-1)) n ω)^2-(n:ℝ)*(4*(p:ℝ)*(1-p))) T) 1 P at uiB
  rw [hA,hv] at uiB
  refine ⟨hi,hl,uiA,uiB,?_⟩
  let w := fun j : ℕ => if j%2=0 then (1:ℝ) else -1
  intro c
  obtain ⟨k,hk⟩ := exists_nat_gt (max c 3)
  have hk₁ : c<(k:ℝ) := (le_max_left _ _).trans_lt hk
  have hk₃ : 3<(k:ℝ) := (le_max_right _ _).trans_lt hk
  let n := 2*k
  let D := ⋂ i ∈ Finset.range n, Z i ⁻¹' {w i}
  have hd : P D = ∏ i ∈ Finset.range n, P (Z i ⁻¹' {w i}) :=
    hi.measure_inter_preimage_eq_mul _ (sets:=fun i => {w i}) (fun _ _ => measurableSet_singleton _)
  have pos : 0<P D := by
    rw [hd, pos_iff_ne_zero,Finset.prod_ne_zero_iff]
    intro i _
    rw [← Measure.map_apply_of_aemeasurable (hl i).aemeasurable (measurableSet_singleton _),(hl i).map_eq]
    dsimp [w]
    split <;> norm_num [ν,p,bernoulliMeasure_apply,measurableSet_singleton] <;> intro h <;> have hh := congrArg NNReal.toReal h <;> norm_num [unitInterval.toNNReal,unitInterval.symm] at hh
    all_goals first
      | (change (3/4:ℝ)=0 at hh; norm_num at hh)
      | (change (1/4:ℝ)=0 at hh; norm_num at hh)
  refine ⟨n,pos.trans_le (measure_mono ?_)⟩
  intro ω hω
  have word (j : ℕ) (hj : j<n) : Z j ω = w j :=
    (mem_iInter₂.mp hω j (Finset.mem_range.mpr hj) : _)
  have gain (j : ℕ) (hj : j≤n) : S j ω=(j%2:ℕ) := by
    induction j with
    | zero => simp [S]
    | succ j ih =>
      have he : S (j+1) ω=S j ω+Z j ω := by simp [S,simpleWalkPath,Finset.sum_range_succ]
      rw [he,ih (by omega),word j hj]
      rcases Nat.mod_two_eq_zero_or_one j with h|h
      · have h' : (j+1)%2=1 := by omega
        simp [w,h,h']
      · have h' : (j+1)%2=0 := by omega
        norm_num [w,h,h']
  have ht : (n:WithTop ℕ)<T ω := by
    by_contra! he
    have he' := ((source_ruin_walk_and_barriers Z (fun j => measurable_pi_apply j) 2 2 (by decide) (by decide)).2.2.2.2.2.2 n ω).mp he
    obtain ⟨j,_,hj,hj'⟩ := he'
    change S j ω = -(2:ℝ) ∨ S j ω=2 at hj'
    rw [gain j hj] at hj'
    rcases Nat.mod_two_eq_zero_or_one j with h|h <;> norm_num [h] at hj'
  have he := gain n le_rfl
  have zero : S n ω=0 := by simpa [n] using he
  change c < |stoppedProcess A T n ω| ∧ c < |stoppedProcess B T n ω|
  rw [stoppedProcess_eq_of_le (u:=A) (i:=n) ht.le,stoppedProcess_eq_of_le (u:=B) (i:=n) ht.le]
  simp only [B,A,zero,n,Nat.cast_mul,Nat.cast_ofNat,zero_sub,abs_neg]
  constructor
  · rw [abs_of_nonneg (by positivity)]; linarith
  · apply lt_of_lt_of_le _ (le_abs_self _)
    nlinarith [(show 0≤(k:ℝ)*((k:ℝ)-3) from mul_nonneg (Nat.cast_nonneg _) (by linarith))]

theorem source_ruin_stopped_integrable_envelopes {Ω : Type*} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (Z n))
    (hi : iIndepFun Z P) (p : unitInterval) (hp : 0<(p:ℝ))
    (hl : ∀ k, HasLaw (Z k) (bernoulliMeasure 1 (-1) p) P)
    (a b : ℕ) (ha : 0<a) (hb : 0<b) :
    let S := simpleWalkPath Z
    let F := Filtration.natural S (fun n => (simpleWalkPath_measurable Z hm n).stronglyMeasurable)
    let T := hittingAfter S {-(a:ℝ),(b:ℝ)} 1
    let L := fun ω => (((T ω).untopD 0:ℕ):ℝ)
    let c := max (a:ℝ) b
    let d := 2*(p:ℝ)-1
    let v := 4*(p:ℝ)*(1-p)
    let A := fun n ω => S n ω-(n:ℝ)*d
    let B := fun n ω => (A n ω)^2-(n:ℝ)*v
    let H := fun ω => c+|d| * L ω
    let J := fun ω => 2*c^2+2*d^2*(L ω)^2+v*L ω
    Martingale (stoppedProcess A T) F P ∧ Martingale (stoppedProcess B T) F P ∧
    MemLp L 2 P ∧ Integrable L P ∧ Integrable H P ∧ Integrable J P ∧
    (∀ᵐ ω ∂P, ∀ n, |stoppedProcess S T n ω| ≤ c ∧
      |stoppedProcess A T n ω| ≤ H ω ∧ |stoppedProcess B T n ω| ≤ J ω) ∧
    UniformIntegrable (stoppedProcess A T) 1 P ∧ UniformIntegrable (stoppedProcess B T) 1 P := by
  intro S F T L c d v A B H J
  have hT : IsStoppingTime F T := (source_ruin_walk_and_barriers Z hm a b ha hb).2.2.2.2.2.1
  have mart := source_ruin_compensated_martingales P Z hm hi p hl
  have mom := source_ruin_stopped_moments P Z hm hi p hp hl a b ha hb
  have hL : MemLp L 2 P := (source_ruin_geometric_exit_time P Z hm hi p hp hl a b ha hb).2.2.1
  have hI := hL.integrable one_le_two
  refine ⟨(doobStopping_source_stopped_process P F A T hT).1 mart.1,
    (doobStopping_source_stopped_process P F B T hT).1 mart.2,hL,hI,
    (integrable_const c).add (hI.const_mul _),
    ((integrable_const (2*c^2)).add (hL.integrable_sq.const_mul (2*d^2))).add (hI.const_mul v),
    ?_,mom.2.2.1,mom.2.2.2.1⟩
  filter_upwards [mom.1] with ω h n
  have hn := h n
  change |stoppedProcess S T n ω| ≤ c ∧
    |stoppedProcess A T n ω| ≤ |stoppedProcess S T n ω|+|d| *L ω ∧
    |stoppedProcess B T n ω| ≤ 2*(stoppedProcess S T n ω)^2+2*d^2*(L ω)^2+v*L ω at hn
  have sq := sq_le_sq' (abs_le.mp hn.1).1 (abs_le.mp hn.1).2
  exact ⟨hn.1,hn.2.1.trans (by dsimp [H]; linarith [hn.1]),
    hn.2.2.trans (by dsimp [J]; linarith)⟩

end ProSto.Martingales
