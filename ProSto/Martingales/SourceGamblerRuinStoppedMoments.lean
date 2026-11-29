import ProSto.Martingales.SourceGamblerRuinExitTime
import ProSto.Martingales.RandomStoppingSourceUniformIntegrability

/-! Bounds and Doob identities for the two compensated gambler's ruin walks. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Martingales
variable {Ω : Type*} [m : MeasurableSpace Ω]

theorem source_ruin_stopped_moments (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (Z n)) (hi : iIndepFun Z P)
    (p : unitInterval) (hp : 0 < (p:ℝ)) (hl : ∀ k, HasLaw (Z k) (bernoulliMeasure 1 (-1) p) P)
    (a b : ℕ) (ha : 0<a) (hb : 0<b) :
    let S := simpleWalkPath Z
    let T := hittingAfter S {-(a:ℝ),(b:ℝ)} 1
    let L := fun ω => (((T ω).untopD 0:ℕ):ℝ)
    let d := 2*(p:ℝ)-1
    let v := 4*(p:ℝ)*(1-p)
    let A := fun n ω => S n ω-(n:ℝ)*d
    let B := fun n ω => (A n ω)^2-(n:ℝ)*v
    let U := stoppedProcess S T
    let X := stoppedValue S T
    (∀ᵐ ω ∂P, ∀ n, |U n ω| ≤ max (a:ℝ) b ∧
      |stoppedProcess A T n ω| ≤ |U n ω|+|d| *L ω ∧
      |stoppedProcess B T n ω| ≤ 2*(U n ω)^2+2*d^2*(L ω)^2+v*L ω) ∧
    (∀ n, Integrable (fun ω => |U n ω|+|d| *L ω) P ∧
      Integrable (fun ω => 2*(U n ω)^2+2*d^2*(L ω)^2+v*L ω) P) ∧
    UniformIntegrable (stoppedProcess A T) 1 P ∧ UniformIntegrable (stoppedProcess B T) 1 P ∧
    (∫ ω, X ω ∂P)=d*(∫ ω, L ω ∂P) ∧ (∫ ω, (X ω-d*L ω)^2 ∂P)=v*(∫ ω, L ω ∂P) := by
  intro S T L d v A B U X
  let F := Filtration.natural S (fun n => (simpleWalkPath_measurable Z hm n).stronglyMeasurable)
  have hS : StronglyAdapted F S := Filtration.stronglyAdapted_natural _
  have hT : IsStoppingTime F T := (source_ruin_walk_and_barriers Z hm a b ha hb).2.2.2.2.2.1
  have geo := source_ruin_geometric_exit_time P Z hm hi p hp hl a b ha hb
  have hL : MemLp L 2 P := geo.2.2.1
  have hLI := hL.integrable one_le_two
  have finite : ∀ᵐ ω ∂P, T ω ≠ ⊤ := geo.2.1.mono fun _ h => h.2.1
  have sign := (source_ruin_signed_stakes P Z hm hi p hl).2.1
  have hA : Martingale A F P := (source_ruin_compensated_martingales P Z hm hi p hl).1
  have hB : Martingale B F P := (source_ruin_compensated_martingales P Z hm hi p hl).2
  have vpos : 0 ≤ v := mul_nonneg (mul_nonneg (by norm_num) p.prop.1) (sub_nonneg.mpr p.prop.2)
  let c := max (a:ℝ) b
  have cap (x:ℝ) (lx : -(a:ℝ) ≤ x) (ux : x ≤ b) : |x| ≤ c :=
    abs_le.mpr ⟨by dsimp [c]; linarith [le_max_left (a:ℝ) (b:ℝ)], ux.trans (le_max_right _ _)⟩
  have bd : ∀ᵐ ω ∂P, ∀ n, |U n ω| ≤ c ∧ |stoppedProcess A T n ω| ≤ |U n ω|+|d| *L ω ∧
      |stoppedProcess B T n ω| ≤ 2*(U n ω)^2+2*d^2*(L ω)^2+v*L ω := by
    filter_upwards [sign,geo.2.1] with ω hsign hfin n
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp hfin.2.1
    change (t:WithTop ℕ)=T ω at ht
    have stop (Y : ℕ → Ω → ℝ) := sourceStoppedProcess_of_finite_value Y T n ω t ht.symm
    have hv : L ω=(t:ℝ) := by change (((T ω).untopD 0:ℕ):ℝ)=_; rw [←ht]; rfl
    let j := min n t
    have hj : j≤t := min_le_right _ _
    have hjr : (j:ℝ) ≤ t := by exact_mod_cast hj
    have hj₀ : (0:ℝ) ≤ j := Nat.cast_nonneg _
    have ht₀ : (0:ℝ) ≤ t := Nat.cast_nonneg _
    have hx : |S j ω| ≤ c := by
      rcases hj.lt_or_eq with hlt|he
      · have hh := (source_ruin_walk_until_exit Z a b ha hb ω hsign).1 j (by change (j:WithTop ℕ) < T ω; rw [←ht]; exact WithTop.coe_lt_coe.mpr hlt)
        exact cap _ hh.1.le hh.2.le
      · have htX : X ω = S t ω := by change S (T ω).untopA ω = _; rw [←ht]; rfl
        have hx := hfin.2.2
        change X ω = -(a:ℝ) ∨ X ω = b at hx
        rw [htX] at hx
        rcases hx with lo|up
        · rw [he,lo,abs_neg,abs_of_nonneg (Nat.cast_nonneg _)]; exact le_max_left _ _
        · rw [he,up,abs_of_nonneg (Nat.cast_nonneg _)]; exact le_max_right _ _
    change |stoppedProcess S T n ω| ≤ c ∧ _
    simp only [U,stop S,stop A,stop B,hv]
    change |S j ω| ≤ c ∧ |S j ω-(j:ℝ)*d| ≤ |S j ω|+|d| *t ∧
      |(S j ω-(j:ℝ)*d)^2-(j:ℝ)*v| ≤ 2*(S j ω)^2+2*d^2*(t:ℝ)^2+v*t
    have boundA := abs_sub (S j ω) ((j:ℝ)*d)
    rw [abs_mul,abs_of_nonneg hj₀] at boundA
    have boundB := abs_sub ((S j ω-(j:ℝ)*d)^2) ((j:ℝ)*v)
    rw [abs_of_nonneg (sq_nonneg (S j ω-(j:ℝ)*d)),abs_of_nonneg (mul_nonneg hj₀ vpos)] at boundB
    exact ⟨hx,by linarith [mul_le_mul_of_nonneg_right hjr (abs_nonneg d)],by
      nlinarith [sq_nonneg (S j ω+(j:ℝ)*d),mul_le_mul_of_nonneg_left
        (sq_le_sq' (by linarith : -(t:ℝ) ≤ j) hjr) (sq_nonneg d),
        mul_le_mul_of_nonneg_right hjr vpos]⟩
  have hu (n) : MemLp (U n) 2 P := MemLp.of_bound
    ((((hS.isStronglyProgressive_of_discrete.stoppedProcess hT).stronglyAdapted n).mono
      (F.le n)).aestronglyMeasurable) c (bd.mono fun _ h => (h n).1)
  have IA (x : Ω → ℝ) (hx : Integrable x P) : Integrable (fun ω => x ω+|d| *L ω) P :=
    hx.add (hLI.const_mul _)
  have IB (x : Ω → ℝ) (hx : Integrable x P) :
      Integrable (fun ω => 2*x ω+2*d^2*(L ω)^2+v*L ω) P :=
    ((hx.const_mul 2).add (hL.integrable_sq.const_mul _)).add (hLI.const_mul v)
  have uiA := source_uniformIntegrable_of_integrable_dominator P (stoppedProcess A T)
    (fun n => (integrable_stoppedProcess hT hA.integrable n).1) _ (IA _ (integrable_const c))
    (fun n => bd.mono fun ω h => by have hh := h n; rw [Real.norm_eq_abs]; linarith [hh.1,hh.2.1])
  have uiB := source_uniformIntegrable_of_integrable_dominator P (stoppedProcess B T)
    (fun n => (integrable_stoppedProcess hT hB.integrable n).1) _ (IB _ (integrable_const (c^2)))
    (fun n => bd.mono fun ω h => by
      have hh := h n
      have sq := sq_le_sq' (abs_le.mp hh.1).1 (abs_le.mp hh.1).2
      rw [Real.norm_eq_abs]; linarith [hh.2.2,sq])
  have exA := (((doobStopping_full_source_theorem P F A T hT).1 hA).2.2 (Or.inr (Or.inl ⟨finite,uiA⟩))).2
  have exB := (((doobStopping_full_source_theorem P F B T hT).1 hB).2.2 (Or.inr (Or.inl ⟨finite,uiB⟩))).2
  have heA : stoppedValue A T =ᵐ[P] (fun ω => X ω-d*L ω) := by
    filter_upwards [finite] with ω h
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp h
    change S (T ω).untopA ω-((T ω).untopA:ℝ)*d = S (T ω).untopA ω-d*(((T ω).untopD 0:ℕ):ℝ)
    rw [←ht]; change _-(t:ℝ)*d=_-d*t; ring
  have heB : stoppedValue B T =ᵐ[P] (fun ω => (X ω-d*L ω)^2-v*L ω) := by
    filter_upwards [finite,heA] with ω h ha'
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp h
    change (stoppedValue A T ω)^2-((T ω).untopA:ℝ)*v = _
    rw [ha']; change _-((T ω).untopA:ℝ)*v=_-v*(((T ω).untopD 0:ℕ):ℝ)
    rw [←ht]; change _-(t:ℝ)*v=_-v*t; ring
  have hmX : Measurable X := (measurable_stoppedValue hS.isStronglyProgressive_of_discrete hT).mono
    hT.measurableSpace_le le_rfl
  have hx2 : MemLp X 2 P := MemLp.of_bound hmX.aestronglyMeasurable c (geo.2.1.mono fun ω h => by
    rcases h.2.2 with hl|hr
    · change X ω=-(a:ℝ) at hl; rw [hl]; simp [c]
    · change X ω=(b:ℝ) at hr; rw [hr]; simp [c])
  change (∫ ω, stoppedValue A T ω ∂P) = ∫ ω, A 0 ω ∂P at exA
  change (∫ ω, stoppedValue B T ω ∂P) = ∫ ω, B 0 ω ∂P at exB
  rw [integral_congr_ae heA,integral_sub (hx2.integrable one_le_two) (hLI.const_mul d),integral_const_mul] at exA
  have hxI : Integrable (fun ω => (X ω-d*L ω)^2) P := (hx2.sub (hL.const_mul d)).integrable_sq
  rw [integral_congr_ae heB,integral_sub hxI (hLI.const_mul v),
    integral_const_mul] at exB
  have A0 : A 0=0 := by funext ω; simp [A,S,simpleWalkPath]
  have B0 : B 0=0 := by funext ω; simp [B,A,S,simpleWalkPath]
  rw [A0] at exA
  rw [B0] at exB
  simp only [Pi.zero_apply,integral_zero] at exA exB
  exact ⟨bd,fun n => ⟨IA _ ((hu n).integrable one_le_two).abs,IB _ (hu n).integrable_sq⟩,
    uiA,uiB,by linarith,by linarith⟩

end ProSto.Martingales
