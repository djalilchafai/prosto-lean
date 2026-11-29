import ProSto.Martingales.SourceGamblerRuinExponentialWalk
import ProSto.Martingales.SourceGamblerRuinStoppedMoments

/-! The two positive roots of the one-step exponential moment equation
determine the actual Laplace transform of the time to hit either barrier. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace ProSto.Martingales
variable {Ω : Type*} [m : MeasurableSpace Ω]

private theorem ruin_discounted_root (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (Z n)) (hi : iIndepFun Z P)
    (p : unitInterval) (hp : 0<(p:ℝ)) (hl : ∀ k, HasLaw (Z k) (bernoulliMeasure 1 (-1) p) P)
    (a b : ℕ) (ha : 0<a) (hb : 0<b) (θ r : ℝ) (hθ : 0≤θ) (hr : 0<r)
    (hroot : (p:ℝ)*r+(1-p)/r=Real.exp θ) :
    let S := simpleWalkPath Z
    let T := hittingAfter S {-(a:ℝ),(b:ℝ)} 1
    let L := fun ω => (((T ω).untopD 0:ℕ):ℝ)
    let X := stoppedValue S T
    let Y := fun ω => r^(X ω)*Real.exp (-θ*L ω)
    Integrable Y P ∧ (∫ ω, Y ω ∂P)=1 := by
  intro S T L X Y
  let F := Filtration.natural S (fun n => (simpleWalkPath_measurable Z hm n).stronglyMeasurable)
  let M := fun n ω => Real.exp (Real.log r*S n ω-(n:ℝ)*θ)
  have hz : (p:ℝ)*Real.exp (Real.log r)+(1-p)*Real.exp (-Real.log r)=Real.exp θ := by
    simpa [Real.exp_log hr,Real.exp_neg,div_eq_mul_inv] using hroot
  have hM : Martingale M F P := by
    have H := (source_ruin_exponential_walk P Z hm hi p hl (Real.log r)).2.2.2.1
    simpa only [hz,Real.log_exp] using H
  have hT : IsStoppingTime F T := (source_ruin_walk_and_barriers Z hm a b ha hb).2.2.2.2.2.1
  have finite := (source_ruin_geometric_exit_time P Z hm hi p hp hl a b ha hb).2.1.mono fun _ h => h.2.1
  have bound := (source_ruin_stopped_moments P Z hm hi p hp hl a b ha hb).1
  let c := Real.exp (|Real.log r| * max (a:ℝ) b)
  have dom : ∀ n, ∀ᵐ ω ∂P, ‖stoppedProcess M T n ω‖ ≤ c := by
    intro n
    filter_upwards [bound,finite] with ω h hf
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp hf
    change (t:WithTop ℕ)=T ω at ht
    rw [sourceStoppedProcess_of_finite_value M T n ω t ht.symm]
    have hbnd := (h n).1
    rw [sourceStoppedProcess_of_finite_value S T n ω t ht.symm] at hbnd
    change ‖Real.exp (Real.log r*S (min n t) ω-(min n t:ℕ)*θ)‖ ≤ _
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_exp.mpr
    have hlr := (le_abs_self (Real.log r*S (min n t) ω)).trans
      ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left hbnd (abs_nonneg _)))
    linarith [mul_nonneg (Nat.cast_nonneg (min n t) : (0:ℝ)≤_) hθ]
  have ui := source_uniformIntegrable_of_integrable_dominator P (stoppedProcess M T)
    (fun n => (integrable_stoppedProcess hT hM.integrable n).1) _ (integrable_const c) dom
  obtain ⟨hI,he⟩ := ((doobStopping_full_source_theorem P F M T hT).1 hM).2.2 (Or.inr (Or.inl ⟨finite,ui⟩))
  have eqY : stoppedValue M T =ᵐ[P] Y := by
    filter_upwards [finite] with ω hf
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp hf
    change (t:WithTop ℕ)=T ω at ht
    change Real.exp (Real.log r*S (T ω).untopA ω-((T ω).untopA:ℝ)*θ)=
      r^(S (T ω).untopA ω)*Real.exp (-θ*(((T ω).untopD 0:ℕ):ℝ))
    rw [←ht]
    change Real.exp (Real.log r*S t ω-(t:ℝ)*θ)=r^(S t ω)*Real.exp (-θ*t)
    rw [Real.rpow_def_of_pos hr,←Real.exp_add]; congr 1; ring
  change (∫ ω, stoppedValue M T ω ∂P)=∫ ω, M 0 ω ∂P at he
  rw [integral_congr_ae eqY] at he
  exact ⟨hI.congr eqY,he.trans (by simp [M,S,simpleWalkPath])⟩

theorem source_ruin_exit_laplace_transform (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (Z n)) (hi : iIndepFun Z P)
    (p : unitInterval) (hp : 0<(p:ℝ)) (hp₁ : (p:ℝ)<1)
    (hl : ∀ k, HasLaw (Z k) (bernoulliMeasure 1 (-1) p) P)
    (a b : ℕ) (ha : 0<a) (hb : 0<b) (θ : ℝ) (hθ : 0<θ) :
    let T := hittingAfter (simpleWalkPath Z) {-(a:ℝ),(b:ℝ)} 1
    let L := fun ω => (((T ω).untopD 0:ℕ):ℝ)
    let h := Real.exp θ
    let D := Real.sqrt (h^2-4*(p:ℝ)*(1-p))
    let r := (h-D)/(2*p)
    let s := (h+D)/(2*p)
    let l₁ := r^(-(a:ℝ))
    let l₂ := s^(-(a:ℝ))
    let u₁ := r^(b:ℝ)
    let u₂ := s^(b:ℝ)
    0<r ∧ r<s ∧ (p:ℝ)*r+(1-p)/r=h ∧ (p:ℝ)*s+(1-p)/s=h ∧ 0<l₁*u₂-l₂*u₁ ∧
    (∫ ω, Real.exp (-θ*L ω) ∂P)=(u₂-l₂+l₁-u₁)/(l₁*u₂-l₂*u₁) := by
  intro T L h D r s l₁ l₂ u₁ u₂
  let q := 1-(p:ℝ)
  have hq : 0<q := sub_pos.mpr hp₁
  have hh : 1<h := Real.one_lt_exp_iff.mpr hθ
  have disc : 0<h^2-4*(p:ℝ)*q := by dsimp [q]; nlinarith [sq_nonneg (2*(p:ℝ)-1),sq_nonneg (h-1)]
  have hD : D^2=h^2-4*(p:ℝ)*q := Real.sq_sqrt disc.le
  have hDp : 0<D := Real.sqrt_pos.mpr disc
  have hDh : D<h := by nlinarith [mul_pos hp hq]
  have hr : 0<r := div_pos (sub_pos.mpr hDh) (by positivity)
  have hrs : r<s := (div_lt_div_iff_of_pos_right (by positivity : 0<2*(p:ℝ))).mpr (by linarith)
  have hs := hr.trans hrs
  have eqr : 2*(p:ℝ)*r=h-D := by dsimp [r]; field_simp
  have eqs : 2*(p:ℝ)*s=h+D := by dsimp [s]; field_simp
  have root (z : ℝ) (hz : 0<z) (e : 2*(p:ℝ)*z=h-D ∨ 2*(p:ℝ)*z=h+D) : (p:ℝ)*z+q/z=h := by
    field_simp [hz.ne']
    apply mul_left_cancel₀ (show 4*(p:ℝ)≠0 from by positivity)
    rcases e with e|e
    · linear_combination (2*(p:ℝ)*z-h+D+2*(h-D)-2*h) * e + hD
    · linear_combination (2*(p:ℝ)*z-h-D+2*(h+D)-2*h) * e + hD
  have rroot := root r hr (Or.inl eqr)
  have sroot := root s hs (Or.inr eqs)
  have u₁p : 0<u₁ := Real.rpow_pos_of_pos hr _
  have l₂p : 0<l₂ := Real.rpow_pos_of_pos hs _
  have ulo : u₁<u₂ := Real.rpow_lt_rpow hr.le hrs (by exact_mod_cast hb)
  have llo : l₂<l₁ := by
    dsimp [l₁,l₂]; rw [Real.rpow_neg hr.le,Real.rpow_neg hs.le]
    exact inv_lt_inv₀ (Real.rpow_pos_of_pos hs _) (Real.rpow_pos_of_pos hr _) |>.mpr
      (Real.rpow_lt_rpow hr.le hrs (by exact_mod_cast ha))
  have det : 0<l₁*u₂-l₂*u₁ := sub_pos.mpr (mul_lt_mul_of_pos_right llo u₁p |>.trans
    (mul_lt_mul_of_pos_left ulo (l₂p.trans llo)))
  let X := stoppedValue (simpleWalkPath Z) T
  let f := fun ω => Real.exp (-θ*L ω)
  have R := ruin_discounted_root P Z hm hi p hp hl a b ha hb θ r hθ.le hr rroot
  have S := ruin_discounted_root P Z hm hi p hp hl a b ha hb θ s hθ.le hs sroot
  let yr := fun ω => r^(X ω)*f ω
  let ys := fun ω => s^(X ω)*f ω
  change Integrable yr P ∧ (∫ ω, yr ω ∂P)=1 at R
  change Integrable ys P ∧ (∫ ω, ys ω ∂P)=1 at S
  have ev := (source_ruin_geometric_exit_time P Z hm hi p hp hl a b ha hb).2.1
  have comb : (fun ω => (u₂-l₂)*yr ω+(l₁-u₁)*ys ω) =ᵐ[P] fun ω => (l₁*u₂-l₂*u₁)*f ω := by
    filter_upwards [ev] with ω hw
    have hX : X ω=-(a:ℝ) ∨ X ω=b := hw.2.2
    rcases hX with e|e <;> simp only [yr,ys,e,l₁,l₂,u₁,u₂] <;> ring
  have e := integral_congr_ae comb
  rw [integral_add (R.1.const_mul _) (S.1.const_mul _),integral_const_mul,integral_const_mul,integral_const_mul,R.2,S.2] at e
  exact ⟨hr,hrs,rroot,sroot,det,(eq_div_iff det.ne').mpr (by linarith only [e])⟩

end ProSto.Martingales
