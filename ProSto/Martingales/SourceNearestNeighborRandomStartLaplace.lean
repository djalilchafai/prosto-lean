import ProSto.Martingales.SourceSignedMartingaleExponential

/-! Laplace transform for both barriers with an original random starting level. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace ProSto.Martingales
variable {Ω : Type*} [m : MeasurableSpace Ω]

private theorem source_signed_discounted_boundary (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℕ m) (X : ℕ → Ω → ℝ) (mart : Martingale X F P) (c : ℝ)
    (start : ∀ᵐ ω ∂P, |X 0 ω| ≤ c)
    (step : ∀ᵐ ω ∂P, ∀ n, X (n+1) ω-X n ω=1 ∨ X (n+1) ω-X n ω = -1)
    (T : Ω → WithTop ℕ) (hT : IsStoppingTime F T) (hf : ∀ᵐ ω ∂P, T ω≠⊤)
    (bd : ∀ᵐ ω ∂P, ∀ n, |stoppedProcess X T n ω| ≤ c)
    (θ r : ℝ) (hθ : 0≤θ) (hr : 0<r) (e : r+r⁻¹=2*Real.exp θ) :
    let D := fun ω => Real.exp (-θ*(((T ω).untopD 0:ℕ):ℝ))
    let Y := fun ω => r^(stoppedValue X T ω)*D ω
    Integrable Y P ∧ (∫ ω, Y ω ∂P)=∫ ω, r^(X 0 ω) ∂P := by
  intro D Y
  let W := fun n ω => Real.exp (Real.log r*X n ω-(n:ℝ)*θ)
  have hW : Martingale W F P := source_signed_martingale_exponential P F X mart c start step θ r hθ hr e
  have dom : ∀ n, ∀ᵐ ω ∂P, ‖stoppedProcess W T n ω‖ ≤ Real.exp (|Real.log r| *c) := by
    intro n
    filter_upwards [hf,bd] with ω h b
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp h
    have hb := b n
    rw [sourceStoppedProcess_of_finite_value X T n ω t ht.symm] at hb
    rw [sourceStoppedProcess_of_finite_value W T n ω t ht.symm]
    change |X (min n t) ω| ≤ c at hb
    change ‖Real.exp (Real.log r*X (min n t) ω-(min n t:ℕ)*θ)‖ ≤ _
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_exp.mpr
    have hh := le_abs_self (Real.log r*X (min n t) ω)
    rw [abs_mul] at hh
    linarith [mul_le_mul_of_nonneg_left hb (abs_nonneg (Real.log r)),
      mul_nonneg (Nat.cast_nonneg (min n t) : (0:ℝ)≤_) hθ]
  have ui := source_uniformIntegrable_of_integrable_dominator P (stoppedProcess W T)
    (fun n => (integrable_stoppedProcess hT hW.integrable n).1) _ (integrable_const _) dom
  obtain ⟨hi,he⟩ := ((doobStopping_full_source_theorem P F W T hT).1 hW).2.2 (Or.inr (Or.inl ⟨hf,ui⟩))
  have eqY : stoppedValue W T =ᵐ[P] Y := by
    filter_upwards [hf] with ω h
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp h
    change Real.exp (Real.log r*X (T ω).untopA ω-((T ω).untopA:ℝ)*θ) =
      r^(X (T ω).untopA ω)*Real.exp (-θ*(((T ω).untopD 0:ℕ):ℝ))
    rw [←ht]; change Real.exp (Real.log r*X t ω-(t:ℝ)*θ)=r^(X t ω)*Real.exp (-θ*t)
    rw [Real.rpow_def_of_pos hr,←Real.exp_add]; congr 1; ring
  change (∫ ω, stoppedValue W T ω ∂P) = ∫ ω, W 0 ω ∂P at he
  rw [integral_congr_ae eqY] at he
  exact ⟨hi.congr eqY,by simpa [W,Real.rpow_def_of_pos hr] using he⟩

theorem source_random_start_interval_laplace (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℕ m) (M : ℕ → Ω → ℤ) (mart : Martingale (fun n ω => (M n ω:ℝ)) F P)
    (a b : ℤ) (hab : a<b) (h0 : ∀ᵐ ω ∂P, M 0 ω∈Icc a b)
    (step : ∀ᵐ ω ∂P, ∀ n, M (n+1) ω-M n ω=1 ∨ M (n+1) ω-M n ω = -1)
    (hf : ∀ᵐ ω ∂P, hittingAfter M {a,b} 0 ω≠⊤) (θ : ℝ) (hθ : 0<θ) :
    let h := Real.exp θ
    let s := h+Real.sqrt (h^2-1)
    let r := s⁻¹
    let d := (b:ℝ)-a
    let x := fun ω => (M 0 ω:ℝ)-a
    let T := hittingAfter M {a,b} 0
    0<r ∧ r<1 ∧ 1<s ∧ r+r⁻¹=2*h ∧ s+s⁻¹=2*h ∧ 0<s^d-r^d ∧
    (∫ ω, Real.exp (-θ*(((T ω).untopD 0:ℕ):ℝ)) ∂P)=
      ((s^d-1)*(∫ ω,r^(x ω) ∂P)+(1-r^d)*(∫ ω,s^(x ω) ∂P))/(s^d-r^d) := by
  intro h s r d x T
  let X := fun n ω => (M n ω:ℝ)-a
  have mX : Martingale X F P := mart.sub (martingale_const F P (a:ℝ))
  have hpos : 1<h := Real.one_lt_exp_iff.mpr hθ
  have discr : 0<h^2-1 := by nlinarith [sq_nonneg (h-1)]
  have hs : 1<s := by dsimp [s]; linarith [Real.sqrt_pos.mpr discr]
  have hs₀ := zero_lt_one.trans hs
  have hr : 0<r := inv_pos.mpr hs₀
  have hr₁ : r<1 := inv_lt_one_of_one_lt₀ hs
  have sum : s+s⁻¹=2*h := by
    have ss : s^2-2*h*s+1=0 := by dsimp [s]; nlinarith [Real.sq_sqrt discr.le]
    apply mul_right_cancel₀ hs₀.ne'
    rw [add_mul,inv_mul_cancel₀ hs₀.ne']; nlinarith
  have sum' : r+r⁻¹=2*h := by simpa [r,add_comm] using sum
  have dp : 0<d := by dsimp [d]; exact_mod_cast sub_pos.mpr hab
  have det := sub_pos.mpr (Real.rpow_lt_rpow hr.le (hr₁.trans hs) dp)
  have ini : ∀ᵐ ω ∂P, |X 0 ω| ≤ d := h0.mono fun ω ii => by
    have lo : (a:ℝ)≤M 0 ω := by exact_mod_cast ii.1
    have up : (M 0 ω:ℝ)≤b := by exact_mod_cast ii.2
    dsimp [X,d]; rw [abs_of_nonneg (sub_nonneg.mpr lo)]; linarith
  have signs : ∀ᵐ ω ∂P, ∀ n, X (n+1) ω-X n ω=1 ∨ X (n+1) ω-X n ω = -1 := by
    filter_upwards [step] with ω hw n
    have e : X (n+1) ω-X n ω = ((M (n+1) ω-M n ω:ℤ):ℝ) := by simp [X]
    rcases hw n with w|w <;> simp [e,w]
  have adapt : Adapted F M := fun n => by simpa only [Function.comp_def,Int.floor_intCast] using Int.measurable_floor.comp (mart.stronglyAdapted n).measurable
  have stop : IsStoppingTime F T := adapt.isStoppingTime_hittingAfter (by measurability)
  have finend : ∀ᵐ ω ∂P, stoppedValue X T ω=0 ∨ stoppedValue X T ω=d := by
    filter_upwards [hf] with ω hw
    have e := hittingAfter_mem_set_of_ne_top hw
    change M (T ω).untopA ω ∈ ({a,b}:Set ℤ) at e
    change (M (T ω).untopA ω:ℝ)-a=0 ∨ (M (T ω).untopA ω:ℝ)-a=d
    rcases e with e|e
    · simp [e]
    · right; rw [show M (T ω).untopA ω=b from e]
  have bd : ∀ᵐ ω ∂P, ∀ n, |stoppedProcess X T n ω| ≤ d := by
    filter_upwards [hf,h0,step,finend] with ω hw init hn hend n
    by_cases early : (n:WithTop ℕ)<T ω
    · rw [stoppedProcess_eq_of_le (u:=X) (i:=n) early.le]
      have ints := source_before_interval_boundary M a b ω init (fun j => by rcases hn j with h|h <;> simp [h]) n early
      have lo : (a:ℝ)≤M n ω := by exact_mod_cast ints.1.le
      have up : (M n ω:ℝ)≤b := by exact_mod_cast ints.2.le
      dsimp [X,d]; rw [abs_of_nonneg (sub_nonneg.mpr lo)]; linarith
    · rw [stoppedProcess_eq_of_ge (u:=X) (i:=n) (le_of_not_gt early)]
      change |stoppedValue X T ω| ≤ d
      rcases hend with e|e <;> simp [e,abs_of_nonneg dp.le,dp.le]
  let f := fun ω => Real.exp (-θ*(((T ω).untopD 0:ℕ):ℝ))
  let yr := fun ω => r^(stoppedValue X T ω)*f ω
  let ys := fun ω => s^(stoppedValue X T ω)*f ω
  have R := source_signed_discounted_boundary P F X mX d ini signs T stop hf bd θ r hθ.le hr sum'
  have S := source_signed_discounted_boundary P F X mX d ini signs T stop hf bd θ s hθ.le hs₀ sum
  change Integrable yr P ∧ (∫ ω, yr ω ∂P)=∫ ω,r^(x ω) ∂P at R
  change Integrable ys P ∧ (∫ ω, ys ω ∂P)=∫ ω,s^(x ω) ∂P at S
  have mix : (fun ω => (s^d-1)*yr ω+(1-r^d)*ys ω) =ᵐ[P] fun ω => (s^d-r^d)*f ω := by
    filter_upwards [finend] with ω he
    rcases he with e|e <;> simp only [yr,ys,e,Real.rpow_zero] <;> ring
  have eq := integral_congr_ae mix
  rw [integral_add (R.1.const_mul _) (S.1.const_mul _),integral_const_mul,integral_const_mul,integral_const_mul,R.2,S.2] at eq
  exact ⟨hr,hr₁,hs,sum',sum,det,(eq_div_iff det.ne').mpr (by linarith only [eq])⟩

end ProSto.Martingales
