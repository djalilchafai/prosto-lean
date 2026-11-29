import ProSto.Martingales.SourceNearestNeighborBlockEvents
import ProSto.Brownian.BrownianNowhereDifferentiableSmallBall
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! The normalized gain converges to a standard Gaussian, and the mass in
the original fixed interval vanishes even for a random initial point. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace ProSto.Martingales
variable {Ω : Type*} [MeasurableSpace Ω]

theorem source_iid_interval_exit_clt (P : Measure Ω) [IsProbabilityMeasure P]
    (M : ℕ → Ω → ℤ) (hm : ∀ n, Measurable (M n)) (a b : ℤ) (hab : a<b)
    (h0 : ∀ᵐ ω ∂P, M 0 ω∈Icc a b)
    (hs : ∀ n, ∀ᵐ ω ∂P, M (n+1) ω-M n ω∈({-1,0,1}:Set ℤ))
    (hi : iIndepFun (fun n ω => M (n+1) ω-M n ω) P)
    (hid : ∀ n, IdentDistrib (fun ω => M (n+1) ω-M n ω) (fun ω => M 1 ω-M 0 ω) P P)
    (mean : (∫ ω, ((M 1 ω-M 0 ω:ℤ):ℝ) ∂P)=0)
    (var : Var[fun ω => ((M 1 ω-M 0 ω:ℤ):ℝ);P]=1) :
    let T := hittingAfter M {a,b} 0
    let Y := fun n ω => ((M n ω:ℝ)-(M 0 ω:ℝ))/Real.sqrt n
    TendstoInDistribution Y atTop id (fun _ => P) (gaussianReal 0 1) ∧
    (∀ n : ℕ, P.real {ω | T ω=⊤} ≤ P.real {ω | (n:WithTop ℕ)<T ω} ∧
      P.real {ω | (n:WithTop ℕ)<T ω} ≤ P.real {ω | M n ω∈Icc a b}) ∧
    Tendsto (fun n => P.real {ω | M n ω∈Icc a b}) atTop (𝓝 0) ∧ (∀ᵐ ω ∂P, T ω≠⊤) := by
  intro T Y
  let Z := fun n ω => ((M (n+1) ω-M n ω:ℤ):ℝ)
  have mZ n : Measurable (Z n) := (measurable_of_countable _).comp ((hm _).sub (hm _))
  have var' : (∫ ω, (Z 0 ω)^2 ∂P)=1 := by
    rw [variance_eq_integral (mZ 0).aemeasurable,mean] at var
    simpa [Z] using var
  have sum (n : ℕ) (ω : Ω) : ∑ j ∈ Finset.range n, Z j ω=(M n ω:ℝ)-(M 0 ω:ℝ) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,ih]; simp only [Z,Int.cast_sub]; ring
  let G := gaussianReal 0 1
  letI : NullSingletonClass G := nullSingletonClass_gaussianReal (by norm_num : (1:ℝ≥0)≠0)
  have clt := tendstoInDistribution_inv_sqrt_mul_sum (X:=Z) (show HasLaw id G G from ⟨measurable_id.aemeasurable,Measure.map_id⟩) mean var'
    (hi.comp (fun _ (i:ℤ) => (i:ℝ)) (fun _ => measurable_of_countable _))
    (fun k => (hid k).comp (measurable_of_countable (fun i : ℤ => (i:ℝ))))
  have he (n : ℕ) (ω : Ω) : (Real.sqrt n)⁻¹*∑ j ∈ Finset.range n, Z j ω=Y n ω := by rw [sum]; dsimp [Y]; ring
  have hy : TendstoInDistribution Y atTop id (fun _ => P) G := by
    simpa only [←funext fun n => funext (he n),Z] using clt
  have mY (n) : Measurable (Y n) := (((measurable_of_countable (fun i : ℤ => (i:ℝ))).comp (hm n)).sub
    ((measurable_of_countable (fun i : ℤ => (i:ℝ))).comp (hm 0))).div_const _
  have monoAE {A B : Set Ω} (e : A ≤ᵐ[P] B) : P.real A ≤ P.real B :=
    ENNReal.toReal_mono (measure_ne_top P B) (measure_mono_ae e)
  have bounds (n : ℕ) : P.real {ω | T ω=⊤} ≤ P.real {ω | (n:WithTop ℕ)<T ω} ∧
      P.real {ω | (n:WithTop ℕ)<T ω} ≤ P.real {ω | M n ω∈Icc a b} := by
    refine ⟨measureReal_mono (fun ω h => by change (n:WithTop ℕ)<T ω; rw [show T ω=⊤ from h]; exact WithTop.coe_lt_top _),?_⟩
    apply monoAE
    filter_upwards [h0,ae_all_iff.mpr hs] with ω hinit hsteps hn
    exact (source_before_interval_boundary M a b ω hinit hsteps n hn).imp le_of_lt le_of_lt
  have lim : Tendsto (fun n => P.real {ω | M n ω∈Icc a b}) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let r := ε/4
    have hr : 0<r := by dsimp [r]; positivity
    let C := Icc (-r) r
    have gbound : G.real C ≤ 2*r := by
      have hh := Brownian.brownianNowhere_gaussian_small_ball 1 (by norm_num) r hr.le
      have seteq : {x : ℝ | |x|≤r}=C := by ext x; simp [C,abs_le]
      simpa [G,seteq] using hh
    have front : G (frontier C)=0 := by
      rw [show frontier C={-r,r} from frontier_Icc (by linarith : -r≤r)]
      exact (Set.finite_singleton r).insert (-r) |>.measure_zero G
    have weak := hy.tendsto
    simp only [Measure.map_id] at weak
    have hmass := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' weak (E:=C) front
    have realMass := (ENNReal.tendsto_toReal (measure_ne_top G C)).comp hmass
    have port : Tendsto (fun n => P.real ((Y n) ⁻¹' C)) atTop (𝓝 (G.real C)) := by
      change Tendsto (fun n => ((P.map (Y n)) C).toReal) atTop (𝓝 (G C).toReal) at realMass
      simpa only [measureReal_def,Measure.map_apply (mY _) (show MeasurableSet C from measurableSet_Icc)] using realMass
    have small := port.eventually_lt_const (by dsimp [r] at gbound; linarith : G.real C < ε)
    have growth := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (((b:ℝ)-a)/r+1)
    filter_upwards [small,growth] with n hmassn hlarge
    change ((b:ℝ)-a)/r+1 ≤ Real.sqrt n at hlarge
    have width : 0<(b:ℝ)-(a:ℝ) := by exact_mod_cast sub_pos.mpr hab
    have sqpos : 0<Real.sqrt (n:ℝ) := by linarith [div_pos width hr]
    have scale : (b:ℝ)-a ≤ r*Real.sqrt n := by
      have hle : ((b:ℝ)-a)/r ≤ Real.sqrt n := by linarith
      linarith [(div_le_iff₀ hr).mp hle]
    have comp : P.real {ω | M n ω ∈ Icc a b} ≤ P.real (Y n ⁻¹' C) := by
      apply monoAE
      filter_upwards [h0] with ω hinit hn
      change -r ≤ ((M n ω:ℝ)-(M 0 ω:ℝ))/Real.sqrt n ∧ _≤r
      have lo : (a:ℝ)≤M n ω := by exact_mod_cast hn.1
      have up : (M n ω:ℝ)≤b := by exact_mod_cast hn.2
      have lo₀ : (a:ℝ)≤M 0 ω := by exact_mod_cast hinit.1
      have up₀ : (M 0 ω:ℝ)≤b := by exact_mod_cast hinit.2
      exact ⟨(le_div_iff₀ sqpos).mpr (by nlinarith),(div_le_iff₀ sqpos).mpr (by linarith)⟩
    simpa only [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg] using comp.trans_lt hmassn
  have zero := le_of_tendsto_of_tendsto' tendsto_const_nhds lim (fun n => (bounds n).1.trans (bounds n).2)
  have pz : P.real {ω | T ω=⊤}=0 := le_antisymm zero measureReal_nonneg
  exact ⟨hy,bounds,lim,ae_iff.mpr (by simpa only [not_not] using ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp pz))⟩

end ProSto.Martingales
