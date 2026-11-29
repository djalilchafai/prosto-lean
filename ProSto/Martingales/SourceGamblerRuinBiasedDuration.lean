import ProSto.Martingales.SourceGamblerRuinExponentialWalk
import ProSto.Martingales.SourceGamblerRuinFairDuration

/-! The stopped ratio martingale computes the exact biased ruin law and duration. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace ProSto.Martingales

private theorem ruin_ratio_probability_algebra (p q : ℝ) (hp : 0<p) (hq : 0<q)
    (hneq : q≠p) (a b : ℕ) (ha : 0<a) (w : ℝ)
    (h : 1=((q/p)^b-((q/p)^a)⁻¹)*w+((q/p)^a)⁻¹) :
    w=(p^b*q^a-p^(a+b))/(q^(a+b)-p^(a+b)) := by
  apply (eq_div_iff (sub_ne_zero.mpr (fun e => hneq ((pow_left_inj₀ hq.le hp.le (by omega : a+b≠0)).mp e)))).mpr
  rw [pow_add,pow_add]
  simp only [div_pow,inv_div] at h
  field_simp [hp.ne',hq.ne'] at h
  linarith only [h]

theorem source_ruin_biased_probability_and_duration {Ω : Type*} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (Z n)) (hi : iIndepFun Z P)
    (p : unitInterval) (hp : 0<(p:ℝ)) (hp₁ : (p:ℝ)<1) (hbias : (p:ℝ)≠1/2)
    (hl : ∀ k, HasLaw (Z k) (bernoulliMeasure 1 (-1) p) P)
    (a b : ℕ) (ha : 0<a) (hb : 0<b) :
    let S := simpleWalkPath Z
    let T := hittingAfter S {-(a:ℝ),(b:ℝ)} 1
    let L := fun ω => (((T ω).untopD 0:ℕ):ℝ)
    let X := stoppedValue S T
    let q := 1-(p:ℝ)
    let r := q/p
    let C := fun n ω => r ^ (S n ω)
    let w := P.real {ω | X ω=(b:ℝ)}
    let ans := ((p:ℝ)^b*q^a-(p:ℝ)^(a+b))/(q^(a+b)-(p:ℝ)^(a+b))
    (∃ c : ℝ, ∀ᵐ ω ∂P, ∀ n, |stoppedProcess C T n ω| ≤ c) ∧
    (∫ ω, C 0 ω ∂P)=1 ∧ (∫ ω, C 0 ω ∂P)=(∫ ω, stoppedValue C T ω ∂P) ∧
    (∫ ω, stoppedValue C T ω ∂P)=(r^(b:ℝ)-r^(-(a:ℝ)))*w+r^(-(a:ℝ)) ∧
    w=ans ∧ (∫ ω, L ω ∂P)=(∫ ω, X ω ∂P)/(2*p-1) ∧
    (∫ ω, L ω ∂P)=(1/((p:ℝ)-q))*(((a:ℝ)+b)*ans-a) := by
  intro S T L X q r C w ans
  let F := Filtration.natural S (fun n => (simpleWalkPath_measurable Z hm n).stronglyMeasurable)
  have hmart : Martingale C F P := (source_ruin_ratio_martingale P Z hm hi p hp hp₁ hl).2
  have hT : IsStoppingTime F T := (source_ruin_walk_and_barriers Z hm a b ha hb).2.2.2.2.2.1
  have event := (source_ruin_geometric_exit_time P Z hm hi p hp hl a b ha hb).2.1
  have finite : ∀ᵐ ω ∂P, T ω≠⊤ := event.mono fun _ h => h.2.1
  have mom := source_ruin_stopped_moments P Z hm hi p hp hl a b ha hb
  have hq : 0<q := sub_pos.mpr hp₁
  have hr : 0<r := div_pos hq hp
  let M := max (a:ℝ) b
  let c := max (r^M) (r^(-M))
  have bound : ∀ᵐ ω ∂P, ∀ n, |stoppedProcess C T n ω| ≤ c := by
    filter_upwards [mom.1] with ω hw n
    change |r^(stoppedProcess S T n ω)| ≤ c
    have hs := abs_le.mp (hw n).1
    rw [abs_of_nonneg (Real.rpow_nonneg hr.le _)]
    rcases le_total 1 r with h|h
    · exact (Real.rpow_le_rpow_of_exponent_le h hs.2).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow_of_exponent_ge hr h hs.1).trans (le_max_right _ _)
  have ui := source_uniformIntegrable_of_integrable_dominator P (stoppedProcess C T)
    (fun n => (integrable_stoppedProcess hT hmart.integrable n).1) _ (integrable_const c)
    (fun n => bound.mono fun _ h => h n)
  have stop := (((doobStopping_full_source_theorem P F C T hT).1 hmart).2.2 (Or.inr (Or.inl ⟨finite,ui⟩))).2
  have init : (∫ ω, C 0 ω ∂P)=1 := by simp [C,S,simpleWalkPath]
  let l := P.real {ω | X ω = -(a:ℝ)}
  have hmX : Measurable X := (measurable_stoppedValue
    (Filtration.stronglyAdapted_natural (fun n => (simpleWalkPath_measurable Z hm n).stronglyMeasurable)).isStronglyProgressive_of_discrete
    hT).mono hT.measurableSpace_le le_rfl
  have pay := source_ruin_terminal_payoff P X hmX (-(a:ℝ)) b (by norm_cast; omega)
    (event.mono fun _ h => h.2.2)
  have sum : l+w=1 := pay.1
  have eq : (∫ ω, stoppedValue C T ω ∂P)=(r^(b:ℝ)-r^(-(a:ℝ)))*w+r^(-(a:ℝ)) := by
    have hh : (∫ ω, stoppedValue C T ω ∂P)=r^(-(a:ℝ))*l+r^(b:ℝ)*w := pay.2 (fun x => r^x)
    rw [hh]
    linarith only [congrArg (fun t => r^(-(a:ℝ))*t) sum]
  have eq1 : 1=(r^(b:ℝ)-r^(-(a:ℝ)))*w+r^(-(a:ℝ)) := init.symm.trans (stop.symm.trans eq)
  rw [Real.rpow_neg hr.le,Real.rpow_natCast,Real.rpow_natCast] at eq1
  have ne : (p:ℝ) ≠ q := by dsimp [q]; intro hh; apply hbias; linarith
  have win : w=ans := ruin_ratio_probability_algebra _ _ hp hq ne.symm a b ha w eq1
  have nonzero : 2*(p:ℝ)-1≠0 := by intro hh; apply hbias; linarith
  have time : (∫ ω, L ω ∂P)=(∫ ω, X ω ∂P)/(2*p-1) :=
    (eq_div_iff nonzero).mpr (by rw [mul_comm]; exact mom.2.2.2.2.1.symm)
  have gain : (∫ ω, X ω ∂P) = -(a:ℝ)*l+b*w := pay.2 id
  refine ⟨⟨c,bound⟩,init,stop.symm,eq,win,time,?_⟩
  rw [time,gain,←win,show (p:ℝ)-q=2*p-1 from by dsimp [q]; ring]
  have hh : -(a:ℝ)*l+b*w=((a:ℝ)+b)*w-a := by linarith only [congrArg (fun t => (a:ℝ)*t) sum]
  rw [hh]; ring

end ProSto.Martingales
