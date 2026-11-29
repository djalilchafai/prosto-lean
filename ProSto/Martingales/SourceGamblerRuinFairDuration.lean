import ProSto.Martingales.SourceGamblerRuinStoppedMoments

/-! Exact winning probability and mean duration of the original fair game. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace ProSto.Martingales
variable {Ω : Type*} [m : MeasurableSpace Ω]

theorem source_ruin_terminal_payoff (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ)
    (hm : Measurable X) (l u : ℝ) (hne : l ≠ u) (hs : ∀ᵐ ω ∂P, X ω=l ∨ X ω=u) :
    let pl := P.real {ω | X ω=l}
    let pu := P.real {ω | X ω=u}
    pl+pu=1 ∧ ∀ f : ℝ → ℝ, (∫ ω, f (X ω) ∂P)=f l*pl+f u*pu := by
  intro pl pu
  let A := {ω | X ω=l}
  let B := {ω | X ω=u}
  have ha : MeasurableSet A := measurableSet_eq_fun hm measurable_const
  have hb : MeasurableSet B := measurableSet_eq_fun hm measurable_const
  have avg (f : ℝ → ℝ) : (∫ ω, f (X ω) ∂P)=f l*pl+f u*pu := by
    have eqf : (fun ω => f (X ω)) =ᵐ[P] (fun ω =>
        A.indicator (fun _ => f l) ω+B.indicator (fun _ => f u) ω) := by
      filter_upwards [hs] with ω hw
      rcases hw with h|h <;> simp [A,B,h,hne,hne.symm]
    rw [integral_congr_ae eqf,integral_add ((integrable_const _).indicator ha) ((integrable_const _).indicator hb),
      integral_indicator_const _ ha,integral_indicator_const _ hb]
    simp [pl,pu,A,B,smul_eq_mul,mul_comm]
  exact ⟨by simpa using (avg (fun _ => 1)).symm,avg⟩

theorem source_ruin_fair_probability_and_duration (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (Z n)) (hi : iIndepFun Z P)
    (p : unitInterval) (hp : (p:ℝ)=1/2) (hl : ∀ k, HasLaw (Z k) (bernoulliMeasure 1 (-1) p) P)
    (a b : ℕ) (ha : 0<a) (hb : 0<b) :
    let S := simpleWalkPath Z
    let T := hittingAfter S {-(a:ℝ),(b:ℝ)} 1
    let L := fun ω => (((T ω).untopD 0:ℕ):ℝ)
    let X := stoppedValue S T
    let pl := P.real {ω | X ω = -(a:ℝ)}
    let pu := P.real {ω | X ω = (b:ℝ)}
    1-(p:ℝ)=1/2 ∧ 2*(p:ℝ)-1=0 ∧ 4*(p:ℝ)*(1-p)=1 ∧
    (∫ ω, X ω ∂P)=0 ∧ (∫ ω, X ω ∂P)= -(a:ℝ)*pl+b*pu ∧
    (∫ ω, L ω ∂P)=(∫ ω, (X ω)^2 ∂P) ∧
    (∫ ω, (X ω)^2 ∂P)=(a:ℝ)^2*pl+(b:ℝ)^2*pu ∧
    pl+pu=1 ∧ pu=(a:ℝ)/(a+b) ∧ (∫ ω, L ω ∂P)=(a:ℝ)*b := by
  intro S T L X pl pu
  have hp₀ : 0<(p:ℝ) := by rw [hp]; norm_num
  have mom := (source_ruin_stopped_moments P Z hm hi p hp₀ hl a b ha hb).2.2.2.2
  change (∫ ω, X ω ∂P)=_ ∧ (∫ ω, (X ω-_*L ω)^2 ∂P)=_ at mom
  norm_num [hp] at mom
  have ends := (source_ruin_geometric_exit_time P Z hm hi p hp₀ hl a b ha hb).2.1.mono fun _ h => h.2.2
  have hT := (source_ruin_walk_and_barriers Z hm a b ha hb).2.2.2.2.2.1
  have hS := Filtration.stronglyAdapted_natural (fun n => (simpleWalkPath_measurable Z hm n).stronglyMeasurable)
  have hmX : Measurable X := (measurable_stoppedValue hS.isStronglyProgressive_of_discrete hT).mono hT.measurableSpace_le le_rfl
  have hpos : 0<(a:ℝ)+(b:ℝ) := by exact_mod_cast Nat.add_pos_left ha b
  have pay := source_ruin_terminal_payoff P X hmX (-(a:ℝ)) b (by linarith) ends
  have sum : pl+pu=1 := pay.1
  have first : (∫ ω, X ω ∂P)= -(a:ℝ)*pl+b*pu := pay.2 id
  have second : (∫ ω, (X ω)^2 ∂P)=(a:ℝ)^2*pl+(b:ℝ)^2*pu := by
    calc
      _ = (-(a:ℝ))^2*pl+(b:ℝ)^2*pu := pay.2 (fun t => t^2)
      _ = _ := by ring
  have win : pu=(a:ℝ)/(a+b) := (eq_div_iff hpos.ne').mpr (by nlinarith [congrArg (fun z => (a:ℝ)*z) sum,mom.1,first])
  have bal : (a:ℝ)*pl=b*pu := by linarith [mom.1,first]
  refine ⟨by rw [hp];norm_num,by rw [hp];norm_num,by rw [hp];norm_num,mom.1,first,mom.2.symm,second,sum,win,?_⟩
  rw [←mom.2,second]
  nlinarith [congrArg (fun z => (a:ℝ)*z) bal,congrArg (fun z => (b:ℝ)*z) bal,
    congrArg (fun z => (a:ℝ)*b*z) sum]

end ProSto.Martingales
