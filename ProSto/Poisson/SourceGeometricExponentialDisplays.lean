import ProSto.Poisson.GeoExpFullSourceTheorem
import ProSto.Poisson.GeometricLaplaceTransform
import ProSto.Poisson.GeometricLaplaceLimit

/-! Positive-time geometric contraction and exponential discretization in the
original variables. Array index n represents positive source index n+1. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal ProbabilityTheory
noncomputable section
namespace ProSto.Poisson
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

theorem geoexp_scaling_parameter_iff (p : ℕ → ℝ) (rate : ℝ) (hr : 0<rate) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)*p n) atTop (𝓝 rate) ↔
    Tendsto (fun n : ℕ => p n/(rate/((n:ℝ)+1))) atTop (𝓝 1) := by
  have he (n : ℕ) : p n / (rate / ((n:ℝ)+1)) = (((n:ℝ)+1)*p n)/rate := by rw [div_div_eq_mul_div]; ring
  simp_rw [he]
  constructor
  · intro h
    simpa [hr.ne'] using h.div_const rate
  · intro h
    simpa [hr.ne'] using h.mul_const rate

theorem geoexp_original_contraction_and_asymptotics (p : ℕ → unitInterval)
    (hp : ∀ n, 0 < (p n:ℝ)) (hp' : ∀ n, (p n:ℝ)<1)
    (rate : ℝ) (hr : 0<rate)
    (hlim : Tendsto (fun n : ℕ => ((n:ℝ)+1)*(p n:ℝ)) atTop (𝓝 rate))
    (X : ℕ → Ω → ℕ) (hm : ∀ n, Measurable (X n))
    (hl : ∀ n, P.map (X n) = (geometricMeasure (p n)).map Nat.succ) :
    Asymptotics.IsEquivalent atTop (fun n => (p n : ℝ)) (fun n : ℕ => rate/((n:ℝ)+1)) ∧
    Tendsto (fun n : ℕ => (P.map (fun ω => (X n ω:ℝ)/((n:ℝ)+1))).toProbabilityMeasure) atTop
      (𝓝 (sourceExponentialProbabilityLaw rate hr)) := by
  exact ⟨Asymptotics.isEquivalent_of_tendsto_one ((geoexp_scaling_parameter_iff _ rate hr).mp hlim),
    geoexp_contraction_original_variables P p hp hp' rate hr hlim X hm hl⟩

omit [IsProbabilityMeasure P] in
theorem geoexp_original_laplace_display (p : ℕ → unitInterval)
    (hp : ∀ n, 0 < (p n : ℝ)) (hp' : ∀ n, (p n : ℝ)<1)
    (rate θ : ℝ) (hr : 0<rate) (hθ : 0<θ)
    (hlim : Tendsto (fun n : ℕ => ((n:ℝ)+1)*(p n : ℝ)) atTop (𝓝 rate))
    (X : ℕ → Ω → ℕ) (hm : ∀ n, Measurable (X n))
    (hl : ∀ n, P.map (X n) = (geometricMeasure (p n)).map Nat.succ) :
    let N := fun n : ℕ => (n:ℝ)+1
    let L := fun n : ℕ => ∫ ω, Real.exp (-θ*((X n ω:ℝ)/N n)) ∂P
    (∀ n, L n = ∑' k : ℕ,(p n : ℝ)*Real.exp (-θ*(((k:ℝ)+1)/N n))*(1-(p n : ℝ))^k) ∧
    (∀ n, L n = (p n : ℝ)*Real.exp (-θ/N n)/(1-Real.exp (-θ/N n)*(1-(p n : ℝ)))) ∧
    (∀ n, L n = N n*(p n : ℝ)*Real.exp (-θ/N n)/
      (N n*(1-Real.exp (-θ/N n))+N n*(p n : ℝ)*Real.exp (-θ/N n))) ∧
    Tendsto L atTop (𝓝 (rate/(θ+rate))) := by
  intro N L
  have he (n : ℕ) : L n = ∫ k : ℕ, Real.exp (-θ*((k:ℝ)/N n)) ∂((geometricMeasure (p n)).map Nat.succ) := by
    rw [← hl n,integral_map (hm n).aemeasurable (by fun_prop)]
  have one (n : ℕ) := laplace_transform_scaled_geometric (p n) (hp n) (hp' n) (n+1) (by omega) θ hθ
  have two (n : ℕ) := laplace_transform_scaled_geometric_mul_denominator (p n) (hp n) (hp' n) (n+1) (by omega) θ hθ
  have scaled (n : ℕ) : L n = N n*(p n : ℝ)*Real.exp (-θ/N n)/
      (N n*(1-Real.exp (-θ/N n))+N n*(p n : ℝ)*Real.exp (-θ/N n)) := by
    rw [he]; simpa [N] using two n
  refine ⟨?_,fun n => (he n).trans (by simpa [N] using one n),scaled,?_⟩
  · intro n
    have hne : p n ≠ 0 := fun h => (hp n).ne' (by rw [h]; rfl)
    rw [he,integral_map (by fun_prop) (by fun_prop),integral_geometricMeasure hne]
    apply tsum_congr
    intro k
    simp [Nat.cast_succ]
    ring
  · let q := fun k : ℕ => (p (k-1) : ℝ)
    have hq : Tendsto (fun k : ℕ => (k:ℝ)*q k) atTop (𝓝 rate) := by
      apply (tendsto_add_atTop_iff_nat 1).mp
      simpa [q] using hlim
    have ht := geometric_laplace_fraction_tendsto q rate θ hr hθ (fun k => hp _) (fun k => hp' _) hq
    have hs := (tendsto_add_atTop_iff_nat 1).mpr ht
    simp only [q,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at hs
    exact hs.congr (fun n => (scaled n).symm)

theorem geoexp_original_floor_fraction_display (Y : Ω → ℝ) (hm : Measurable Y)
    (rate : ℝ) (hr : 0<rate) (hl : P.map Y = expMeasure rate)
    (n : ℕ) (u : ℝ) (hu : 0≤u) (hu' : u<1) :
    let F := fun ω => Int.floor (Y ω)
    let D := fun ω => Y ω-(F ω:ℝ)
    let A := {ω | F ω = (n:ℤ) ∧ D ω ≤ u}
    P A = P {ω | Y ω ∈ Icc (n:ℝ) (n+u)} ∧
    P A = ENNReal.ofReal (∫ z in (n:ℝ)..((n:ℝ)+u), rate*Real.exp (-rate*z)) ∧
    P A = ENNReal.ofReal (Real.exp (-rate*n)*(1-Real.exp (-rate*u))) ∧
    P A = P {ω | F ω = (n:ℤ)}*P {ω | D ω ≤ u} := by
  intro F D A
  have hnon := geoexp_floor_nonnegative_ae P Y hm rate hl
  let A' := {ω | Nat.floor (Y ω)=n ∧ Y ω-(Nat.floor (Y ω):ℝ)≤u}
  have ha : P A = P A' := by
    apply measure_congr
    filter_upwards [hnon] with ω hω
    change (_ ∧ _) = (_ ∧ _)
    dsimp only [D,F]
    rw [← Int.natCast_floor_eq_floor hω]
    simp only [Int.natCast_inj,Int.cast_natCast]
  refine ⟨ha.trans ?_,ha.trans (exponential_floor_fraction_probability_eq_interval_integral P Y hm rate hr hl n u hu hu'),
    ha.trans (exponential_floor_fraction_probability_formula P Y hm rate hr hl n u hu hu'),?_⟩
  · apply measure_congr
    filter_upwards [hnon] with ω hω
    exact propext (floor_fraction_event_iff_interval (Y ω) u n hω hu hu')
  · have hi := (geoexp_integer_floor_independent P Y hm rate hr hl).measure_inter_preimage_eq_mul
      ({(n:ℤ)} : Set ℤ) (Iic u) (measurableSet_singleton _) measurableSet_Iic
    exact hi

theorem geoexp_original_floor_fraction_marginals (Y : Ω → ℝ) (hm : Measurable Y)
    (rate : ℝ) (hr : 0 < rate) (hl : P.map Y = expMeasure rate) (n : ℕ)
    (u : ℝ) (hu : 0 ≤ u) (hu' : u < 1) :
    P {ω | Int.floor (Y ω) = (n:ℤ)} = ENNReal.ofReal (Real.exp (-rate*n)*(1-Real.exp (-rate))) ∧
    P {ω | Y ω - (Int.floor (Y ω):ℝ) ≤ u} =
      ENNReal.ofReal ((1-Real.exp (-rate*u))/(1-Real.exp (-rate))) := by
  have hnon := geoexp_floor_nonnegative_ae P Y hm rate hl
  constructor
  · refine Eq.trans (measure_congr ?_) (exponential_floor_probability P Y hm rate hr hl n)
    filter_upwards [hnon] with ω hω
    rw [← Int.natCast_floor_eq_floor hω,Int.natCast_inj]
  · let D := {z : ℝ | z-(Nat.floor z:ℝ) ≤ u}
    have hD : MeasurableSet D := measurableSet_le
      (measurable_id.sub ((measurable_of_countable (fun k : ℕ => (k:ℝ))).comp Nat.measurable_floor))
      measurable_const
    calc
      _ = P (Y ⁻¹' D) := by
        apply measure_congr
        filter_upwards [hnon] with ω hω
        change (Y ω - (Int.floor (Y ω):ℝ) ≤ u) = (Y ω - (Nat.floor (Y ω):ℝ) ≤ u)
        rw [natCast_floor_eq_intCast_floor hω]
      _ = (P.map Y) D := (Measure.map_apply hm hD).symm
      _ = _ := hl ▸ exponential_fraction_probability rate hr u hu hu'

end ProSto.Poisson
