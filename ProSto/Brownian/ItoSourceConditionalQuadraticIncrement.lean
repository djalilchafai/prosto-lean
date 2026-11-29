import ProSto.Brownian.ItoSourceRandomIncrement

/-! Conditional second moments for genuine random-coefficient Brownian
increments. Only coefficient L2 membership is needed; products are shown
integrable before conditional pull-out, with no fourth-moment premise. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}

lemma itoSource_random_increment_square_condExp
    (hB : IsSourceFilteredBrownianFromStart d P F B)
    {s t : ℝ≥0} (hst : s ≤ t) (j : Fin d) {U : Ω → ℝ}
    (hU : Measurable[F s] U) (hU2 : MemLp U 2 P) :
    P[(fun ω => (U ω*(B t ω j-B s ω j))^2) | F s] =ᵐ[P]
      (fun ω => (U ω)^2*((t : ℝ)-(s : ℝ))) := by
  let D : Ω → ℝ := fun ω => B t ω j-B s ω j
  have hD2 : MemLp D 2 P := hB.coordinate_increment_memLp s t hst j
  have hUD := itoSource_random_increment_memLp hB hst j hU hU2
  have hprod : Integrable (fun ω => (U ω)^2*(D ω)^2) P := by
    convert hUD.integrable_sq using 1
    funext ω
    exact (mul_pow (U ω) (D ω) 2).symm
  have hp := condExp_mul_of_stronglyMeasurable_left (hU.pow_const 2).stronglyMeasurable
    hprod hD2.integrable_sq
  have hd : P[(fun ω => (D ω)^2) | F s] =ᵐ[P]
      (fun _ => (t : ℝ)-(s : ℝ)) := by
    simpa only [D,pow_two,ite_true,mul_one] using hB.increment_product_conditional s t hst j j
  have he : (fun ω => (U ω*D ω)^2)=(fun ω => (U ω)^2*(D ω)^2) :=
    funext (fun ω => mul_pow (U ω) (D ω) 2)
  change P[(fun ω => (U ω*D ω)^2) | F s] =ᵐ[P] _
  rw [he]
  filter_upwards [hp,hd] with ω hω hdω
  change P[(fun ω => (U ω)^2*(D ω)^2) | F s] ω = (U ω)^2*((t : ℝ)-(s : ℝ))
  change P[(fun ω => (U ω)^2*(D ω)^2) | F s] ω = (U ω)^2*P[(fun ω => (D ω)^2) | F s] ω at hω
  rw [hdω] at hω
  exact hω

lemma itoSource_past_increment_cross_condExp_zero
    (hB : IsSourceFilteredBrownianFromStart d P F B)
    {s t : ℝ≥0} (hst : s ≤ t) (j : Fin d) {U V : Ω → ℝ}
    (hU : Measurable[F s] U) (hU2 : MemLp U 2 P)
    (hV : Measurable[F s] V) (hV2 : MemLp V 2 P) :
    P[(fun ω => V ω*(U ω*(B t ω j-B s ω j))) | F s] =ᵐ[P] 0 := by
  have hD := itoSource_random_increment_memLp hB hst j hU hU2
  have hp := condExp_mul_of_stronglyMeasurable_left hV.stronglyMeasurable
    (hV2.integrable_mul hD) (hD.integrable (by norm_num))
  have hz := itoSource_random_increment_condExp_zero hB hst j hU hU2
  filter_upwards [hp,hz] with ω hω hzω
  change P[(fun ω => V ω*(U ω*(B t ω j-B s ω j))) | F s] ω = 0
  change P[(fun ω => V ω*(U ω*(B t ω j-B s ω j))) | F s] ω =
    V ω*P[(fun ω => U ω*(B t ω j-B s ω j)) | F s] ω at hω
  change P[(fun ω => U ω*(B t ω j-B s ω j)) | F s] ω = 0 at hzω
  simpa only [hzω,mul_zero] using hω

lemma itoSource_past_plus_increment_square_condExp
    (hB : IsSourceFilteredBrownianFromStart d P F B)
    {s t : ℝ≥0} (hst : s ≤ t) (j : Fin d) {U V : Ω → ℝ}
    (hU : Measurable[F s] U) (hU2 : MemLp U 2 P)
    (hV : Measurable[F s] V) (hV2 : MemLp V 2 P) :
    P[(fun ω => (V ω+U ω*(B t ω j-B s ω j))^2) | F s] =ᵐ[P]
      (fun ω => (V ω)^2+(U ω)^2*((t : ℝ)-(s : ℝ))) := by
  let D : Ω → ℝ := fun ω => U ω*(B t ω j-B s ω j)
  let A : Ω → ℝ := fun ω => (V ω)^2
  let C : Ω → ℝ := fun ω => V ω*D ω
  let Q : Ω → ℝ := fun ω => (D ω)^2
  have hD2 : MemLp D 2 P := itoSource_random_increment_memLp hB hst j hU hU2
  have hA : Integrable A P := hV2.integrable_sq
  have hC : Integrable C P := hV2.integrable_mul hD2
  have hQ : Integrable Q P := hD2.integrable_sq
  have ha : P[A | F s]=A := condExp_of_stronglyMeasurable (F.le s) (hV.pow_const 2).stronglyMeasurable hA
  have hc : P[C | F s] =ᵐ[P] 0 := itoSource_past_increment_cross_condExp_zero hB hst j hU hU2 hV hV2
  have hq : P[Q | F s] =ᵐ[P] (fun ω => (U ω)^2*((t : ℝ)-(s : ℝ))) :=
    itoSource_random_increment_square_condExp hB hst j hU hU2
  have h1 := condExp_add hA hC (F s)
  have h2 := condExp_add (hA.add hC) hC (F s)
  have h3 := condExp_add ((hA.add hC).add hC) hQ (F s)
  have he : (fun ω => (V ω+U ω*(B t ω j-B s ω j))^2) = A+C+C+Q := by
    funext ω
    change (V ω+D ω)^2=(V ω)^2+V ω*D ω+V ω*D ω+(D ω)^2
    ring
  rw [he]
  filter_upwards [h1,h2,h3,hc,hq] with ω h1ω h2ω h3ω hcω hqω
  change P[A+C+C+Q | F s] ω=(V ω)^2+(U ω)^2*((t : ℝ)-(s : ℝ))
  change P[A+C | F s] ω=P[A | F s] ω+P[C | F s] ω at h1ω
  change P[A+C+C | F s] ω=P[A+C | F s] ω+P[C | F s] ω at h2ω
  change P[A+C+C+Q | F s] ω=P[A+C+C | F s] ω+P[Q | F s] ω at h3ω
  change P[C | F s] ω=0 at hcω
  rw [h3ω,h2ω,h1ω,ha,hcω,hqω]
  simp only [A,add_zero]

end
end ProSto.Brownian
