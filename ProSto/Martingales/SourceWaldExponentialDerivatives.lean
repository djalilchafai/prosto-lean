import ProSto.Martingales.SourceWaldExponential
import ProSto.Martingales.SourceIndependentSquareSumMartingale
import Mathlib.Probability.Moments.MGFAnalytic

/-! Parameter derivatives of the actual Wald exponential at zero. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
namespace ProSto.Martingales
variable {Ω : Type*} [m : MeasurableSpace Ω]

private theorem wald_differentiate (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ)
    (hm : Measurable X) (h : 0 ∈ interior (integrableExpSet X P)) (y k : ℝ) :
    let W := fun a => Real.exp (-a*y - k * cgf X P (-a))
    deriv W 0 = -(y-k*(∫ ω, X ω ∂P)) ∧
      iteratedDeriv 2 W 0 = (y-k*(∫ ω, X ω ∂P))^2-k*Var[X; P] := by
  intro W
  let C := cgf X P
  let μ := ∫ ω, X ω ∂P
  have hd : deriv C 0 = μ := by simpa [C,μ] using deriv_cgf_zero h
  have hd2 : deriv (deriv C) 0 = Var[X;P] := by
    have H := iteratedDeriv_two_cgf_eq_integral h
    rw [iteratedDeriv_succ,iteratedDeriv_one] at H
    rw [variance_eq_integral hm.aemeasurable]
    simpa [C,hd,μ,deriv_cgf_zero h] using H
  have hne : ∀ᶠ a in 𝓝 (0:ℝ), -a ∈ interior (integrableExpSet X P) := by
    have ht : Tendsto (fun a : ℝ => -a) (𝓝 0) (𝓝 0) := by simpa using (continuous_neg.tendsto (0:ℝ))
    exact ht (isOpen_interior.mem_nhds h)
  let d := fun a => -y+k*deriv C (-a)
  have hW (a : ℝ) (ha : -a ∈ interior (integrableExpSet X P)) :
      HasDerivAt W (W a * d a) a := by
    have hc := (analyticAt_cgf ha).differentiableAt.hasDerivAt.comp a (hasDerivAt_id a).neg
    have hp := (((hasDerivAt_id a).neg.mul_const y).sub (hc.const_mul k)).exp
    convert hp using 1 <;> simp [W,d,C]
  have hD : deriv W =ᶠ[𝓝 0] fun a => W a * d a :=
    hne.mono fun a ha => (hW a ha).deriv
  have hw0 : W 0 = 1 := by simp [W]
  have hd0 : d 0 = -(y-k*μ) := by simp [d,hd]; ring
  have hw := hW 0 (by simpa using h)
  have hh := (analyticAt_cgf h).deriv.differentiableAt.hasDerivAt
  have he : HasDerivAt (deriv C) (Var[X;P]) (- (0:ℝ)) := by simpa only [neg_zero,←hd2] using hh
  have hdc := he.comp 0 (hasDerivAt_id (0:ℝ)).neg
  have hd' : HasDerivAt d (-k*Var[X;P]) 0 := by
    have hc := (hdc.const_mul k).const_add (-y)
    convert hc using 1 <;> simp [d]
  refine ⟨by rw [hw.deriv,hw0,hd0]; ring,?_⟩
  rw [iteratedDeriv_succ,iteratedDeriv_one,hD.deriv_eq]
  change deriv (W*d) 0 = (y-k*μ)^2-k*Var[X;P]
  rw [(hw.mul hd').deriv,hw0,hd0]
  ring

/-- The two parameter derivatives of the given exponential at every original
sample and time, together with the martingale property of both derivatives. -/
theorem source_wald_exponential_derivatives (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X P)
    (hlaw : ∀ n, IdentDistrib (X n) (X 0) P P)
    (h : 0 ∈ interior (integrableExpSet (X 0) P)) (x : ℝ) :
    let S := fun n ω => simpleWalkPath X n ω + x
    let d := ∫ ω, X 0 ω ∂P
    let v := Var[X 0;P]
    let W := fun n ω a => Real.exp (-a*S n ω - (n:ℝ)*cgf (X 0) P (-a))
    let F := Filtration.natural S
      (fun n => ((simpleWalkPath_measurable X hm n).add measurable_const).stronglyMeasurable)
    (∀ n ω, deriv (W n ω) 0 = -(S n ω-(n:ℝ)*d) ∧
      iteratedDeriv 2 (W n ω) 0 = (S n ω-(n:ℝ)*d)^2 - (n:ℝ)*v) ∧
    Martingale (fun n ω => deriv (W n ω) 0) F P ∧
    Martingale (fun n ω => iteratedDeriv 2 (W n ω) 0) F P := by
  intro S d v W F
  have he (n : ℕ) (ω : Ω) := wald_differentiate P (X 0) (hm 0) h (S n ω) n
  have h2 (n : ℕ) : MemLp (X n) 2 P :=
    (hlaw n).memLp_iff.mpr (memLp_of_mem_interior_integrableExpSet h (2:ℝ≥0))
  have hi' (n : ℕ) := (h2 n).integrable one_le_two
  have hd (n : ℕ) : (∫ ω, X n ω ∂P) = d := (hlaw n).integral_eq
  have hv (n : ℕ) : Var[X n;P] = (Real.sqrt v)^2 :=
    (hlaw n).variance_eq.trans (Real.sq_sqrt (variance_nonneg _ _)).symm
  have hM := (source_independent_sum_martingale P X hm hi hi' x d hd).2.2.2.2.2.2.1
  have hF : F = Filtration.natural (simpleWalkPath X)
      (fun n => (simpleWalkPath_measurable X hm n).stronglyMeasurable) :=
    source_natural_deterministic_shift (simpleWalkPath X) (simpleWalkPath_measurable X hm) (fun _ => x)
  have hQ := source_independent_square_sum_martingale P X hm hi h2 d (Real.sqrt v) hd hv
  dsimp only at hQ
  rw [← hF] at hQ
  have hv' : (Real.sqrt v)^2 = v := Real.sq_sqrt (variance_nonneg _ _)
  simp only [hv'] at hQ
  have hD : (fun n ω => deriv (W n ω) 0) = -(fun n ω => S n ω - (n:ℝ)*d) := by
    funext n ω; exact (he n ω).1
  refine ⟨he,hD ▸ hM.neg,?_⟩
  have hconst := martingale_const F P (x^2)
  convert (hQ.add (hM.smul (2*x))).sub hconst using 1
  funext n ω
  rw [(he n ω).2]
  change (simpleWalkPath X n ω+x-(n:ℝ)*d)^2-(n:ℝ)*v =
    ((simpleWalkPath X n ω-(n:ℝ)*d)^2-(n:ℝ)*v+(2*x)*(simpleWalkPath X n ω+x-(n:ℝ)*d))-x^2
  ring

end ProSto.Martingales
