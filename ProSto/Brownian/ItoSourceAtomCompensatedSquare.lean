import ProSto.Brownian.ItoSourceConditionalQuadraticIncrement
import ProSto.Brownian.ItoSourceElementaryAtomMartingale

/-! Actual compensated squares of random elementary Brownian atoms.
The full original-filtration martingale identity is derived from primitive
conditional Gaussian moments with L2 coefficients, including times before
the coefficient becomes measurable. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section

def sourceItoAtomCompensatedSquare {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (s v : ℝ≥0) (U : Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (itoSourceAtomProcess B s v U t ω)^2-(U ω)^2*((min t v : ℝ≥0)-(min t s : ℝ≥0) : ℝ)

lemma sourceItoAtomCompensatedSquare_before {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    {s v t : ℝ≥0} (hsv : s ≤ v) (hts : t ≤ s) (U : Ω → ℝ) :
    sourceItoAtomCompensatedSquare B s v U t=0 := by
  funext ω
  simp only [sourceItoAtomCompensatedSquare,itoSourceAtomProcess,
    min_eq_left hts,min_eq_left (hts.trans hsv),sub_self,mul_zero,zero_pow (by norm_num : (2 : ℕ) ≠ 0),Pi.zero_apply]

lemma sourceItoAtomCompensatedSquare_after {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    {s v t : ℝ≥0} (hsv : s ≤ v) (hvt : v ≤ t) (U : Ω → ℝ) :
    sourceItoAtomCompensatedSquare B s v U t=
      (fun ω => (U ω*(B v ω-B s ω))^2-(U ω)^2*((v : ℝ)-(s : ℝ))) := by
  funext ω
  simp only [sourceItoAtomCompensatedSquare,itoSourceAtomProcess,
    min_eq_right hvt,min_eq_right (hsv.trans hvt)]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}

lemma sourceItoAtomCompensatedSquare_adapted
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    {s v : ℝ≥0} (hsv : s ≤ v) {U : Ω → ℝ} (hU : Measurable[F s] U) :
    Adapted F (sourceItoAtomCompensatedSquare (fun t ω => B t ω j) s v U) := by
  intro t
  by_cases hts : t ≤ s
  · rw [sourceItoAtomCompensatedSquare_before _ hsv hts]
    exact measurable_const
  · have hst := (lt_of_not_ge hts).le
    exact ((itoSourceAtomProcess_adapted hB j hsv hU t).pow_const 2).sub
      (((hU.mono (F.mono hst) le_rfl).pow_const 2).mul_const _)

lemma sourceItoAtomCompensatedSquare_integrable
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    {s v : ℝ≥0} (hsv : s ≤ v) {U : Ω → ℝ}
    (hU : Measurable[F s] U) (hU2 : MemLp U 2 P) (t : ℝ≥0) :
    Integrable (sourceItoAtomCompensatedSquare (fun t ω => B t ω j) s v U t) P :=
  (itoSourceAtomProcess_memLp hB j hsv hU hU2 t).integrable_sq.sub (hU2.integrable_sq.mul_const _)

lemma sourceItoAtomCompensatedSquare_condExp_start_zero
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    {s v : ℝ≥0} (hsv : s ≤ v) {U : Ω → ℝ}
    (hU : Measurable[F s] U) (hU2 : MemLp U 2 P) (t : ℝ≥0) :
    P[sourceItoAtomCompensatedSquare (fun t ω => B t ω j) s v U t | F s] =ᵐ[P] 0 := by
  by_cases hts : t ≤ s
  · rw [sourceItoAtomCompensatedSquare_before _ hsv hts]
    simp
  have hst := (lt_of_not_ge hts).le
  let D : Ω → ℝ := fun ω => U ω*(B (min t v) ω j-B s ω j)
  let C : Ω → ℝ := fun ω => (U ω)^2*((min t v : ℝ≥0)-(s : ℝ≥0) : ℝ)
  have hD2 : MemLp D 2 P := itoSource_random_increment_memLp hB (le_min hst hsv) j hU hU2
  have hC : Integrable C P := hU2.integrable_sq.mul_const _
  have hCm : StronglyMeasurable[F s] C := ((hU.pow_const 2).mul_const _).stronglyMeasurable
  have he : sourceItoAtomCompensatedSquare (fun t ω => B t ω j) s v U t = (fun ω => (D ω)^2)-C := by
    funext ω
    simp only [sourceItoAtomCompensatedSquare,itoSourceAtomProcess,min_eq_right hst,D,C,Pi.sub_apply]
  rw [he]
  have hp := condExp_sub hD2.integrable_sq hC (F s)
  have hq : P[(fun ω => (D ω)^2) | F s] =ᵐ[P] C :=
    itoSource_random_increment_square_condExp hB (le_min hst hsv) j hU hU2
  have hc := condExp_of_stronglyMeasurable (F.le s) hCm hC
  filter_upwards [hp,hq] with ω hpω hqω
  change P[(fun ω => (D ω)^2)-C | F s] ω=0
  change P[(fun ω => (D ω)^2)-C | F s] ω=P[(fun ω => (D ω)^2) | F s] ω-P[C | F s] ω at hpω
  rw [hqω,hc,sub_self] at hpω
  exact hpω

lemma sourceItoAtomCompensatedSquare_condExp
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    {s v : ℝ≥0} (hsv : s ≤ v) {U : Ω → ℝ}
    (hU : Measurable[F s] U) (hU2 : MemLp U 2 P)
    (u t : ℝ≥0) (hut : u ≤ t) :
    P[sourceItoAtomCompensatedSquare (fun t ω => B t ω j) s v U t | F u] =ᵐ[P]
      sourceItoAtomCompensatedSquare (fun t ω => B t ω j) s v U u := by
  let Q := sourceItoAtomCompensatedSquare (fun t ω => B t ω j) s v U
  let M := itoSourceAtomProcess (fun t ω => B t ω j) s v U
  have hm := sourceItoAtomCompensatedSquare_adapted hB j hsv hU
  have hi (r : ℝ≥0) : Integrable (Q r) P := sourceItoAtomCompensatedSquare_integrable hB j hsv hU hU2 r
  by_cases hvu : v ≤ u
  · have he : Q t=Q u := (sourceItoAtomCompensatedSquare_after _ hsv (hvu.trans hut) U).trans
      (sourceItoAtomCompensatedSquare_after (fun t ω => B t ω j) hsv hvu U).symm
    change P[Q t | F u] =ᵐ[P] Q u
    rw [he]
    exact Filter.Eventually.of_forall (fun ω => congrFun
      (condExp_of_stronglyMeasurable (F.le u) (hm u).stronglyMeasurable (hi u)) ω)
  by_cases hus : u ≤ s
  · change P[Q t | F u] =ᵐ[P] Q u
    have hzero : Q u=0 := sourceItoAtomCompensatedSquare_before (fun t ω => B t ω j) hsv hus U
    rw [hzero]
    have hz : P[Q t | F s] =ᵐ[P] 0 := sourceItoAtomCompensatedSquare_condExp_start_zero hB j hsv hU hU2 t
    have htower := condExp_condExp_of_le (μ := P) (f := Q t) (F.mono hus) (F.le s)
    exact htower.symm.trans ((condExp_congr_ae hz).trans (by simp))
  have hsu := (lt_of_not_ge hus).le
  have huv := (lt_of_not_ge hvu).le
  have hUu := hU.mono (F.mono hsu) le_rfl
  have hMu := itoSourceAtomProcess_adapted hB j hsv hU u
  have hM2 := itoSourceAtomProcess_memLp hB j hsv hU hU2 u
  let D : Ω → ℝ := fun ω => U ω*(B (min t v) ω j-B u ω j)
  have heM : M t=M u+D := by
    funext ω
    simp only [M,D,itoSourceAtomProcess,Pi.add_apply,min_eq_right (hsu.trans hut),
      min_eq_right hsu,min_eq_left huv]
    ring
  have hSquare : P[(fun ω => (M t ω)^2) | F u] =ᵐ[P]
      (fun ω => (M u ω)^2+(U ω)^2*((min t v : ℝ≥0)-(u : ℝ≥0) : ℝ)) := by
    rw [heM]
    exact itoSource_past_plus_increment_square_condExp hB (le_min hut huv) j hUu hU2 hMu hM2
  let C : Ω → ℝ := fun ω => (U ω)^2*((min t v : ℝ≥0)-(min t s : ℝ≥0) : ℝ)
  have hC : Integrable C P := hU2.integrable_sq.mul_const _
  have hCm : StronglyMeasurable[F u] C := ((hUu.pow_const 2).mul_const _).stronglyMeasurable
  have hc := condExp_of_stronglyMeasurable (F.le u) hCm hC
  have hp := condExp_sub (itoSourceAtomProcess_memLp hB j hsv hU hU2 t).integrable_sq hC (F u)
  filter_upwards [hSquare,hp] with ω hsω hpω
  change P[(fun ω => (M t ω)^2)-C | F u] ω=Q u ω
  change P[(fun ω => (M t ω)^2)-C | F u] ω=P[(fun ω => (M t ω)^2) | F u] ω-P[C | F u] ω at hpω
  rw [hsω,hc] at hpω
  rw [hpω]
  simp only [Q,sourceItoAtomCompensatedSquare,C,min_eq_right (hsu.trans hut),
    min_eq_right hsu,min_eq_left huv]
  change (M u ω)^2+(U ω)^2*((min t v : ℝ≥0)-(u : ℝ≥0) : ℝ)-
    (U ω)^2*((min t v : ℝ≥0)-(s : ℝ≥0) : ℝ)=_
  ring

theorem sourceItoAtomCompensatedSquare_martingale
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    {s v : ℝ≥0} (hsv : s ≤ v) {U : Ω → ℝ}
    (hU : Measurable[F s] U) (hU2 : MemLp U 2 P) :
    Martingale (sourceItoAtomCompensatedSquare (fun t ω => B t ω j) s v U) F P :=
  ⟨fun t => (sourceItoAtomCompensatedSquare_adapted hB j hsv hU t).stronglyMeasurable,
    fun u t hut => sourceItoAtomCompensatedSquare_condExp hB j hsv hU hU2 u t hut⟩

end
end ProSto.Brownian
