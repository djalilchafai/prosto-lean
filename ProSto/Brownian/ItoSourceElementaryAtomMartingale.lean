import ProSto.Brownian.ItoSourceElementaryAtomProcess
import Mathlib.Probability.Martingale.Basic

/-! Genuine elementary random-integrand martingales on the original
filtration. All conditional identities are derived from primitive
filtered Brownian increments, including times before the atom starts. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}

lemma itoSourceAtomProcess_condExp_start_zero
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    {s v : ℝ≥0} (hsv : s ≤ v) {U : Ω → ℝ}
    (hU : Measurable[F s] U) (hU2 : MemLp U 2 P) (t : ℝ≥0) :
    P[itoSourceAtomProcess (fun t ω => B t ω j) s v U t | F s] =ᵐ[P] 0 := by
  by_cases hts : t ≤ s
  · rw [itoSourceAtomProcess_before _ hsv hts]
    simp
  · have hst : s ≤ t := le_of_not_ge hts
    have he : itoSourceAtomProcess (fun t ω => B t ω j) s v U t =
        fun ω => U ω * (B (min t v) ω j - B s ω j) := by
      funext ω
      simp only [itoSourceAtomProcess, min_eq_right hst]
    rw [he]
    exact itoSource_random_increment_condExp_zero hB (le_min hst hsv) j hU hU2

lemma itoSourceAtomProcess_condExp
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    {s v : ℝ≥0} (hsv : s ≤ v) {U : Ω → ℝ}
    (hU : Measurable[F s] U) (hU2 : MemLp U 2 P)
    (u t : ℝ≥0) (hut : u ≤ t) :
    P[itoSourceAtomProcess (fun t ω => B t ω j) s v U t | F u] =ᵐ[P]
      itoSourceAtomProcess (fun t ω => B t ω j) s v U u := by
  let M := itoSourceAtomProcess (fun t ω => B t ω j) s v U
  have hm := itoSourceAtomProcess_adapted hB j hsv hU
  have hi (r : ℝ≥0) : Integrable (M r) P :=
    (itoSourceAtomProcess_memLp hB j hsv hU hU2 r).integrable (by norm_num)
  by_cases hvs : v ≤ u
  · have he : M t = M u :=
      (itoSourceAtomProcess_after _ hsv (hvs.trans hut) U).trans
        (itoSourceAtomProcess_after (fun t ω => B t ω j) hsv hvs U).symm
    change P[M t | F u] =ᵐ[P] M u
    rw [he]
    exact Filter.Eventually.of_forall fun ω => congrFun
      (condExp_of_stronglyMeasurable (F.le u) (hm u).stronglyMeasurable (hi u)) ω
  · by_cases hus : u ≤ s
    · change P[M t | F u] =ᵐ[P] M u
      have hz : M u = 0 := itoSourceAtomProcess_before _ hsv hus U
      rw [hz]
      have hzero : P[M t | F s] =ᵐ[P] 0 :=
        itoSourceAtomProcess_condExp_start_zero hB j hsv hU hU2 t
      have htower := condExp_condExp_of_le (μ := P) (f := M t) (F.mono hus) (F.le s)
      exact htower.symm.trans ((condExp_congr_ae hzero).trans (by simp))
    · have hsu : s ≤ u := le_of_not_ge hus
      have huv : u ≤ v := le_of_not_ge hvs
      have hUt : Measurable[F u] U := hU.mono (F.mono hsu) le_rfl
      let D := fun ω => U ω * (B (min t v) ω j - B u ω j)
      have hD2 : MemLp D 2 P :=
        itoSource_random_increment_memLp hB (le_min hut huv) j hUt hU2
      have hDzero : P[D | F u] =ᵐ[P] 0 :=
        itoSource_random_increment_condExp_zero hB (le_min hut huv) j hUt hU2
      have he : M t = M u + D := by
        funext ω
        simp only [M, D, itoSourceAtomProcess, Pi.add_apply,
          min_eq_right (hsu.trans hut), min_eq_right hsu, min_eq_left huv]
        ring
      change P[M t | F u] =ᵐ[P] M u
      rw [he]
      have hc := condExp_add (hi u) (hD2.integrable (by norm_num)) (F u)
      have hp := condExp_of_stronglyMeasurable (F.le u) (hm u).stronglyMeasurable (hi u)
      filter_upwards [hc, hDzero] with ω hω hz
      rw [hp] at hω
      change P[M u + D | F u] ω = M u ω
      change P[M u + D | F u] ω = M u ω + P[D | F u] ω at hω
      change P[D | F u] ω = 0 at hz
      simpa only [hz, add_zero] using hω

/-- Full continuous-time elementary atom martingale, with raw strong
adaptation and derived L2 membership at every time. -/
theorem itoSourceAtomProcess_martingale
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    {s v : ℝ≥0} (hsv : s ≤ v) {U : Ω → ℝ}
    (hU : Measurable[F s] U) (hU2 : MemLp U 2 P) :
    Martingale (itoSourceAtomProcess (fun t ω => B t ω j) s v U) F P := by
  refine ⟨fun t => (itoSourceAtomProcess_adapted hB j hsv hU t).stronglyMeasurable, ?_⟩
  exact fun u t hut => itoSourceAtomProcess_condExp hB j hsv hU hU2 u t hut

end
end ProSto.Brownian
