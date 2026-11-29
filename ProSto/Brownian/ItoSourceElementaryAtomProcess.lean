import ProSto.Brownian.ItoSourceIncrementOrthogonality

/-! The actual continuous-time integral of one elementary adapted atom.
Raw adaptedness is proved separately from AE path continuity on the
original space; no completion of the probability space is required. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section

def itoSourceAtomProcess {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (s v : ℝ≥0) (U : Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  U ω * (B (min t v) ω - B (min t s) ω)

lemma itoSourceAtomProcess_before {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    {s v t : ℝ≥0} (hsv : s ≤ v) (hts : t ≤ s) (U : Ω → ℝ) :
    itoSourceAtomProcess B s v U t = 0 := by
  funext ω
  simp only [itoSourceAtomProcess, min_eq_left hts, min_eq_left (hts.trans hsv), sub_self, mul_zero]
  rfl

lemma itoSourceAtomProcess_after {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    {s v t : ℝ≥0} (hsv : s ≤ v) (hvt : v ≤ t) (U : Ω → ℝ) :
    itoSourceAtomProcess B s v U t = fun ω => U ω * (B v ω - B s ω) := by
  funext ω
  simp only [itoSourceAtomProcess, min_eq_right hvt, min_eq_right (hsv.trans hvt)]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}

lemma itoSourceAtomProcess_memLp
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    {s v : ℝ≥0} (hsv : s ≤ v) {U : Ω → ℝ}
    (hU : Measurable[F s] U) (hU2 : MemLp U 2 P) (t : ℝ≥0) :
    MemLp (itoSourceAtomProcess (fun t ω => B t ω j) s v U t) 2 P := by
  by_cases hts : t ≤ s
  · rw [itoSourceAtomProcess_before _ hsv hts]
    exact memLp_const (0 : ℝ)
  · have hst : s ≤ min t v := le_min (le_of_not_ge hts) hsv
    have he : itoSourceAtomProcess (fun t ω => B t ω j) s v U t =
        fun ω => U ω * (B (min t v) ω j - B s ω j) := by
      funext ω
      simp only [itoSourceAtomProcess, min_eq_right (le_of_not_ge hts)]
    rw [he]
    exact itoSource_random_increment_memLp hB hst j hU hU2

lemma itoSourceAtomProcess_adapted
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    {s v : ℝ≥0} (hsv : s ≤ v) {U : Ω → ℝ} (hU : Measurable[F s] U) :
    Adapted F (itoSourceAtomProcess (fun t ω => B t ω j) s v U) := by
  intro t
  by_cases hts : t ≤ s
  · rw [itoSourceAtomProcess_before _ hsv hts]
    exact measurable_const
  · have hst : s ≤ t := le_of_not_ge hts
    have hfirst := ((measurable_pi_apply j).comp (hB.adapted (min t v))).mono
      (F.mono (min_le_left t v)) le_rfl
    have hsecond := ((measurable_pi_apply j).comp (hB.adapted s)).mono (F.mono hst) le_rfl
    have hm := (hU.mono (F.mono hst) le_rfl).mul (hfirst.sub hsecond)
    convert hm using 1
    funext ω
    simp [itoSourceAtomProcess, min_eq_right hst]

lemma itoSourceAtomProcess_continuous_ae
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (s v : ℝ≥0) (U : Ω → ℝ) :
    ∀ᵐ ω ∂P, Continuous (fun t => itoSourceAtomProcess (fun t ω => B t ω j) s v U t ω) := by
  filter_upwards [hB.continuous_ae] with ω hω
  have hc : Continuous (fun t => B t ω j) := (continuous_apply j).comp hω
  exact continuous_const.mul
    ((hc.comp (continuous_id.min continuous_const)).sub (hc.comp (continuous_id.min continuous_const)))

lemma itoSourceAtomProcess_isometry
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    {s v : ℝ≥0} (hsv : s ≤ v) {U : Ω → ℝ}
    (hU : Measurable[F s] U) (hU2 : MemLp U 2 P) (t : ℝ≥0) :
    (∫ ω, (itoSourceAtomProcess (fun t ω => B t ω j) s v U t ω)^2 ∂P) =
      ((min t v : ℝ≥0) - min t s : ℝ) * ∫ ω, (U ω)^2 ∂P := by
  by_cases hts : t ≤ s
  · rw [itoSourceAtomProcess_before _ hsv hts]
    simp only [Pi.zero_apply, zero_pow (by norm_num : (2 : ℕ) ≠ 0), integral_zero,
      min_eq_left hts, min_eq_left (hts.trans hsv), sub_self, zero_mul]
  · have hst : s ≤ min t v := le_min (le_of_not_ge hts) hsv
    have he : itoSourceAtomProcess (fun t ω => B t ω j) s v U t =
        fun ω => U ω * (B (min t v) ω j - B s ω j) := by
      funext ω
      simp only [itoSourceAtomProcess, min_eq_right (le_of_not_ge hts)]
    rw [he, min_eq_right (le_of_not_ge hts)]
    exact itoSource_random_increment_isometry hB hst j hU hU2

end
end ProSto.Brownian
