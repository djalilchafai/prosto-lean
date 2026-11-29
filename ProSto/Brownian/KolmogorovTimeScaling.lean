import ProSto.Brownian.KolmogorovUnitAllExponents

/-! Finite-horizon rescaling used to pass the printed kolcon construction
from [0,1] to every finite time interval. -/
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
noncomputable section
namespace ProSto.Brownian

def kolconHorizon (n : ℕ) : ℝ≥0 := (n : ℝ≥0)+1

theorem kolconHorizon_pos (n : ℕ) : 0 < kolconHorizon n := by dsimp [kolconHorizon]; positivity

theorem kolconHorizon_one_le (n : ℕ) : 1 ≤ kolconHorizon n := by simp [kolconHorizon]

def kolconScaleTime (n : ℕ) (u : unitInterval) : ℝ≥0 := kolconHorizon n * kolconUnitTime u

def kolconNormalize (n : ℕ) (t : ℝ≥0) : unitInterval :=
  ⟨min ((t : ℝ)/(kolconHorizon n : ℝ)) 1,
    ⟨le_min (by positivity) (by norm_num), min_le_right _ _⟩⟩

theorem kolconNormalize_continuous (n : ℕ) : Continuous (kolconNormalize n) := by
  apply Continuous.subtype_mk
  fun_prop

theorem kolconScaleTime_continuous (n : ℕ) : Continuous (kolconScaleTime n) := by
  unfold kolconScaleTime kolconUnitTime
  fun_prop

theorem kolconScaleTime_le (n : ℕ) (u : unitInterval) : kolconScaleTime n u ≤ kolconHorizon n := by
  change kolconHorizon n * kolconUnitTime u ≤ kolconHorizon n
  exact mul_le_of_le_one_right zero_le u.2.2

theorem kolconNormalize_scale (n : ℕ) (u : unitInterval) :
    kolconNormalize n (kolconScaleTime n u) = u := by
  apply Subtype.ext
  change min (((kolconHorizon n : ℝ)*(u : ℝ))/(kolconHorizon n : ℝ)) 1 = (u : ℝ)
  rw [mul_div_cancel_left₀ _ (by exact_mod_cast (kolconHorizon_pos n).ne')]
  exact min_eq_left u.2.2

theorem kolconScale_normalize (n : ℕ) (t : ℝ≥0) (ht : t ≤ kolconHorizon n) :
    kolconScaleTime n (kolconNormalize n t) = t := by
  apply NNReal.eq
  change (kolconHorizon n : ℝ)*min ((t : ℝ)/(kolconHorizon n : ℝ)) 1 = (t : ℝ)
  have hp : 0 < (kolconHorizon n : ℝ) := kolconHorizon_pos n
  have hdiv : (t : ℝ)/(kolconHorizon n : ℝ) ≤ 1 := (div_le_one hp).mpr ht
  rw [min_eq_left hdiv, mul_div_cancel₀ _ hp.ne']

theorem kolconHorizon_mono {m n : ℕ} (h : m ≤ n) : kolconHorizon m ≤ kolconHorizon n := by
  change (m : ℝ≥0)+1 ≤ (n : ℝ≥0)+1
  gcongr

theorem kolcon_scale_edist (a s t : ℝ≥0) : edist (a*s) (a*t) = (a : ℝ≥0∞)*edist s t := by
  rw [edist_dist, NNReal.dist_eq, NNReal.coe_mul, NNReal.coe_mul, ← mul_sub,
    abs_mul]
  change ENNReal.ofReal (|(a : ℝ)| * |(s : ℝ)-(t : ℝ)|) = _
  rw [NNReal.abs_eq a, ENNReal.ofReal_mul (NNReal.coe_nonneg a), ENNReal.ofReal_coe_nnreal,
    edist_dist, NNReal.dist_eq]

theorem kolconNormalize_edist_le (n : ℕ) (s t : ℝ≥0)
    (hs : s ≤ kolconHorizon n) (ht : t ≤ kolconHorizon n) :
    edist (kolconNormalize n s) (kolconNormalize n t) ≤ edist s t := by
  have he := kolcon_scale_edist (kolconHorizon n)
    (kolconUnitTime (kolconNormalize n s)) (kolconUnitTime (kolconNormalize n t))
  change edist (kolconScaleTime n (kolconNormalize n s))
    (kolconScaleTime n (kolconNormalize n t)) = _ at he
  rw [kolconScale_normalize n s hs, kolconScale_normalize n t ht] at he
  have hu : edist (kolconUnitTime (kolconNormalize n s)) (kolconUnitTime (kolconNormalize n t)) =
      edist (kolconNormalize n s) (kolconNormalize n t) := by
    rw [edist_dist, edist_dist, NNReal.dist_eq, Subtype.dist_eq, Real.dist_eq]
    rfl
  rw [hu] at he
  rw [he]
  calc
    edist (kolconNormalize n s) (kolconNormalize n t) =
        1*edist (kolconNormalize n s) (kolconNormalize n t) := (one_mul _).symm
    _ ≤ _ := by gcongr; exact_mod_cast kolconHorizon_one_le n

/-- Rescaling derives the finite-horizon moment constant from the original
all-time bound, rather than assuming the localized moment inequality. -/
theorem kolcon_scaled_moment_bound
    {Ω E : Type*} [MeasurableSpace Ω] [PseudoEMetricSpace E]
    (P : Measure Ω) (X : ℝ≥0 → Ω → E) (p ε : ℝ) (hε : 0 < ε) (c : ℝ≥0∞)
    (hbound : ∀ s t, (∫⁻ ω, edist (X s ω) (X t ω)^p ∂P) ≤ c*(edist s t)^(1+ε))
    (n : ℕ) (s t : ℝ≥0) :
    (∫⁻ ω, edist (X (kolconHorizon n*s) ω) (X (kolconHorizon n*t) ω)^p ∂P) ≤
      (c*(kolconHorizon n : ℝ≥0∞)^(1+ε))*(edist s t)^(1+ε) := by
  have hh := hbound (kolconHorizon n*s) (kolconHorizon n*t)
  rwa [kolcon_scale_edist, ENNReal.mul_rpow_of_nonneg _ _ (by linarith : 0 ≤ 1+ε), ← mul_assoc] at hh

end ProSto.Brownian
