import ProSto.Basics.StableUniversalityNoAtomlessLimit
import ProSto.Basics.StableUniversalityStableTargets

/-! Full-sequence stable-domain exclusion, allowing arbitrary deterministic
centering and positive normalization. Stable target scope is explicit, through
the entire standard real characteristic family and its (broader) power-modulus
class. In particular asymmetric phases, alpha1 and Gaussian alpha2 are included;
no condition is imposed on the normalizing sequence beyond positivity. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hl : ∀ i, HasLaw (X i) stableUniversalityLacunaryLaw P)
    (a b : ℕ → ℝ) (ha : ∀ n, 0<a n)

include hm hi hl ha in
 theorem stableUniversality_no_power_modulus_limit
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (α c : ℝ) (hα : 0<α) (hc : 0<c)
    (hφ : ∀ t : ℝ, ‖charFun ν t‖=Real.exp (-c*|t|^α)) :
    ¬ TendstoInDistribution (stableUniversalityNormalizedSum X a b) atTop id (fun _ => P) ν := by
  letI : NullSingletonClass ν := stableUniversality_power_modulus_noAtoms ν hα hc hφ
  exact stableUniversality_no_atomless_full_sequence_limit P X hm hi hl a b ha ν

include hm hi hl ha in
 theorem stableUniversality_no_standard_stable_full_sequence_limit
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (α β c m : ℝ) (hα : 0<α) (hc : 0<c)
    (hφ : ∀ t : ℝ, charFun ν t=Complex.exp
      (((-c*|t|^α : ℝ) : ℂ)+(stableUniversalityStablePhase α β c m t : ℂ)*Complex.I)) :
    ¬ TendstoInDistribution (stableUniversalityNormalizedSum X a b) atTop id (fun _ => P) ν := by
  letI : NullSingletonClass ν := stableUniversality_standard_stable_noAtoms ν α β c m hα hc hφ
  exact stableUniversality_no_atomless_full_sequence_limit P X hm hi hl a b ha ν

include hm hi hl ha in
 theorem stableUniversality_no_gaussian_positive_variance_limit (m : ℝ) (v : ℝ≥0) (hv : 0<v) :
    ¬ TendstoInDistribution (stableUniversalityNormalizedSum X a b) atTop id (fun _ => P) (gaussianReal m v) := by
  letI : NullSingletonClass (gaussianReal m v) := stableUniversality_gaussian_positive_variance_noAtoms m v hv
  exact stableUniversality_no_atomless_full_sequence_limit P X hm hi hl a b ha _

include ha in
/-- Centering after division is covered by arbitrary centering before division. -/
lemma stableUniversality_centering_conventions (n : ℕ) (ω : Ω) :
    stableUniversalityOriginalSum X n ω/a n-b n=
      stableUniversalityNormalizedSum X a (fun n => a n*b n) n ω := by
  have han := (ha n).ne'
  dsimp [stableUniversalityNormalizedSum]
  field_simp

lemma stableUniversalityNormalizedSum_initial (ω : Ω) :
    stableUniversalityNormalizedSum X a b 0 ω= -b 0/a 0 := by
  simp [stableUniversalityNormalizedSum,stableUniversalityOriginalSum]

end ProSto.Basics
