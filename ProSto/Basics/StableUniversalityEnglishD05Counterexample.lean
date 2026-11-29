import ProSto.Basics.StableUniversalityAcceptedStableTargets
import ProSto.Basics.StableUniversalityCanonicalIid

/-! Genuine counterexample to the UNQUALIFIED English D05atomic3 reading,
ch-brownien-en.tex 186–189. The French 194–197 explicitly says “sous certaines
hypothèses”; that qualified assertion and the accepted RV stable companions
are preserved. Infinite second moment alone does not ensure attraction to ANY
nondegenerate real stable law, even allowing Gaussian alpha2 and completely
arbitrary deterministic centering/positive full-sequence normalization.

The explicit iid model is centered and integrable. The exclusion is actually
stronger: every atomless scalar limit is impossible. The standard target
characteristic family is separately displayed and its atomlessness derived;
no DOA, desired-limit, tail-condition or counterexample contract is supplied.
No trajectory/topology theorem or change to either source is claimed here. -/
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace ProSto.Basics

 theorem stableUniversality_english_D05atomic3_counterexample :
    iIndepFun stableLevyOriginalCoordinate stableUniversalityIidProbability ∧
    (∀ n, Measurable (stableLevyOriginalCoordinate n)) ∧
    (∀ n, HasLaw (stableLevyOriginalCoordinate n) stableUniversalityLacunaryLaw stableUniversalityIidProbability) ∧
    (∀ n, Integrable (stableLevyOriginalCoordinate n) stableUniversalityIidProbability) ∧
    (∀ n, (∫ ω, stableLevyOriginalCoordinate n ω ∂stableUniversalityIidProbability)=0) ∧
    (∀ n, (∫⁻ ω, ENNReal.ofReal ((stableLevyOriginalCoordinate n ω)^2) ∂stableUniversalityIidProbability)=⊤) ∧
    (∀ a b : ℕ → ℝ, (∀ n, 0<a n) → ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
      ∀ α c : ℝ, 0<α → 0<c →
        (∀ t : ℝ, ‖charFun ν t‖=Real.exp (-c*|t|^α)) →
        ¬ TendstoInDistribution (stableUniversalityNormalizedSum stableLevyOriginalCoordinate a b)
          atTop id (fun _ => stableUniversalityIidProbability) ν) ∧
    (∀ a b : ℕ → ℝ, (∀ n, 0<a n) → ∀ α p : ℝ, ∀ (hα : 0<α) (hα2 : α<2) (hp0 : 0≤p) (hp1 : p≤1),
      ∀ σ m : ℝ, σ≠0 →
        ¬ TendstoInDistribution (stableUniversalityNormalizedSum stableLevyOriginalCoordinate a b)
          atTop id (fun _ => stableUniversalityIidProbability)
          (stableUniversalityAffineStableTarget α p hα hα2 hp0 hp1 σ m : Measure ℝ)) ∧
    (∀ a b : ℕ → ℝ, (∀ n, 0<a n) → ∀ m : ℝ, ∀ v : ℝ≥0, 0<v →
        ¬ TendstoInDistribution (stableUniversalityNormalizedSum stableLevyOriginalCoordinate a b)
          atTop id (fun _ => stableUniversalityIidProbability) (gaussianReal m v)) := by
  refine ⟨stableUniversalityIid_independent,stableLevyOriginalCoordinate_measurable,
    stableUniversalityIid_hasLaw,stableUniversalityIid_integrable,stableUniversalityIid_centered,
    stableUniversalityIid_second_moment_infinite,?_,?_,?_⟩
  · intro a b ha ν hν α c hα hc hφ
    letI := hν
    exact stableUniversality_no_power_modulus_limit stableUniversalityIidProbability stableLevyOriginalCoordinate
      stableLevyOriginalCoordinate_measurable stableUniversalityIid_independent stableUniversalityIid_hasLaw
      a b ha ν α c hα hc hφ
  · intro a b ha α p hα hα2 hp0 hp1 σ m hσ
    exact stableUniversality_no_accepted_affine_stable_limit stableUniversalityIidProbability stableLevyOriginalCoordinate
      stableLevyOriginalCoordinate_measurable stableUniversalityIid_independent stableUniversalityIid_hasLaw
      a b ha α p hα hα2 hp0 hp1 σ m hσ
  · intro a b ha m v hv
    exact stableUniversality_no_gaussian_positive_variance_limit stableUniversalityIidProbability stableLevyOriginalCoordinate
      stableLevyOriginalCoordinate_measurable stableUniversalityIid_independent stableUniversalityIid_hasLaw
      a b ha m v hv

end ProSto.Basics
