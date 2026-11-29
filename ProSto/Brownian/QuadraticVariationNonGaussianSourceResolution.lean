import ProSto.Brownian.QuadraticVariationFrenchBigOInterface
import ProSto.Brownian.QuadraticVariationFrenchMeshLimit
import ProSto.Brownian.QuadraticVariationPoissonFailure
import ProSto.Brownian.QuadraticVariationPoissonContinuityBoundary
import ProSto.Poisson.SourcePoissonNaturalPast

/-! D09, English558–560 versus French570–573, with full bmvar context.
The actual jump countermodel refutes the literal increment-only finite-fourth
reading. It expressly does not refute a distinct reading inheriting continuous
paths from the Brownian context. The French local O(h^(1+a)), a>0, companion
retains arbitrary original spaces, all strict source partitions and mesh limits.
No whole-English-paragraph/continuity-reading closure is claimed here. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian
open ProSto.Poisson

theorem qvCompensatedPoisson_zero (ω : SourcePoissonGoodClock) : qvCompensatedPoisson 0 ω=0 := by
  have hz := sourcePoissonCount_zero ω.val ω.property.1 ω.property.2
  simp only [qvCompensatedPoisson,qvPoissonCount,hz,Nat.cast_zero,NNReal.coe_zero,sub_zero]

theorem qvCompensatedPoisson_stationary_between (s t : ℝ≥0) (hst : s ≤ t) :
    IdentDistrib (fun ω => qvCompensatedPoisson t ω-qvCompensatedPoisson s ω)
      (fun ω => qvCompensatedPoisson (t-s) ω-qvCompensatedPoisson 0 ω)
      qvPoissonProbability qvPoissonProbability := by
  have hh := qvCompensatedPoisson_increment_hasLaw 0 (t-s) bot_le
  simp only [tsub_zero] at hh
  exact (qvCompensatedPoisson_increment_hasLaw s t hst).identDistrib hh

theorem qvCompensatedPoisson_notFrenchGrowth :
    ¬ FrenchQvFourthMomentGrowth qvPoissonProbability qvCompensatedPoisson := by
  intro hg
  have h := qv_french_growth_mesh_limit qvPoissonProbability qvCompensatedPoisson
    qvCompensatedPoisson_hasIndepIncrements qvCompensatedPoisson_stationary_between 1
    qvCompensatedPoisson_increment_mean
    (fun s t hst => by simpa only [one_mul] using qvCompensatedPoisson_increment_variance s t hst)
    hg 0 1 (by norm_num) (by norm_num)
  exact qvCompensatedPoisson_mesh_not_inProbability 0 1 (by norm_num) (by norm_num) (by simpa only [one_mul] using h.2)

theorem qvCompensatedPoisson_time_one_notGaussian :
    ¬ HasGaussianLaw (qvCompensatedPoisson 1) qvPoissonProbability := by
  intro hG
  have he : (fun ω => qvCompensatedPoisson 1 ω-qvCompensatedPoisson 0 ω) = qvCompensatedPoisson 1 := by
    funext ω
    rw [qvCompensatedPoisson_zero,sub_zero]
  have hm := qvCompensatedPoisson_increment_mean 0 1 (by norm_num)
  have hv := qvCompensatedPoisson_increment_variance 0 1 (by norm_num)
  rw [he] at hm hv
  norm_num at hv
  have hmap := hG.map_eq_gaussianReal
  rw [hm,hv] at hmap
  norm_num at hmap
  have hl : HasLaw (qvCompensatedPoisson 1) (gaussianReal 0 1) qvPoissonProbability := ⟨hG.aemeasurable,hmap⟩
  have hz : qvPoissonProbability {ω | qvCompensatedPoisson 1 ω=(-1:ℝ)}=0 := by
    rw [hl.measure_eq (p := fun x : ℝ => x=(-1:ℝ)) (measurableSet_singleton _)]
    haveI : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal (by norm_num)
    exact measure_singleton _
  have hs : {ω | qvCompensatedPoisson 1 ω=(-1:ℝ)} = {ω | qvPoissonCount 1 ω=0} := by
    ext ω
    constructor
    · intro h
      change (qvPoissonCount 1 ω : ℝ)-1 = -1 at h
      have hr : (qvPoissonCount 1 ω : ℝ)=0 := by linarith
      exact_mod_cast hr
    · intro h
      simp [qvCompensatedPoisson,h]
  rw [hs] at hz
  have hp := qvPoisson_no_arrival_probability 1
  rw [measureReal_def,hz,ENNReal.toReal_zero] at hp
  exact (Real.exp_pos _).ne' hp.symm

theorem qvEnglish_increment_only_source_counterexample :
    IsProbabilityMeasure qvPoissonProbability ∧
    (∀ ω,qvCompensatedPoisson 0 ω=0) ∧
    (∀ t,Measurable (qvCompensatedPoisson t)) ∧
    HasIndepIncrements qvCompensatedPoisson qvPoissonProbability ∧
    (∀ s t : ℝ≥0,s ≤ t → IdentDistrib (fun ω => qvCompensatedPoisson t ω-qvCompensatedPoisson s ω)
      (fun ω => qvCompensatedPoisson (t-s) ω-qvCompensatedPoisson 0 ω) qvPoissonProbability qvPoissonProbability) ∧
    (∀ s t : ℝ≥0,s ≤ t → (∫ ω,qvCompensatedPoisson t ω-qvCompensatedPoisson s ω ∂qvPoissonProbability)=0) ∧
    (∀ s t : ℝ≥0,s ≤ t → Var[(fun ω => qvCompensatedPoisson t ω-qvCompensatedPoisson s ω);qvPoissonProbability]=(t:ℝ)-(s:ℝ)) ∧
    (∀ s t : ℝ≥0,s ≤ t → MemLp (fun ω => qvCompensatedPoisson t ω-qvCompensatedPoisson s ω) 4 qvPoissonProbability) ∧
    (∀ u v : ℝ,0 ≤ u → u < v →
      ¬ TendstoInMeasure qvPoissonProbability
        (fun δ : IntervalPartition u v => brownianPartitionQuadraticVariation
          (fun t => qvCompensatedPoisson t.toNNReal) δ)
        (comap intervalPartitionMesh (𝓝 0)) (fun _ => v-u)) ∧
    (∀ u v : ℝ,0 ≤ u → u < v →
      ¬ Tendsto (fun δ : IntervalPartition u v => eLpNorm
        (fun ω => brownianPartitionQuadraticVariation (fun t => qvCompensatedPoisson t.toNNReal) δ ω-(v-u))
        2 qvPoissonProbability) (comap intervalPartitionMesh (𝓝 0)) (𝓝 0)) ∧
    ¬ FrenchQvFourthMomentGrowth qvPoissonProbability qvCompensatedPoisson ∧
    ¬ (∀ᵐ ω ∂qvPoissonProbability,Continuous (fun t => qvCompensatedPoisson t ω)) :=
  ⟨inferInstance,qvCompensatedPoisson_zero,qvCompensatedPoisson_measurable,
    qvCompensatedPoisson_hasIndepIncrements,qvCompensatedPoisson_stationary_between,
    qvCompensatedPoisson_increment_mean,qvCompensatedPoisson_increment_variance,
    qvCompensatedPoisson_increment_memLp_four,qvCompensatedPoisson_mesh_not_inProbability,
    qvCompensatedPoisson_mesh_not_L2,qvCompensatedPoisson_notFrenchGrowth,
    qvCompensatedPoisson_not_continuous_ae⟩

theorem qvFrench_nonGaussian_full_source_companion {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ)
    (hm : ∀ t,Measurable (X t)) (hi : HasIndepIncrements X P)
    (hs : ∀ s t : ℝ≥0,s ≤ t → IdentDistrib (fun ω => X t ω-X s ω)
      (fun ω => X (t-s) ω-X 0 ω) P P)
    (c : ℝ) (hMean : ∀ s t : ℝ≥0,s ≤ t → (∫ ω,X t ω-X s ω ∂P)=0)
    (hVar : ∀ s t : ℝ≥0,s ≤ t → Var[(fun ω => X t ω-X s ω);P]=c*((t:ℝ)-(s:ℝ)))
    (hg : FrenchQvFourthMomentGrowth P X)
    (u v : ℝ) (hu : 0 ≤ u) (huv : u < v) :
    0 ≤ c ∧
    Tendsto (fun δ : IntervalPartition u v => eLpNorm
      (fun ω => brownianPartitionQuadraticVariation (fun t => X t.toNNReal) δ ω-c*(v-u)) 2 P)
      (comap intervalPartitionMesh (𝓝 0)) (𝓝 0) ∧
    TendstoInMeasure P
      (fun δ : IntervalPartition u v => brownianPartitionQuadraticVariation (fun t => X t.toNNReal) δ)
      (comap intervalPartitionMesh (𝓝 0)) (fun _ => c*(v-u)) := by
  have hc := variance_nonneg (X := fun ω => X 1 ω-X 0 ω) (μ := P)
  rw [hVar 0 1 (by norm_num)] at hc
  norm_num at hc
  exact ⟨hc,qv_french_growth_mesh_limit P X hi hs c hMean hVar hg u v hu huv⟩

end ProSto.Brownian
