import ProSto.Brownian.QuadraticVariationFrenchPartitionBound
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Full source mesh-filter L2 and probability convergence under the French
local fourth-moment growth condition. Large-mesh rows need no additional
moment hypothesis; eventual integrability is derived from local growth. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem qv_eLpNorm_of_eventual_second_moment {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (l : Filter ι) (E : ι → Ω → ℝ)
    (hMem : ∀ᶠ i in l,MemLp (E i) 2 P)
    (hMom : Tendsto (fun i => ∫ ω,E i ω^2 ∂P) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (E i) 2 P) l (𝓝 0) := by
  have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (Real.continuous_sqrt.continuousAt.tendsto.comp hMom)
  have he : (fun i => ENNReal.ofReal (Real.sqrt (∫ ω,E i ω^2 ∂P))) =ᶠ[l]
      (fun i => eLpNorm (E i) 2 P) := by
    filter_upwards [hMem] with i hi
    rw [← ofReal_lpNorm hi,lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hi.aestronglyMeasurable]
    simp [Real.sqrt_eq_rpow,sq_abs]
  simpa only [Real.sqrt_zero,ENNReal.ofReal_zero] using ht.congr' he

theorem qv_french_growth_mesh_limit {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ)
    (hi : HasIndepIncrements X P)
    (hs : ∀ s t : ℝ≥0, s ≤ t → IdentDistrib (fun ω => X t ω-X s ω)
      (fun ω => X (t-s) ω-X 0 ω) P P)
    (c : ℝ) (hMean : ∀ s t : ℝ≥0, s ≤ t → (∫ ω,X t ω-X s ω ∂P)=0)
    (hVar : ∀ s t : ℝ≥0, s ≤ t → Var[(fun ω => X t ω-X s ω);P]=c*((t:ℝ)-(s:ℝ)))
    (hg : FrenchQvFourthMomentGrowth P X)
    (u v : ℝ) (hu : 0 ≤ u) (huv : u < v) :
    Tendsto (fun δ : IntervalPartition u v => eLpNorm
      (fun ω => brownianPartitionQuadraticVariation (fun t => X t.toNNReal) δ ω-c*(v-u)) 2 P)
      (comap intervalPartitionMesh (𝓝 0)) (𝓝 0) ∧
    TendstoInMeasure P
      (fun δ : IntervalPartition u v => brownianPartitionQuadraticVariation (fun t => X t.toNNReal) δ)
      (comap intervalPartitionMesh (𝓝 0)) (fun _ => c*(v-u)) := by
  rcases hg with ⟨a,ha,C,hC,ε,hε,hg⟩
  let l : Filter (IntervalPartition u v) := comap intervalPartitionMesh (𝓝 0)
  have ht : Tendsto (fun δ : IntervalPartition u v => intervalPartitionMesh δ) l (𝓝 0) := tendsto_comap
  have he : ∀ᶠ δ in l,intervalPartitionMesh δ ≤ ε :=
    (ht.eventually (Iio_mem_nhds hε)).mono (fun _ h => h.le)
  let E : IntervalPartition u v → Ω → ℝ :=
    fun δ ω => brownianPartitionQuadraticVariation (fun t => X t.toNNReal) δ ω-c*(v-u)
  have hbound : ∀ᶠ δ in l,MemLp (E δ) 2 P ∧
      (∫ ω,E δ ω^2 ∂P) ≤ C*(intervalPartitionMesh δ)^a*(v-u) :=
    he.mono (fun δ hδ => qv_french_partition_bound P X hi hs c hMean hVar a C ε ha hC hg hu δ hδ)
  have hup : Tendsto (fun δ : IntervalPartition u v => C*(intervalPartitionMesh δ)^a*(v-u)) l (𝓝 0) := by
    have hh := (((Real.continuous_rpow_const ha.le).continuousAt.tendsto.comp ht).const_mul C).mul_const (v-u)
    simpa only [Real.zero_rpow ha.ne',mul_zero,zero_mul,Function.comp_def] using hh
  have hmom : Tendsto (fun δ => ∫ ω,E δ ω^2 ∂P) l (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall (fun _ => integral_nonneg (fun ω => sq_nonneg (E _ ω))))
      (hbound.mono (fun _ h => h.2)) hup
  have hL := qv_eLpNorm_of_eventual_second_moment P l E (hbound.mono (fun _ h => h.1)) hmom
  exact ⟨hL,tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2:ℝ≥0∞) ≠ 0) hL⟩

end ProSto.Brownian
