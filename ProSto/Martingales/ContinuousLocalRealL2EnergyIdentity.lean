import Mathlib.MeasureTheory.Function.L2Space

/-! Actual real second moments and L2 distances, without any law or
Gaussian assumption. These identities turn finite comparison energies into
the completed-space metric used by the source mesh limit. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

lemma continuousLocal_real_memLp_square_norm {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (f : Ω → ℝ) (hf : MemLp f 2 P) :
    (∫ ω, (f ω)^2 ∂P)=‖hf.toLp f‖^2 := by
  rw [← real_inner_self_eq_norm_sq (hf.toLp f),L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with ω hω
  rw [hω]
  simp [pow_two]

lemma continuousLocal_real_L2_distance_square {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (f g : Ω → ℝ) (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    (∫ ω, (f ω-g ω)^2 ∂P)=dist (hf.toLp f) (hg.toLp g)^2 := by
  have hh := continuousLocal_real_memLp_square_norm P (f-g) (hf.sub hg)
  rw [MemLp.toLp_sub hf hg] at hh
  rw [dist_eq_norm]
  exact hh

end
end ProSto.Martingales
