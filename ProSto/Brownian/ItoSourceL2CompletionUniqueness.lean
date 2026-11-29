import ProSto.Brownian.ItoSourceDyadicLpCompletion

/-! Independence of the L2 completion from all dyadic representations and
approximating sequences. These are closure lemmas for the constructed
actual sums, not stochastic-integral contracts assumed at source level. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section

theorem itoSourceDyadicIntegral_limit_edist
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d) {T : ℝ≥0}
    (a b : ℕ → ItoSourceDyadicElement P F T)
    (L M : Lp ℝ 2 (itoSourceTimeProbability P T)) (I J : Lp ℝ 2 P)
    (ha : Tendsto (fun n => (a n).timeLp) atTop (𝓝 L))
    (hb : Tendsto (fun n => (b n).timeLp) atTop (𝓝 M))
    (hI : Tendsto (fun n => (a n).integralLp hB j) atTop (𝓝 I))
    (hJ : Tendsto (fun n => (b n).integralLp hB j) atTop (𝓝 J)) :
    edist I J=edist L M := by
  have hleft := hI.edist hJ
  have hright := ha.edist hb
  have he : (fun n => edist ((a n).integralLp hB j) ((b n).integralLp hB j))=
      (fun n => edist (a n).timeLp (b n).timeLp) :=
    funext (fun n => ItoSourceDyadicElement.integralLp_edist hB j (a n) (b n))
  rw [he] at hleft
  exact tendsto_nhds_unique hleft hright

theorem itoSourceDyadicIntegral_limit_unique
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d) {T : ℝ≥0}
    (a b : ℕ → ItoSourceDyadicElement P F T)
    (L : Lp ℝ 2 (itoSourceTimeProbability P T)) (I J : Lp ℝ 2 P)
    (ha : Tendsto (fun n => (a n).timeLp) atTop (𝓝 L))
    (hb : Tendsto (fun n => (b n).timeLp) atTop (𝓝 L))
    (hI : Tendsto (fun n => (a n).integralLp hB j) atTop (𝓝 I))
    (hJ : Tendsto (fun n => (b n).integralLp hB j) atTop (𝓝 J)) : I=J := by
  apply edist_eq_zero.mp
  simpa only [edist_self] using itoSourceDyadicIntegral_limit_edist hB j a b L L I J ha hb hI hJ

end
end ProSto.Brownian
