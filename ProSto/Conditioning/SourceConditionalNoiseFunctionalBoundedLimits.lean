import ProSto.Conditioning.SourceConditionalNoiseFunctionalBoundedDomain
import ProSto.Conditioning.SourceConditionalDominatedConvergence

/-! Actual bounded-monotone closure of the functional noise class583–587.
A stronger bounded-pointwise closure is derived by the accepted actual
conditional DCT and ordinary row DCT. All input/limit integrability and
average convergence prerequisites are derived from the ordinary bound. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section
namespace ProSto.Conditioning

 theorem sourceNoiseFunctionalBoundedClass_limit
    {Ω E F : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (X : Ω → E) (Y : Ω → F) (hX : Measurable[mΩ] X) (hY : Measurable[B] Y)
    (f : ℕ → E × F → ℝ) (g : E × F → ℝ) (hg : Measurable g)
    (C : ℝ) (hb : ∀ n p, ‖f n p‖ ≤ C)
    (hL : ∀ n, SourceNoiseFunctionalBoundedClass (mΩ:=mΩ) P B hB X Y (f n))
    (ht : ∀ p, Tendsto (fun n => f n p) atTop (𝓝 (g p))) :
    SourceNoiseFunctionalBoundedClass (mΩ:=mΩ) P B hB X Y g := by
  letI : MeasurableSpace Ω := mΩ
  have hf (n : ℕ) : Measurable (f n) := (hL n).1
  have hbg (p : E × F) : ‖g p‖ ≤ C :=
    le_of_tendsto (ht p).norm (Eventually.of_forall fun n => hb n p)
  let hi (n : ℕ) := sourceNoiseFunctional_observation_integrable P B hB X Y hX hY (f n) (hf n) C (hb n)
  have hce (n : ℕ) : sourceSignedConditionalCandidate P B hB (fun ω => f n (X ω,Y ω)) (hi n) =ᵐ[P]
      fun ω => sourceConditionalNoiseSignedAverage P X (f n) (Y ω) := by
    obtain ⟨hfn,hbfn,hifn,hEq⟩ := hL n
    exact hEq
  have hDom (n : ℕ) : ∀ᵐ ω ∂P, |f n (X ω,Y ω)| ≤ C :=
    Eventually.of_forall fun ω => hb n (X ω,Y ω)
  obtain ⟨hgi,hCond,hOther⟩ := sourceSignedCandidate_dominated_convergence P B hB
    (fun n ω => f n (X ω,Y ω)) (fun ω => g (X ω,Y ω)) (fun _ => C) hi
      (integrable_const C) hDom (Eventually.of_forall fun ω => ht (X ω,Y ω))
  refine ⟨hg,⟨C,hbg⟩,hgi,?_⟩
  filter_upwards [hCond,ae_all_iff.mpr hce] with ω hCond hce
  have hAvg := sourceNoiseFunctional_average_limit P X hX f g hf C hb ht (Y ω)
  have hEq : (fun n => sourceSignedConditionalCandidate P B hB (fun v => f n (X v,Y v)) (hi n) ω)=
      (fun n => sourceConditionalNoiseSignedAverage P X (f n) (Y ω)) := funext hce
  rw [hEq] at hCond
  exact tendsto_nhds_unique hCond hAvg

end ProSto.Conditioning
