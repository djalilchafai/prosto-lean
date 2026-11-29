import ProSto.Brownian.ItoSourceCompactLpCompletion

/-! Actual elementary compact-path evaluation in original-space L2.
Evaluation is a continuous linear map, preparing the derived martingale
and terminal identities for the compact completion. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section
namespace ItoSourceDyadicElement
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}

def processLp (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (a : ItoSourceDyadicElement P F T) (t : ℝ≥0) : Lp ℝ 2 P :=
  (a.process_memLp hB j t).toLp (a.process (B := B) j t)

lemma processLp_ae (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (a : ItoSourceDyadicElement P F T) (t : ℝ≥0) :
    (a.processLp hB j t : Ω → ℝ) =ᵐ[P] a.process (B := B) j t :=
  (a.process_memLp hB j t).coeFn_toLp

lemma compactLp_eval (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (a : ItoSourceDyadicElement P F T) (t : Icc (0 : ℝ≥0) T) :
    (ContinuousMap.evalCLM ℝ t : C(Icc (0 : ℝ≥0) T,ℝ) →L[ℝ] ℝ).compLpL 2 P
      (a.compactLp hB j)=a.processLp hB j t := by
  apply Lp.ext
  have he := (ContinuousMap.evalCLM ℝ t : C(Icc (0 : ℝ≥0) T,ℝ) →L[ℝ] ℝ).coeFn_compLpL
    (a.compactLp hB j)
  have hp : (a.compactLp hB j : Ω → C(Icc (0 : ℝ≥0) T,ℝ)) =ᵐ[P] a.compactPath hB j :=
    (a.compactPath_memLp hB j).coeFn_toLp
  filter_upwards [he,hp,a.compactPath_ae hB j,a.processLp_ae hB j t] with ω he hp hc hM
  rw [he]
  change a.compactLp hB j ω t=a.processLp hB j t ω
  rw [hp,hc t,hM]

lemma processLp_terminal (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (a : ItoSourceDyadicElement P F T) : a.processLp hB j T=a.integralLp hB j := by
  apply Lp.ext
  have hs : (a.integralLp hB j : Ω → ℝ) =ᵐ[P] a.sum (B := B) j :=
    (a.sum_memLp hB j).coeFn_toLp
  filter_upwards [a.processLp_ae hB j T,hs] with ω hM hS
  rw [hM,hS]
  exact congrFun (a.process_terminal j) ω

lemma process_clamp (j : Fin d) (a : ItoSourceDyadicElement P F T) (t : ℝ≥0) :
    a.process (B := B) j t=a.process (B := B) j (min t T) := by
  funext ω
  unfold process itoSourceElementaryProcess
  apply Finset.sum_congr rfl
  intro i hi
  have hright : itoSourceDyadicGrid T a.level (i+1) ≤ T := by
    calc
      _ ≤ itoSourceDyadicGrid T a.level (2^a.level) :=
        itoSourceDyadicGrid_monotone T a.level (Finset.mem_range.mp hi)
      _ = T := itoSourceDyadicGrid_terminal T a.level
  have hleft : itoSourceDyadicGrid T a.level i ≤ T :=
    (itoSourceDyadicGrid_monotone T a.level (Nat.le_succ i)).trans hright
  simp only [itoSourceAtomProcess,min_assoc,min_eq_right hright,min_eq_right hleft]

end ItoSourceDyadicElement
end
end ProSto.Brownian
