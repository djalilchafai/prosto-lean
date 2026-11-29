import ProSto.Brownian.ItoSourceContinuousPathRepresentative
import ProSto.Brownian.ItoSourceElementaryProcesses

/-! Actual compact continuous versions of elementary Itô martingales,
with derived time×probability L2 membership from continuous Doob. Raw
adaptation belongs to the original elementary process; the continuous
representative agrees on one full event simultaneously in time. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section
namespace ItoSourceDyadicElement
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}

def process (j : Fin d) (a : ItoSourceDyadicElement P F T) (t : ℝ≥0) (ω : Ω) : ℝ :=
  itoSourceElementaryProcess (fun t ω => B t ω j) (itoSourceDyadicGrid T a.level)
    a.coefficient (2^a.level) t ω

lemma process_martingale (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (a : ItoSourceDyadicElement P F T) : Martingale (a.process (B := B) j) F P :=
  itoSourceElementaryProcess_martingale hB j (itoSourceDyadicGrid T a.level)
    (itoSourceDyadicGrid_monotone T a.level) a.coefficient a.measurable a.memLp (2^a.level)

lemma process_memLp (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (a : ItoSourceDyadicElement P F T) (t : ℝ≥0) : MemLp (a.process (B := B) j t) 2 P :=
  itoSourceElementaryProcess_memLp hB j (itoSourceDyadicGrid T a.level)
    (itoSourceDyadicGrid_monotone T a.level) a.coefficient a.measurable a.memLp (2^a.level) t

lemma process_continuous_ae (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (a : ItoSourceDyadicElement P F T) : ∀ᵐ ω ∂P, Continuous (fun t => a.process (B := B) j t ω) :=
  itoSourceElementaryProcess_continuous_ae hB j (itoSourceDyadicGrid T a.level) a.coefficient (2^a.level)

lemma process_terminal (j : Fin d) (a : ItoSourceDyadicElement P F T) :
    a.process (B := B) j T=a.sum (B := B) j := by
  have he := itoSourceElementaryProcess_terminal (fun t ω => B t ω j) (itoSourceDyadicGrid T a.level)
    (itoSourceDyadicGrid_monotone T a.level) a.coefficient (2^a.level)
  funext ω
  change itoSourceElementaryProcess (fun t ω => B t ω j) (itoSourceDyadicGrid T a.level)
    a.coefficient (2^a.level) T ω=itoSourceElementarySum (fun t ω => B t ω j)
      (itoSourceDyadicGrid T a.level) a.coefficient (2^a.level) ω
  simpa only [itoSourceDyadicGrid_terminal] using congrFun he ω

private theorem compactPath_exists (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (a : ItoSourceDyadicElement P F T) :
    ∃ X : Ω → C(Icc (0 : ℝ≥0) T,ℝ), Measurable X ∧
      (∀ᵐ ω ∂P, ∀ t : Icc (0 : ℝ≥0) T, X ω t=a.process (B := B) j t ω) :=
  itoSource_compact_continuous_representative P (a.process (B := B) j)
    (fun t => ((a.process_martingale hB j).stronglyAdapted t).measurable.mono (F.le t) le_rfl)
    (a.process_continuous_ae hB j) T

def compactPath (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (a : ItoSourceDyadicElement P F T) : Ω → C(Icc (0 : ℝ≥0) T,ℝ) :=
  (compactPath_exists hB j a).choose

lemma compactPath_measurable (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (a : ItoSourceDyadicElement P F T) : Measurable (a.compactPath hB j) :=
  (compactPath_exists hB j a).choose_spec.1

lemma compactPath_ae (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (a : ItoSourceDyadicElement P F T) : ∀ᵐ ω ∂P, ∀ t : Icc (0 : ℝ≥0) T,
      a.compactPath hB j ω t=a.process (B := B) j t ω :=
  (compactPath_exists hB j a).choose_spec.2

lemma compactPath_lintegral_bound (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (a : ItoSourceDyadicElement P F T) :
    (∫⁻ ω, ENNReal.ofReal (‖a.compactPath hB j ω‖^2) ∂P) ≤
      ENNReal.ofReal (4*∫ ω, (a.sum (B := B) j ω)^2 ∂P) := by
  have he := sourceWiener_continuous_doob P F (a.process (B := B) j)
    (a.process_martingale hB j) T (a.compactPath hB j)
    (fun t => (a.compactPath_ae hB j).mono (fun ω hω => hω t))
    (a.process_memLp hB j)
  simpa only [a.process_terminal j] using he

lemma compactPath_memLp (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (a : ItoSourceDyadicElement P F T) : MemLp (a.compactPath hB j) 2 P := by
  have hm : AEStronglyMeasurable (a.compactPath hB j) P := (a.compactPath_measurable hB j).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  refine ⟨hm.norm.pow 2,(hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall (fun ω => sq_nonneg ‖a.compactPath hB j ω‖))).mpr ?_⟩
  exact (a.compactPath_lintegral_bound hB j).trans_lt ENNReal.ofReal_lt_top

def compactLp (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (a : ItoSourceDyadicElement P F T) : Lp C(Icc (0 : ℝ≥0) T,ℝ) 2 P :=
  (a.compactPath_memLp hB j).toLp (a.compactPath hB j)

end ItoSourceDyadicElement
end
end ProSto.Brownian
