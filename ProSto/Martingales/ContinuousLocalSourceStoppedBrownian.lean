import ProSto.Martingales.ContinuousLocalSourceDeterministicStop
import ProSto.Brownian.BmdmFullSourceTheorem
import ProSto.Brownian.BrownianSourceVectorFiltered

/-! Genuine source Brownian motion stopped at a deterministic finite time.
Its continuous increasing compensated-square bracket candidate is derived
from primitive filtered Brownian hypotheses, not a supplied bracket contract.
General bracket existence/uniqueness is a separate source prerequisite. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → Fin 1 → ℝ}

def continuousSourceStoppedBrownian (B : ℝ≥0 → Ω → Fin 1 → ℝ) (c t : ℝ≥0) (ω : Ω) : ℝ :=
  B (min t c) ω 0

def continuousSourceStoppedBrownianClock (c t : ℝ≥0) (_ω : Ω) : ℝ := (min t c : ℝ≥0)

lemma continuousSourceBrownian_initial_memLp (hB : IsSourceFilteredBrownian 1 P F B) :
    MemLp (fun ω => B 0 ω 0) 2 P := by
  apply MemLp.ae_eq (hf_Lp := (memLp_const (0 : ℝ) : MemLp (fun _ : Ω => (0 : ℝ)) 2 P))
  filter_upwards [hB.zero_ae] with ω hω
  simp [hω]

lemma continuousSourceStoppedBrownian_martingale (hB : IsSourceFilteredBrownian 1 P F B) (c : ℝ≥0) :
    Martingale (continuousSourceStoppedBrownian B c) F P := by
  have hS : IsSourceFilteredBrownianFromStart 1 P F B :=
    ⟨hB.adapted,hB.continuous_ae,hB.increment_law,hB.increment_indep⟩
  exact continuousSourceMartingale_deterministic_stop
    (hS.coordinate_martingale 0 ((continuousSourceBrownian_initial_memLp hB).integrable (by norm_num))) c

omit [IsProbabilityMeasure P] in
lemma continuousSourceStoppedBrownian_continuous (hB : IsSourceFilteredBrownian 1 P F B) (c : ℝ≥0) :
    ∀ᵐ ω ∂P, Continuous (fun t => continuousSourceStoppedBrownian B c t ω) := by
  filter_upwards [hB.continuous_ae] with ω hω
  exact (continuous_apply 0).comp (hω.comp (continuous_id.min continuous_const))

lemma continuousSourceStoppedBrownian_isLocal (hB : IsSourceFilteredBrownian 1 P F B) (c : ℝ≥0) :
    IsSourceContinuousLocalMartingale F P (continuousSourceStoppedBrownian B c) :=
  continuousSourceMartingale_isLocal (continuousSourceStoppedBrownian_martingale hB c)
    (continuousSourceStoppedBrownian_continuous hB c)

lemma continuousSourceStoppedBrownian_intrinsic_bracket (hB : IsSourceFilteredBrownian 1 P F B) (c : ℝ≥0) :
    IsSourceContinuousBracket F P (continuousSourceStoppedBrownian B c)
      (continuousSourceStoppedBrownianClock c) := by
  have hS : IsSourceFilteredBrownianFromStart 1 P F B :=
    ⟨hB.adapted,hB.continuous_ae,hB.increment_law,hB.increment_indep⟩
  have hQ : Martingale (fun t ω => (B t ω 0)^2-(t : ℝ)) F P := by
    convert hS.compensated_product_martingale 0 0
      (continuousSourceBrownian_initial_memLp hB) (continuousSourceBrownian_initial_memLp hB) using 1
    funext t ω
    simp [pow_two]
  have hStop := continuousSourceMartingale_deterministic_stop hQ c
  have hm := continuousSourceStoppedBrownian_martingale hB c
  have ha : StronglyAdapted F (continuousSourceStoppedBrownianClock (Ω := Ω) c) :=
    fun t => stronglyMeasurable_const
  have hNadapt : StronglyAdapted F (fun t ω =>
      (continuousSourceStoppedBrownian B c t ω-continuousSourceStoppedBrownian B c 0 ω)^2-
        continuousSourceStoppedBrownianClock c t ω) := by
    intro t
    exact ((continuous_pow 2).comp_stronglyMeasurable
      ((hm.stronglyMeasurable t).sub ((hm.stronglyMeasurable 0).mono (F.mono bot_le)))).sub (ha t)
  have hN := hStop.congr hNadapt (fun t => by
    filter_upwards [hB.zero_ae] with ω hω
    simp [continuousSourceStoppedBrownian,continuousSourceStoppedBrownianClock,hω])
  have hcont : ∀ᵐ ω ∂P, Continuous (fun t =>
      (continuousSourceStoppedBrownian B c t ω-continuousSourceStoppedBrownian B c 0 ω)^2-
        continuousSourceStoppedBrownianClock c t ω) := by
    filter_upwards [continuousSourceStoppedBrownian_continuous hB c] with ω hω
    exact ((hω.sub continuous_const).pow 2).sub (by unfold continuousSourceStoppedBrownianClock; fun_prop)
  refine ⟨continuousSourceStoppedBrownian_isLocal hB c,ha,Eventually.of_forall (fun ω => ?_),Eventually.of_forall (fun ω => ?_),
    Eventually.of_forall (fun ω => ?_),continuousSourceMartingale_isLocal hN hcont⟩
  · unfold continuousSourceStoppedBrownianClock
    fun_prop
  · simp [continuousSourceStoppedBrownianClock]
  · intro s t hst
    exact_mod_cast min_le_min_right c hst

end
end ProSto.Martingales
