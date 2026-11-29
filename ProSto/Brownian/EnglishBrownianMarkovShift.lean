import ProSto.Brownian.EnglishBrownianMarkovCounterexample
import ProSto.Brownian.EnglishBrownianMarkovNaturalSlice

/-! The shifted process itself remains Brownian under the weak definition;
its independence from the past is a distinct, false unqualified assertion. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

def sourceShiftedBrownian {Ω : Type*} {d : ℕ}
    (B : ℝ≥0 → Ω → Fin d → ℝ) (T u : ℝ≥0) (ω : Ω) := B (T+u) ω-B T ω

theorem IsEnglishSourceBrownian.shift_isEnglish
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → Fin d → ℝ} (hB : IsEnglishSourceBrownian d P B) (T : ℝ≥0) :
    IsEnglishSourceBrownian d P (sourceShiftedBrownian B T) := by
  refine ⟨fun u => (hB.measurable (T+u)).sub (hB.measurable T),?_,?_,?_⟩
  · filter_upwards [hB.continuous_ae] with ω hω
    exact (hω.comp (continuous_const.add continuous_id)).sub continuous_const
  · intro n u _ hu
    have hi := hB.hasIndepIncrements n (fun i => T+u i)
      (fun i j hij => by
        dsimp
        gcongr
        exact hu.monotone hij)
    convert hi using 1
    funext i ω
    dsimp [sourceShiftedBrownian]
    abel
  · intro s t hst
    have hTst : T+s≤T+t := by gcongr
    have hl := hB.increment_law (T+s) (T+t) hTst
    have hv : (T+t)-(T+s)=t-s := by
      apply NNReal.coe_injective
      simp only [NNReal.coe_sub hTst,NNReal.coe_add,NNReal.coe_sub hst]
      ring
    rw [hv] at hl
    convert hl using 1
    funext ω
    dsimp [sourceShiftedBrownian]
    abel

theorem sourceShiftedBrownian_zero {Ω : Type*} {d : ℕ}
    (B : ℝ≥0 → Ω → Fin d → ℝ) (T : ℝ≥0) (ω : Ω) :
    sourceShiftedBrownian B T 0 ω=0 := by simp [sourceShiftedBrownian]

theorem IsEnglishSourceBrownian.shift_isFrench
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → Fin d → ℝ} (hB : IsEnglishSourceBrownian d P B) (T : ℝ≥0) :
    IsFrenchSourceBrownian d P (sourceShiftedBrownian B T) := by
  refine ⟨hB.shift_isEnglish T,?_⟩
  intro n u
  have he : sourceShiftedBrownian B T 0 = fun _ => (0 : Fin d → ℝ) := by
    funext ω
    exact sourceShiftedBrownian_zero B T ω
  rw [he]
  exact indepFun_const_left _ _

def SourceNaturalWeakMarkov {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (B : ℝ≥0 → Ω → Fin d → ℝ) (hm : ∀ t, Measurable (B t)) : Prop :=
  ∀ T : ℝ≥0, 0<T → IsFrenchSourceBrownian d P (sourceShiftedBrownian B T) ∧
    (∀ ω, sourceShiftedBrownian B T 0 ω=0) ∧
    Indep (MeasurableSpace.comap (fun ω u => sourceShiftedBrownian B T u ω) inferInstance)
      (Filtration.natural B (fun r => (hm r).stronglyMeasurable) T) P

theorem englishBrownianNonMarkov_increment_not_independent_natural :
    ¬ Indep (MeasurableSpace.comap (fun ω => englishBrownianNonMarkov 2 ω-englishBrownianNonMarkov 1 ω) inferInstance)
      (Filtration.natural englishBrownianNonMarkov
        (fun r => (englishBrownianNonMarkov_isEnglish.measurable r).stronglyMeasurable) 1)
      (brownianSourceVectorProbability 1) := by
  intro hi
  have h := source_natural_independent_increment_conditional_pair englishBrownianNonMarkov
    englishBrownianNonMarkov_isEnglish.measurable 1 2 (2-1)
    (englishBrownianNonMarkov_isEnglish.increment_law 1 2 (by norm_num)) hi
    englishMarkovArctanTest englishMarkovArctanTest_measurable (Real.pi/2) englishMarkovArctanTest_bound
  exact englishBrownianNonMarkov_arctan_markov_equality_false (h.1.trans h.2.symm)

theorem englishBrownianNonMarkov_future_not_independent_natural :
    ¬ Indep (MeasurableSpace.comap (fun ω u => sourceShiftedBrownian englishBrownianNonMarkov 1 u ω) inferInstance)
      (Filtration.natural englishBrownianNonMarkov
        (fun r => (englishBrownianNonMarkov_isEnglish.measurable r).stronglyMeasurable) 1)
      (brownianSourceVectorProbability 1) := by
  intro hi
  apply englishBrownianNonMarkov_increment_not_independent_natural
  apply indep_of_indep_of_le_left hi
  have he := MeasurableSpace.comap_le_comap_pi
    (g := fun (u : ℝ≥0) ω => sourceShiftedBrownian englishBrownianNonMarkov 1 u ω) 1
  simpa only [sourceShiftedBrownian,show (1 : ℝ≥0)+1=2 by norm_num] using he

theorem englishBrownianNonMarkov_not_weak_markov :
    ¬ SourceNaturalWeakMarkov (brownianSourceVectorProbability 1) englishBrownianNonMarkov
      englishBrownianNonMarkov_isEnglish.measurable := by
  intro h
  exact englishBrownianNonMarkov_future_not_independent_natural (h 1 (by norm_num)).2.2

end ProSto.Brownian
