import ProSto.Poisson.InsurancePoissonRuinLadderOvershoot

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace ProSto.Poisson

def insuranceRuinLadderTimes {Ω : Type*} (Z : ℕ → Ω → ℝ) (c : ℝ) : ℕ → Ω → WithTop ℕ
  | 0 => fun _ => 0
  | j+1 => insuranceRuinLadderNext Z c (insuranceRuinLadderTimes Z c j)

def insuranceRuinLadderHeight {Ω : Type*} (Z : ℕ → Ω → ℝ) (c : ℝ) (j : ℕ) (ω : Ω) : ℝ :=
  insuranceRuinLadderSum Z ((insuranceRuinLadderTimes Z c j ω).untopD 0) ω

def insuranceRuinLadderGain {Ω : Type*} (Z : ℕ → Ω → ℝ) (c : ℝ) (j : ℕ) (ω : Ω) : ℝ :=
  insuranceRuinLadderOvershoot c
    (insuranceRuinLadderStoppedTail Z (insuranceRuinLadderTimes Z c j) ω)

theorem insuranceRuinLadderTimes_isStoppingTime {Ω : Type*} [MeasurableSpace Ω]
    (Z : ℕ → Ω → ℝ) (hZ : ∀ i, Measurable (Z i)) (c : ℝ) (j : ℕ) :
    IsStoppingTime (insuranceRuinLadderFiltration Z hZ) (insuranceRuinLadderTimes Z c j) := by
  induction j with
  | zero => exact isStoppingTime_const _ 0
  | succ j hj => exact insuranceRuinLadderNext_isStoppingTime Z hZ c _ hj

theorem insuranceRuinLadderTimes_finite {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → ℝ) (hZ : ∀ i, Measurable (Z i))
    (hi : iIndepFun Z P) (heq : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    (c : ℝ) (hcross : ∀ᵐ ω ∂P, insuranceRuinLadderFirstCrossing Z c ω ≠ ⊤) (j : ℕ) :
    ∀ᵐ ω ∂P, insuranceRuinLadderTimes Z c j ω ≠ ⊤ := by
  induction j with
  | zero => exact Filter.Eventually.of_forall (fun _ => by simp [insuranceRuinLadderTimes])
  | succ j hj =>
    exact insuranceRuinLadderNext_finite P Z hZ hi heq c hcross _
      (insuranceRuinLadderTimes_isStoppingTime Z hZ c j) hj

theorem insuranceRuinLadderTimes_lower_bound {Ω : Type*}
    (Z : ℕ → Ω → ℝ) (c : ℝ) (j : ℕ) (ω : Ω) :
    (j : WithTop ℕ) ≤ insuranceRuinLadderTimes Z c j ω := by
  induction j with
  | zero => simp [insuranceRuinLadderTimes]
  | succ j hj =>
    change ((j+1 : ℕ) : WithTop ℕ) ≤
      insuranceRuinLadderTimes Z c j ω + insuranceRuinLadderFirstCrossing
        (fun i (u : ℕ → ℝ) => u i) c (insuranceRuinLadderStoppedTail Z (insuranceRuinLadderTimes Z c j) ω)
    have h1 : (1 : WithTop ℕ) ≤ insuranceRuinLadderFirstCrossing
        (fun i (u : ℕ → ℝ) => u i) c (insuranceRuinLadderStoppedTail Z (insuranceRuinLadderTimes Z c j) ω) :=
      le_hittingAfter _
    exact add_le_add hj h1

theorem insuranceRuinLadderGain_measurable {Ω : Type*} [MeasurableSpace Ω]
    (Z : ℕ → Ω → ℝ) (hZ : ∀ i, Measurable (Z i)) (c : ℝ) (j : ℕ) :
    Measurable (insuranceRuinLadderGain Z c j) :=
  (insuranceRuinLadderOvershoot_measurable c).comp
    (insuranceRuinLadderStoppedTail_measurable Z hZ _ (insuranceRuinLadderTimes_isStoppingTime Z hZ c j))

theorem insuranceRuinLadderGain_identDistrib {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → ℝ) (hZ : ∀ i, Measurable (Z i))
    (hi : iIndepFun Z P) (heq : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    (c : ℝ) (hcross : ∀ᵐ ω ∂P, insuranceRuinLadderFirstCrossing Z c ω ≠ ⊤) (j : ℕ) :
    IdentDistrib (insuranceRuinLadderGain Z c j) (insuranceRuinLadderGain Z c 0) P P := by
  have hlaw (j : ℕ) := (insuranceRuinLadderStoppedTail_law P Z hZ hi heq _
    (insuranceRuinLadderTimes_isStoppingTime Z hZ c j)
    (insuranceRuinLadderTimes_finite P Z hZ hi heq c hcross j)).comp
    (insuranceRuinLadderOvershoot_measurable c)
  exact (hlaw j).trans (hlaw 0).symm

theorem insuranceRuinLadderNext_height {Ω : Type*} (Z : ℕ → Ω → ℝ) (c : ℝ)
    (τ : Ω → WithTop ℕ) (ω : Ω) (hτ : τ ω ≠ ⊤)
    (hχ : insuranceRuinLadderFirstCrossing (fun i (u : ℕ → ℝ) => u i) c
      (insuranceRuinLadderStoppedTail Z τ ω) ≠ ⊤) :
    insuranceRuinLadderSum Z ((insuranceRuinLadderNext Z c τ ω).untopD 0) ω =
      insuranceRuinLadderSum Z ((τ ω).untopD 0) ω +
        insuranceRuinLadderOvershoot c (insuranceRuinLadderStoppedTail Z τ ω) := by
  obtain ⟨n,hn⟩ := WithTop.ne_top_iff_exists.mp hτ
  obtain ⟨k,hk⟩ := WithTop.ne_top_iff_exists.mp hχ
  have hsum := insuranceRuinLadderSum_shift Z n k ω
  have hnext : insuranceRuinLadderNext Z c τ ω = ((n+k : ℕ) : WithTop ℕ) := by
    unfold insuranceRuinLadderNext
    rw [← hn,← hk]
    rfl
  rw [hnext]
  unfold insuranceRuinLadderOvershoot
  rw [← hk,← hn]
  unfold insuranceRuinLadderStoppedTail
  rw [← hn]
  change insuranceRuinLadderSum Z (n+k) ω = insuranceRuinLadderSum Z n ω +
    ∑ i ∈ Finset.range k, insuranceRuinLadderTail Z n ω i
  linarith

theorem insuranceRuinLadder_iteration_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → ℝ) (hZ : ∀ i, Measurable (Z i))
    (hi : iIndepFun Z P) (heq : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    (c : ℝ) (hcross : ∀ᵐ ω ∂P, insuranceRuinLadderFirstCrossing Z c ω ≠ ⊤) :
    ∀ᵐ ω ∂P, ∀ j, insuranceRuinLadderTimes Z c j ω ≠ ⊤ ∧
      c < insuranceRuinLadderGain Z c j ω ∧
      insuranceRuinLadderHeight Z c (j+1) ω =
        insuranceRuinLadderHeight Z c j ω + insuranceRuinLadderGain Z c j ω := by
  have ht (j : ℕ) := insuranceRuinLadderTimes_finite P Z hZ hi heq c hcross j
  have hχ (j : ℕ) := (insuranceRuinLadderStoppedTail_crossing_law P Z hZ hi heq _
    (insuranceRuinLadderTimes_isStoppingTime Z hZ c j) (ht j) c).symm.ae_snd
    (measurableSet_singleton (⊤ : WithTop ℕ)).compl hcross
  filter_upwards [ae_all_iff.mpr ht,ae_all_iff.mpr hχ] with ω htω hχω
  intro j
  refine ⟨htω j,insuranceRuinLadderOvershoot_gt _ c _ (hχω j),?_⟩
  exact insuranceRuinLadderNext_height Z c _ ω (htω j) (hχω j)

end ProSto.Poisson
