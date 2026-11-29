import ProSto.Brownian.QuadraticStochasticSumLimits
import ProSto.Brownian.BmdmFullSourceTheorem
import ProSto.Brownian.VectorTimeInversionSourceBrownian

/-! The quadratic Itô/Stratonovich/anticipative source formulas on the
original filtered probability space. No stochastic integral is postulated:
the values below are actual limits of the specified finite sums. General
integration for adapted càdlàg integrands is a separate source obligation. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

def sourceQuadraticIto {Ω : Type*} (B : ℝ≥0 → Ω → Fin 1 → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ((B t ω 0)^2-(t:ℝ))/2

def sourceQuadraticStratonovich {Ω : Type*} (B : ℝ≥0 → Ω → Fin 1 → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (B t ω 0)^2/2

def sourceQuadraticAnticipative {Ω : Type*} (B : ℝ≥0 → Ω → Fin 1 → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ((B t ω 0)^2+(t:ℝ))/2

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → Fin 1 → ℝ}

theorem sourceQuadraticIto_martingale (hB : IsSourceFilteredBrownian 1 P F B) :
    Martingale (sourceQuadraticIto B) F P := by
  have h0 : MemLp (fun ω => B 0 ω (0:Fin 1)) 2 P := by
    apply MemLp.ae_eq (hf_Lp := (memLp_const (0:ℝ) : MemLp (fun _ : Ω => (0:ℝ)) 2 P))
    filter_upwards [hB.zero_ae] with ω hω
    simp [hω]
  let hS : IsSourceFilteredBrownianFromStart 1 P F B :=
    ⟨hB.adapted,hB.continuous_ae,hB.increment_law,hB.increment_indep⟩
  have hM := hS.compensated_product_martingale (0:Fin 1) (0:Fin 1) h0 h0
  convert Martingale.smul (1/2:ℝ) hM using 1
  funext t ω
  simp only [sourceQuadraticIto,Pi.smul_apply,smul_eq_mul,ite_true,mul_one]
  ring

theorem sourceQuadratic_square_moment (hB : IsSourceFilteredBrownian 1 P F B) (t : ℝ≥0) :
    (∫ ω,(B t ω 0)^2 ∂P)=(t:ℝ) := by
  have hv := hB.isEnglishSourceBrownian.zeroStart_hasLaw hB.zero_ae t
  have hl : HasLaw (fun ω => B t ω 0) (gaussianReal 0 t) P :=
    ((measurePreserving_eval (fun _ : Fin 1 => gaussianReal 0 t) (0:Fin 1)).hasLaw).comp hv
  have hmean : (∫ ω,B t ω 0 ∂P)=0 := hl.integral_eq.trans integral_id_gaussianReal
  have hvar : Var[(fun ω => B t ω 0);P]=(t:ℝ) := by
    rw [hl.variance_eq,variance_id_gaussianReal]
  have hh := variance_eq_sub hl.hasGaussianLaw.memLp_two
  rw [hmean] at hh
  simpa only [Pi.pow_apply,zero_pow (by norm_num : (2:ℕ)≠0),sub_zero,hvar] using hh.symm

theorem sourceQuadraticIto_centered (hB : IsSourceFilteredBrownian 1 P F B) (t : ℝ≥0) :
    (∫ ω,sourceQuadraticIto B t ω ∂P)=0 := by
  have hM := sourceQuadraticIto_martingale hB
  have he := hM.setIntegral_eq (i := 0) (j := t) bot_le
    (@MeasurableSet.univ Ω (F 0))
  simp only [Measure.restrict_univ] at he
  have hz : sourceQuadraticIto B 0 =ᵐ[P] (fun _ => (0:ℝ)) := by
    filter_upwards [hB.zero_ae] with ω hω
    simp [sourceQuadraticIto,hω]
  rw [integral_congr_ae hz] at he
  simpa using he.symm

theorem sourceQuadraticStratonovich_mean (hB : IsSourceFilteredBrownian 1 P F B) (t : ℝ≥0) :
    (∫ ω,sourceQuadraticStratonovich B t ω ∂P)=(t:ℝ)/2 := by
  simp only [sourceQuadraticStratonovich,integral_div,sourceQuadratic_square_moment hB]

theorem sourceQuadraticStratonovich_not_martingale (hB : IsSourceFilteredBrownian 1 P F B) :
    ¬ Martingale (sourceQuadraticStratonovich B) F P := by
  intro hM
  have he := hM.setIntegral_eq (i := 0) (j := 1) (by norm_num)
    (@MeasurableSet.univ Ω (F 0))
  simp only [Measure.restrict_univ] at he
  rw [sourceQuadraticStratonovich_mean hB,sourceQuadraticStratonovich_mean hB] at he
  norm_num at he

omit mΩ in
theorem sourceQuadratic_anticipative_identity (t : ℝ≥0) (ω : Ω) :
    2*(sourceQuadraticStratonovich B t ω-(1/2:ℝ)*sourceQuadraticIto B t ω)=
      sourceQuadraticAnticipative B t ω := by
  unfold sourceQuadraticStratonovich sourceQuadraticIto sourceQuadraticAnticipative
  ring

theorem sourceQuadratic_all_mesh_limits (hB : IsSourceFilteredBrownian 1 P F B) (t : ℝ≥0) :
    Tendsto (fun δ : IntervalPartition 0 (t:ℝ) => eLpNorm
      (fun ω => brownianQuadraticPartitionLeft (fun s ω => B s ω 0) δ ω-sourceQuadraticIto B t ω) 2 P)
      (comap intervalPartitionMesh (𝓝 0)) (𝓝 0) ∧
    Tendsto (fun δ : IntervalPartition 0 (t:ℝ) => eLpNorm
      (fun ω => brownianQuadraticPartitionAverage (fun s ω => B s ω 0) δ ω-sourceQuadraticStratonovich B t ω) 2 P)
      (comap intervalPartitionMesh (𝓝 0)) (𝓝 0) ∧
    Tendsto (fun δ : IntervalPartition 0 (t:ℝ) => eLpNorm
      (fun ω => brownianQuadraticPartitionRight (fun s ω => B s ω 0) δ ω-sourceQuadraticAnticipative B t ω) 2 P)
      (comap intervalPartitionMesh (𝓝 0)) (𝓝 0) := by
  have hS := hB.isEnglishSourceBrownian.zeroStart_coordinate_isBrownianReal hB.zero_ae (0:Fin 1)
  have hl := brownianQuadraticPartitionLeft_error_limit (u := 0) (v := (t:ℝ)) hS le_rfl
  have ha := brownianQuadraticPartitionAverage_error_limit (B := fun s ω => B s ω 0) (P := P) (u := 0) (v := (t:ℝ))
  have hr := brownianQuadraticPartitionRight_error_limit (u := 0) (v := (t:ℝ)) hS le_rfl
  constructor
  · apply hl.congr'
    apply Eventually.of_forall
    intro δ
    apply eLpNorm_congr_ae
    filter_upwards [hB.zero_ae] with ω hω
    simp [sourceQuadraticIto,hω]
  constructor
  · apply ha.congr'
    apply Eventually.of_forall
    intro δ
    apply eLpNorm_congr_ae
    filter_upwards [hB.zero_ae] with ω hω
    simp [sourceQuadraticStratonovich,hω]
  · apply hr.congr'
    apply Eventually.of_forall
    intro δ
    apply eLpNorm_congr_ae
    filter_upwards [hB.zero_ae] with ω hω
    simp [sourceQuadraticAnticipative,hω]


theorem sourceQuadratic_all_mesh_inProbability (hB : IsSourceFilteredBrownian 1 P F B) (t : ℝ≥0) :
    TendstoInMeasure P (brownianQuadraticPartitionLeft (fun s ω => B s ω 0) (u := 0) (v := (t:ℝ)))
      (comap intervalPartitionMesh (𝓝 0)) (sourceQuadraticIto B t) ∧
    TendstoInMeasure P (brownianQuadraticPartitionAverage (fun s ω => B s ω 0) (u := 0) (v := (t:ℝ)))
      (comap intervalPartitionMesh (𝓝 0)) (sourceQuadraticStratonovich B t) ∧
    TendstoInMeasure P (brownianQuadraticPartitionRight (fun s ω => B s ω 0) (u := 0) (v := (t:ℝ)))
      (comap intervalPartitionMesh (𝓝 0)) (sourceQuadraticAnticipative B t) := by
  have h := sourceQuadratic_all_mesh_limits hB t
  exact ⟨tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) h.1,
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) h.2.1,
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) h.2.2⟩

theorem sourceQuadratic_zero_time_sums (hB : IsSourceFilteredBrownian 1 P F B) (n : ℕ) :
    ∀ᵐ ω ∂P,
      quadraticStochasticLeftSum (fun _ => B 0 ω 0) n=sourceQuadraticIto B 0 ω ∧
      quadraticStochasticAverageSum (fun _ => B 0 ω 0) n=sourceQuadraticStratonovich B 0 ω ∧
      quadraticStochasticRightSum (fun _ => B 0 ω 0) n=sourceQuadraticAnticipative B 0 ω := by
  filter_upwards [hB.zero_ae] with ω hω
  simp [quadraticStochasticLeftSum,quadraticStochasticAverageSum,quadraticStochasticRightSum,
    sourceQuadraticIto,sourceQuadraticStratonovich,sourceQuadraticAnticipative,hω]

end ProSto.Brownian
