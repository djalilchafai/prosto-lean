import ProSto.Brownian.QuadraticStochasticSumSourceTheorem

/-! French2142–2144 and2187–2189: the integrand B is genuinely random, and
the quadratic Stratonovich example obeys the classical derivative rule for
F(x)=x²/2. General stochastic integration and chain rules remain separate. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

def quadraticSourcePrimitive (x : ℝ) : ℝ := x^2/2

theorem quadraticSourcePrimitive_hasDerivAt (x : ℝ) :
    HasDerivAt quadraticSourcePrimitive x x := by
  change HasDerivAt (fun y : ℝ => y^2/2) x x
  convert ((hasDerivAt_id x).pow 2).div_const 2 using 1 <;> simp

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → Fin 1 → ℝ}

theorem sourceQuadratic_integrand_not_deterministic (hB : IsSourceFilteredBrownian 1 P F B) :
    ¬ ∃ f : ℝ≥0 → ℝ, ∀ t, (fun ω => B t ω 0)=ᵐ[P](fun _ => f t) := by
  rintro ⟨f,hf⟩
  have hv := hB.isEnglishSourceBrownian.zeroStart_hasLaw hB.zero_ae 1
  have hl : HasLaw (fun ω => B 1 ω 0) (gaussianReal 0 1) P :=
    ((measurePreserving_eval (fun _ : Fin 1 => gaussianReal 0 1) (0:Fin 1)).hasLaw).comp hv
  have hvar : Var[(fun ω => B 1 ω 0);P]=1 := by
    rw [hl.variance_eq,variance_id_gaussianReal]
    rfl
  have hc := variance_congr (hf 1)
  rw [hvar] at hc
  have hz : Var[(fun _ : Ω => f 1);P]=0 := by
    rw [variance_eq_sub (memLp_const (f 1))]
    simp
  rw [hz] at hc
  norm_num at hc

omit [IsProbabilityMeasure P] in
theorem sourceQuadraticStratonovich_primitive_identity
    (hB : IsSourceFilteredBrownian 1 P F B) (t : ℝ≥0) :
    sourceQuadraticStratonovich B t =ᵐ[P]
      (fun ω => quadraticSourcePrimitive (B t ω 0)-quadraticSourcePrimitive (B 0 ω 0)) := by
  filter_upwards [hB.zero_ae] with ω hω
  simp [sourceQuadraticStratonovich,quadraticSourcePrimitive,hω]

theorem sourceQuadraticStratonovich_quadratic_chain_rule
    (hB : IsSourceFilteredBrownian 1 P F B) (t : ℝ≥0) :
    TendstoInMeasure P
      (brownianQuadraticPartitionAverage (fun s ω => B s ω 0) (u := 0) (v := (t:ℝ)))
      (comap intervalPartitionMesh (𝓝 0))
      (fun ω => quadraticSourcePrimitive (B t ω 0)-quadraticSourcePrimitive (B 0 ω 0)) :=
  TendstoInMeasure.congr (fun _ => Filter.Eventually.of_forall (fun _ => rfl))
    (sourceQuadraticStratonovich_primitive_identity hB t) (sourceQuadratic_all_mesh_inProbability hB t).2.1

end ProSto.Brownian
