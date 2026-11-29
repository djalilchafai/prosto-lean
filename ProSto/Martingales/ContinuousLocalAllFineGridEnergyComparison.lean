import ProSto.Martingales.ContinuousLocalCompactRareGridEnergy
import ProSto.Martingales.ContinuousLocalCommonGridOscillationEnergy

/-! Uniform L2 energy comparison of every pair of sufficiently fine finite
physical grids. The small-mesh cutoff, oscillation probabilities and rare
quadratic energies are all derived from primitive bounded continuous
martingale inputs. This is not yet the all-mesh source-QV identification. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

 theorem continuousLocal_allFineGrid_energy_comparison {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M F P)
    (K : ℝ) (hK : 0 ≤ K) (hbM : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ K)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (T : ℝ≥0) (η : ℝ) (hη : 0<η) :
    ∃ δ : ℝ, 0<δ ∧ ∀ (a b : ℕ → ℝ≥0) (N L : ℕ),
      Monotone a → Monotone b → a 0=0 → b 0=0 → a N=T → b L=T →
      (∀ j<N, (a (j+1) : ℝ)-(a j : ℝ) ≤ δ) →
      (∀ j<L, (b (j+1) : ℝ)-(b j : ℝ) ≤ δ) →
      (∫ ω, (continuousLocal_gridTransform M a (fun i => M (a i)) N ω-
        continuousLocal_gridTransform M b (fun i => M (b i)) L ω)^2 ∂P) < η := by
  let ε : ℝ := min 1 (η/(8*(K^2+1)))
  have hε : 0<ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεbound : ε*(8*(K^2+1)) ≤ η :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < 8*(K^2+1))).1 (min_le_right _ _)
  have hsquare : ε^2 ≤ ε := by nlinarith
  have hsmall : ε^2*K^2+4*K^2*ε < η := by
    have hh := mul_le_mul_of_nonneg_right hsquare (sq_nonneg K)
    have hp : 0 ≤ ε*K^2 := mul_nonneg hε.le (sq_nonneg K)
    nlinarith
  let I := (ℕ → ℝ≥0) × (ℕ → ℝ≥0) × ℕ × ℕ
  let c (q : I) := continuousLocal_commonFiniteGrid q.1 q.2.1 q.2.2.1 q.2.2.2
  let D (q : I) := continuousLocal_commonGridLeftRank q.1 q.2.1 q.2.2.1 q.2.2.2 q.2.2.1
  have hcgrid (q : I) : Monotone (c q) := continuousLocal_commonFiniteGrid_mono _ _ _ _
  obtain ⟨n,hn⟩ := (continuousLocal_compact_rare_grid_energy hM K hK hbM hc T c hcgrid D ε ε hε hε).exists
  refine ⟨1/(2 : ℝ)^n,by positivity,?_⟩
  intro a b N L ha hb ha0 hb0 haN hbL hstepa hstepb
  have hd := continuousLocal_commonGrid_oscillation_energy hM K hK hbM a b N L ha hb hc T
    ha0 hb0 haN hbL n hstepa hstepb ε hε.le
  have hr := mul_le_mul_of_nonneg_left (hn (a,b,N,L)) (by positivity : (0 : ℝ) ≤ 4*K^2)
  change 4*K^2*(∫ ω in continuousLocal_compactOscillationEvent P M hc T ε n,
    continuousLocal_gridQuadraticSum M (continuousLocal_commonFiniteGrid a b N L)
      (continuousLocal_commonGridLeftRank a b N L N) ω ∂P) ≤ 4*K^2*ε at hr
  linarith

end
end ProSto.Martingales
