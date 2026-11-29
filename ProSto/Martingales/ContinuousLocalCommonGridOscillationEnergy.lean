import ProSto.Martingales.ContinuousLocalCommonGridOscillationControl

/-! Actual arbitrary-grid L2 comparison using the derived measurable
compact oscillation event. The event probability tends to zero by the
preceding primitive-input theorem, not by a caller-supplied contract. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

 theorem continuousLocal_commonGrid_oscillation_energy {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M F P)
    (K : ℝ) (hK : 0 ≤ K) (hbM : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ K)
    (a b : ℕ → ℝ≥0) (N L : ℕ) (ha : Monotone a) (hb : Monotone b)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (T : ℝ≥0) (ha0 : a 0=0) (hb0 : b 0=0) (haN : a N=T) (hbL : b L=T)
    (n : ℕ) (hstepa : ∀ j<N, (a (j+1) : ℝ)-(a j : ℝ) ≤ 1/(2 : ℝ)^n)
    (hstepb : ∀ j<L, (b (j+1) : ℝ)-(b j : ℝ) ≤ 1/(2 : ℝ)^n)
    (ε : ℝ) (hε : 0 ≤ ε) :
    (∫ ω, (continuousLocal_gridTransform M a (fun i => M (a i)) N ω-
      continuousLocal_gridTransform M b (fun i => M (b i)) L ω)^2 ∂P) ≤
      ε^2*K^2+4*K^2*(∫ ω in continuousLocal_compactOscillationEvent P M hc T ε n,
        continuousLocal_gridQuadraticSum M (continuousLocal_commonFiniteGrid a b N L)
          (continuousLocal_commonGridLeftRank a b N L N) ω ∂P) := by
  let c := continuousLocal_commonFiniteGrid a b N L
  let H := continuousLocal_commonGridDifferenceCoefficient M a b N L
  let D := continuousLocal_commonGridLeftRank a b N L N
  let B := continuousLocal_compactOscillationEvent P M hc T ε n
  have hH := continuousLocal_commonGridDifferenceCoefficient_measurable F M hM.stronglyAdapted a b N L
  have hbound : ∀ᵐ ω ∂P, ∀ i, |H i ω| ≤ 2*K := by
    filter_upwards [hbM] with ω hω
    intro i
    exact (abs_sub_le _ (0 : ℝ) _).trans (by
      simp only [sub_zero,zero_sub,abs_neg]
      have hp := continuousLocal_variableBlockWeight_bound M (fun j => a (min j N)) _
        (continuousLocal_commonGridLeftRank_mono a b N L ha) N i ω K hK hω
      have hq := continuousLocal_variableBlockWeight_bound M (fun j => b (min j L)) _
        (continuousLocal_commonGridRightRank_mono a b N L hb) L i ω K hK hω
      linarith)
  have hB : MeasurableSet B := continuousLocal_compactOscillationEvent_measurable P M
    (fun t => ((hM.stronglyMeasurable t).mono (F.le t)).measurable) hc T ε n
  have hsmall : ∀ᵐ ω ∂P, ω ∉ B → ∀ i<D, |H i ω| ≤ ε :=
    (continuousLocal_commonGrid_oscillation_control P M hc T ε).mono
      (fun ω hω hn i hi => hω n hn a b N L ha hb ha0 hb0 haN hbL hstepa hstepb i hi)
  have hh := continuousLocal_gridCoefficient_event_energy hM c
    (continuousLocal_commonFiniteGrid_mono a b N L) H hH K (2*K) ε hK (by positivity) hε
    hbM hbound D B hB hsmall
  have hid (ω : Ω) := continuousLocal_commonGrid_difference_identity M a b N L ha hb (haN.trans hbL.symm) ω
  simpa only [hid,show (2*K)^2=4*K^2 by ring] using hh


end
end ProSto.Martingales
