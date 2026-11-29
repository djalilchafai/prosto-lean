import ProSto.Martingales.ContinuousLocalCommonFiniteGrid
import ProSto.Martingales.ContinuousLocalGridCoefficientEventEnergy

/-! Actual finite-grid comparisons on the concrete sorted common grid.
The bad event is defined from the actual coefficients and its measurability
is derived. Its vanishing probability as all meshes shrink is subsequent. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

def continuousLocal_commonGridDifferenceCoefficient {Ω : Type*}
    (M : ℝ≥0 → Ω → ℝ) (a b : ℕ → ℝ≥0) (N L : ℕ) (i : ℕ) (ω : Ω) : ℝ :=
  continuousLocal_variableBlockWeight M (fun j => a (min j N))
      (continuousLocal_commonGridLeftRank a b N L) N i ω-
    continuousLocal_variableBlockWeight M (fun j => b (min j L))
      (continuousLocal_commonGridRightRank a b N L) L i ω

lemma continuousLocal_commonGrid_difference_identity {Ω : Type*}
    (M : ℝ≥0 → Ω → ℝ) (a b : ℕ → ℝ≥0) (N L : ℕ)
    (ha : Monotone a) (hb : Monotone b) (he : a N=b L) (ω : Ω) :
    continuousLocal_gridTransform M a (fun i => M (a i)) N ω-
      continuousLocal_gridTransform M b (fun i => M (b i)) L ω=
    continuousLocal_gridTransform M (continuousLocal_commonFiniteGrid a b N L)
      (continuousLocal_commonGridDifferenceCoefficient M a b N L)
      (continuousLocal_commonGridLeftRank a b N L N) ω := by
  rw [← continuousLocal_commonFiniteGrid_left_transform M a b N L ha ω,
    ← continuousLocal_commonFiniteGrid_right_transform M a b N L hb ω,
    continuousLocal_commonGrid_terminal_rank_eq a b N L he]
  unfold continuousLocal_gridTransform continuousLocal_gridTerm continuousLocal_commonGridDifferenceCoefficient
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

lemma continuousLocal_commonGridDifferenceCoefficient_measurable {Ω : Type*}
    [mΩ : MeasurableSpace Ω] (F : Filtration ℝ≥0 mΩ)
    (M : ℝ≥0 → Ω → ℝ) (hm : StronglyAdapted F M)
    (a b : ℕ → ℝ≥0) (N L : ℕ) :
    ∀ i, StronglyMeasurable[F (continuousLocal_commonFiniteGrid a b N L i)]
      (continuousLocal_commonGridDifferenceCoefficient M a b N L i) := by
  intro i
  exact (continuousLocal_variableBlockWeight_stronglyMeasurable F M hm _ _
    (continuousLocal_commonFiniteGrid_mono a b N L) _
    (continuousLocal_commonFiniteGrid_leftRank a b N L) N i).sub
    (continuousLocal_variableBlockWeight_stronglyMeasurable F M hm _ _
      (continuousLocal_commonFiniteGrid_mono a b N L) _
      (continuousLocal_commonFiniteGrid_rightRank a b N L) L i)

def continuousLocal_commonGridBadCoefficients {Ω : Type*}
    (M : ℝ≥0 → Ω → ℝ) (a b : ℕ → ℝ≥0) (N L : ℕ) (ε : ℝ) : Set Ω :=
  {ω | ∃ i : Fin (continuousLocal_commonGridLeftRank a b N L N),
    ε < |continuousLocal_commonGridDifferenceCoefficient M a b N L i ω| }

 theorem continuousLocal_commonGrid_difference_energy {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M F P)
    (K : ℝ) (hK : 0 ≤ K) (hbM : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ K)
    (a b : ℕ → ℝ≥0) (N L : ℕ) (ha : Monotone a) (hb : Monotone b)
    (he : a N=b L) (ε : ℝ) (hε : 0 ≤ ε) :
    (∫ ω, (continuousLocal_gridTransform M a (fun i => M (a i)) N ω-
      continuousLocal_gridTransform M b (fun i => M (b i)) L ω)^2 ∂P) ≤
      ε^2*K^2+4*K^2*(∫ ω in continuousLocal_commonGridBadCoefficients M a b N L ε,
        continuousLocal_gridQuadraticSum M (continuousLocal_commonFiniteGrid a b N L)
          (continuousLocal_commonGridLeftRank a b N L N) ω ∂P) := by
  let c := continuousLocal_commonFiniteGrid a b N L
  let H := continuousLocal_commonGridDifferenceCoefficient M a b N L
  let D := continuousLocal_commonGridLeftRank a b N L N
  let B := continuousLocal_commonGridBadCoefficients M a b N L ε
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
  have hB : MeasurableSet B := by
    unfold B continuousLocal_commonGridBadCoefficients
    simp only [Set.setOf_exists]
    apply MeasurableSet.iUnion
    intro i
    exact measurableSet_lt measurable_const (((hH i).mono (F.le _)).measurable.abs)
  have hsmall : ∀ᵐ ω ∂P, ω ∉ B → ∀ i<D, |H i ω| ≤ ε := by
    apply Eventually.of_forall
    intro ω hω i hi
    exact le_of_not_gt (fun hg => hω ⟨⟨i,hi⟩,hg⟩)
  have hh := continuousLocal_gridCoefficient_event_energy hM c
    (continuousLocal_commonFiniteGrid_mono a b N L) H hH K (2*K) ε hK (by positivity) hε
    hbM hbound D B hB hsmall
  have hid (ω : Ω) := continuousLocal_commonGrid_difference_identity M a b N L ha hb he ω
  simpa only [hid,show (2*K)^2=4*K^2 by ring] using hh

end
end ProSto.Martingales
