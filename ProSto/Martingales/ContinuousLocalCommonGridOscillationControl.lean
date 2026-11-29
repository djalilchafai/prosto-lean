import ProSto.Martingales.ContinuousLocalCommonGridCells
import ProSto.Martingales.ContinuousLocalCommonGridDifferenceEnergy
import ProSto.Martingales.ContinuousLocalCompactOscillationProbability

/-! A single measurable compact oscillation event controls every actual
finite pair of sufficiently fine grids, simultaneously on the original
AE-continuous paths. No uncountable union of raw path events is used. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

lemma continuousLocal_commonGrid_oscillation_control {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : ℝ≥0 → Ω → ℝ)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (T : ℝ≥0) (ε : ℝ) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, ω ∉ continuousLocal_compactOscillationEvent P M hc T ε n →
      ∀ (a b : ℕ → ℝ≥0) (N L : ℕ), Monotone a → Monotone b → a 0=0 → b 0=0 →
        a N=T → b L=T →
        (∀ j<N, (a (j+1) : ℝ)-(a j : ℝ) ≤ 1/(2 : ℝ)^n) →
        (∀ j<L, (b (j+1) : ℝ)-(b j : ℝ) ≤ 1/(2 : ℝ)^n) →
        ∀ i<continuousLocal_commonGridLeftRank a b N L N,
          |continuousLocal_commonGridDifferenceCoefficient M a b N L i ω| ≤ ε := by
  filter_upwards [continuousLocal_compactOscillationEvent_controls P M hc T ε] with ω hω
  intro n hn a b N L ha hb ha0 hb0 haN hbL hstepa hstepb i hi
  obtain ⟨j,hj,hpi,hip,haj,hci⟩ := continuousLocal_commonGrid_left_cell a b N L i ha0 hi
  obtain ⟨k,hk,hqi,hiq,hbk,hci'⟩ := continuousLocal_commonGrid_right_cell a b N L i hb0
    (haN.trans hbL.symm) hi
  have hajT : a j ≤ T := (ha hj.le).trans_eq haN
  have hbkT : b k ≤ T := (hb hk.le).trans_eq hbL
  let s : Icc (0 : ℝ≥0) T := ⟨a j,⟨bot_le,hajT⟩⟩
  let t : Icc (0 : ℝ≥0) T := ⟨b k,⟨bot_le,hbkT⟩⟩
  have hdist : dist s t ≤ 1/(2 : ℝ)^n := by
    change dist (a j) (b k) ≤ _
    rw [NNReal.dist_eq]
    have h1 : (a j : ℝ) ≤ (continuousLocal_commonFiniteGrid a b N L i : ℝ) := haj
    have h2 : (continuousLocal_commonFiniteGrid a b N L i : ℝ) ≤ (a (j+1) : ℝ) := hci
    have h3 : (b k : ℝ) ≤ (continuousLocal_commonFiniteGrid a b N L i : ℝ) := hbk
    have h4 : (continuousLocal_commonFiniteGrid a b N L i : ℝ) ≤ (b (k+1) : ℝ) := hci'
    exact abs_le.mpr ⟨by linarith [hstepa j hj],by linarith [hstepb k hk]⟩
  have hp := continuousLocal_variableBlockWeight_eq M (fun j => a (min j N)) _
    (continuousLocal_commonGridLeftRank_mono a b N L ha) N i j hj ⟨hpi,hip⟩ ω
  have hq := continuousLocal_variableBlockWeight_eq M (fun j => b (min j L)) _
    (continuousLocal_commonGridRightRank_mono a b N L hb) L i k hk ⟨hqi,hiq⟩ ω
  simp only [min_eq_left hj.le] at hp
  simp only [min_eq_left hk.le] at hq
  unfold continuousLocal_commonGridDifferenceCoefficient
  rw [hp,hq]
  exact hω n hn s t hdist

end
end ProSto.Martingales
