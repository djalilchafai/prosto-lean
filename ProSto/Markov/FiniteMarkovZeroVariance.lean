import ProSto.Markov.FiniteMarkovBracketStrongLaw

/-! Zero source variance does not force the Poisson solution to be constant
(e.g. a deterministic periodic chain). It forces the actual compensated
martingale increments to vanish; the remaining Poisson term stays bounded. -/
open MeasureTheory ProbabilityTheory Classical Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {E Ω : Type*} [Fintype E] [DecidableEq E]
  [MeasurableSpace E] [MeasurableSingletonClass E] [MeasurableSpace Ω]

theorem finiteMarkov_zeroVariance_step (S : SourceMarkovProcess Ω E)
    (K : E → E → ℝ) (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (htransition : S.transition=realKernelENN K) (hirr : RealKernelIrreducible K)
    (μ : Measure E) (hμ : IsProbabilityMeasure μ)
    (hInv : InvariantENNWeight (realKernelENN K) (fun x => μ {x})) (g : E → ℝ)
    (hv : finiteMarkovPoissonVariance K μ g=0) : ∀ x,finiteMarkovStepVariance K g x=0 := by
  letI := hμ
  have hi := finiteMarkov_actual_irreducible S K hK hrow htransition hirr
  have hiK : ∀ x y,∃ n,0<n ∧ 0<countableKernelPower (realKernelENN K) n x y := by
    simpa only [htransition] using hi
  have hmass (x : E) : 0<(μ {x}).toReal := by
    have hp := invariantENNWeight_pos_of_irreducible _ _ hInv
      (probabilityENNWeight_finite_nonzero _ (probabilityMeasure_atom_sum μ hμ)).2 hiK x
    exact ENNReal.toReal_pos hp.ne' (measure_ne_top μ {x})
  intro x
  have hn (y : E) : 0≤finiteMarkovStepVariance K g y*(μ {y}).toReal :=
    mul_nonneg (finiteMarkovStepVariance_nonneg K hK hrow g y) ENNReal.toReal_nonneg
  have ht : finiteMarkovStepVariance K g x*(μ {x}).toReal=0 := by
    apply le_antisymm _ (hn x)
    change (∑ y,finiteMarkovStepVariance K g y*(μ {y}).toReal)=0 at hv
    rw [← hv]
    exact Finset.single_le_sum (fun y _ => hn y) (Finset.mem_univ x)
  exact (mul_eq_zero.mp ht).resolve_right (hmass x).ne'

theorem finiteMarkov_zeroVariance_martingale (S : SourceMarkovProcess Ω E)
    (K : E → E → ℝ) (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (htransition : S.transition=realKernelENN K) (hirr : RealKernelIrreducible K)
    (μ : Measure E) (hμ : IsProbabilityMeasure μ)
    (hInv : InvariantENNWeight (realKernelENN K) (fun x => μ {x})) (g : E → ℝ)
    (hv : finiteMarkovPoissonVariance K μ g=0) :
    ∀ᵐ ω ∂S.measure,∀ n,finiteMarkovCompensated S K g n ω=0 := by
  letI := S.probability
  let M := finiteMarkovCompensated S K g
  let ℱ := sourceMarkovProcessFiltration S
  have hstep := finiteMarkov_zeroVariance_step S K hK hrow htransition hirr μ hμ hInv g hv
  have hinc (k : ℕ) : (fun ω => M (k+1) ω-M k ω)=ᵐ[S.measure] (0 : Ω → ℝ) := by
    have hb : ProSto.Martingales.obliqueBracketIncrement ℱ S.measure M k=ᵐ[S.measure] (0 : Ω → ℝ) := by
      filter_upwards [finiteMarkov_bracket_increment S K hK hrow htransition g k] with ω hω
      exact hω.trans (hstep (S.trajectory ω k))
    have hi : Integrable (fun ω => (M (k+1) ω-M k ω)^2) S.measure :=
      ((finiteMarkovCompensated_memLp S K g (k+1)).sub (finiteMarkovCompensated_memLp S K g k)).integrable_sq
    have hz : (∫ ω,(M (k+1) ω-M k ω)^2 ∂S.measure)=0 := by
      calc
        _ = ∫ ω,ProSto.Martingales.obliqueBracketIncrement ℱ S.measure M k ω ∂S.measure :=
          (integral_condExp (ℱ.le k)).symm
        _ = 0 := by rw [integral_congr_ae hb]; simp
    have hae := (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall (fun ω => sq_nonneg (M (k+1) ω-M k ω))) hi).mp hz
    filter_upwards [hae] with ω hω
    exact sq_eq_zero_iff.mp hω
  filter_upwards [ae_all_iff.mpr hinc] with ω hω
  intro n
  induction n with
  | zero => exact congrFun (finiteMarkovCompensated_zero S K g) ω
  | succ n ih =>
    have hh := hω n
    change M (n+1) ω-M n ω=0 at hh
    change M n ω=0 at ih
    change M (n+1) ω=0
    linarith

end ProSto.Markov
