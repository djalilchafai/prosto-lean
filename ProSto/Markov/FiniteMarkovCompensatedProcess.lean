import ProSto.Markov.FiniteMarkovBoundedTests

/-! The source's actual compensated Poisson process is a square-integrable
martingale, and its actual centered increments are uniformly bounded. -/
open MeasureTheory ProbabilityTheory Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E Ω : Type*} [Fintype E] [DecidableEq E]
  [MeasurableSpace E] [MeasurableSingletonClass E] [MeasurableSpace Ω]

def finiteMarkovCompensated (S : SourceMarkovProcess Ω E) (K : E → E → ℝ) (g : E → ℝ) : ℕ → Ω → ℝ :=
  markovGeneratorCompensated (fun n ω => S.trajectory ω n) g (finiteMarkovOperator K g)

theorem finiteMarkovCompensated_martingale (S : SourceMarkovProcess Ω E)
    (K : E → E → ℝ) (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (htransition : S.transition=realKernelENN K) (g : E → ℝ) :
    Martingale (finiteMarkovCompensated S K g) (sourceMarkovProcessFiltration S) S.measure := by
  letI := S.probability
  have hf (n : ℕ) : Integrable g (sourceMarkovMarginalLaw S n) := by
    rw [sourceMarkovMarginalLaw_eq_actual]
    exact finiteMarkov_test_integrable _ g
  have hh := (markovGenerator_full_source_theorem S g hf).1
  rw [finiteMarkov_transitionAverage_eq_operator S K hK hrow htransition g] at hh
  exact hh

theorem finiteMarkovCompensated_memLp (S : SourceMarkovProcess Ω E)
    (K : E → E → ℝ) (g : E → ℝ) (n : ℕ) : MemLp (finiteMarkovCompensated S K g n) 2 S.measure := by
  change MemLp (fun ω => g (S.trajectory ω n)-g (S.trajectory ω 0)-
    ∑ k ∈ Finset.range n,markovGenerator g (finiteMarkovOperator K g) (S.trajectory ω k)) 2 S.measure
  exact ((finiteMarkov_coordinate_memLp S g n 2).sub (finiteMarkov_coordinate_memLp S g 0 2)).sub
    (memLp_finsetSum _ (fun k _ => finiteMarkov_coordinate_memLp S (markovGenerator g (finiteMarkovOperator K g)) k 2))

theorem finiteMarkovCompensated_zero (S : SourceMarkovProcess Ω E) (K : E → E → ℝ) (g : E → ℝ) :
    finiteMarkovCompensated S K g 0=0 := by ext ω; simp [finiteMarkovCompensated,markovGeneratorCompensated]

theorem finiteMarkovCompensated_increment (S : SourceMarkovProcess Ω E) (K : E → E → ℝ)
    (g : E → ℝ) (k : ℕ) (ω : Ω) :
    finiteMarkovCompensated S K g (k+1) ω-finiteMarkovCompensated S K g k ω=
      g (S.trajectory ω (k+1))-finiteMarkovOperator K g (S.trajectory ω k) := by
  simp only [finiteMarkovCompensated,markovGeneratorCompensated,Finset.sum_range_succ,markovGenerator,Pi.sub_apply]
  ring

theorem finiteMarkovCompensated_increment_bound (S : SourceMarkovProcess Ω E) (K : E → E → ℝ)
    (g : E → ℝ) : ∃ B : ℝ,0≤B ∧ ∀ k ω,
      |finiteMarkovCompensated S K g (k+1) ω-finiteMarkovCompensated S K g k ω|≤B := by
  obtain ⟨C,hC,hg⟩ := finiteMarkov_test_bound g
  obtain ⟨D,hD,hP⟩ := finiteMarkov_test_bound (finiteMarkovOperator K g)
  refine ⟨C+D,add_nonneg hC hD,fun k ω => ?_⟩
  rw [finiteMarkovCompensated_increment]
  exact (abs_sub _ _).trans (add_le_add (hg _) (hP _))

end ProSto.Markov
