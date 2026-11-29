import ProSto.Gaussian.HeatC0CoreClosureEquality

/-! Full C₀ heat-semigroup and closed-generator framework, extending the
accepted classical pointwise clause. The domain uses convergence in the
supremum norm, and the full graph is the closure of the half-Laplacian on
C_c∞. No boundedness of the generator or operator-norm time derivative is
asserted. Positive dimension remains explicit only for the old dispersion clause. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ZeroAtInfty ContDiff
noncomputable section
namespace ProSto.Gaussian

theorem heatC0Generator_graph_membership {n : ℕ} (f : heatC0GeneratorDomain n)
    (g : HeatC0Space n) :
    (f.1,g) ∈ heatC0GeneratorGraph n ↔ heatC0Generator n f = g := by
  constructor
  · intro hg
    exact heatC0Generator_value_unique (heatC0Generator_spec n f) hg
  · intro hg
    rw [← hg]
    exact heatC0Generator_spec n f

structure SourceHeatC0GeneratorConclusions (n : ℕ) : Prop where
  actual_action : ∀ t : ℝ≥0, ∀ f : HeatC0Space n, ∀ x,
    heatC0Operator n t f x = sourceHeatTestAction n t f x
  positive : ∀ t : ℝ≥0, ∀ f : HeatC0Space n, (∀ x, 0 ≤ f x) →
    ∀ x, 0 ≤ heatC0Operator n t f x
  contraction : ∀ t : ℝ≥0, ‖heatC0Operator n t‖ ≤ 1
  initial : heatC0Operator n 0 = ContinuousLinearMap.id ℝ _
  semigroup : ∀ s t : ℝ≥0, heatC0Operator n (s+t) =
    (heatC0Operator n s).comp (heatC0Operator n t)
  strong_continuity : ∀ f : HeatC0Space n, Continuous (fun t : ℝ≥0 => heatC0Operator n t f)
  domain : ∀ f : HeatC0Space n, f ∈ heatC0GeneratorDomain n ↔
    ∃ g, Tendsto (fun t : ℝ≥0 => (t:ℝ)⁻¹ • (heatC0Operator n t f-f))
      (𝓝[>] 0) (𝓝 g)
  generator : ∀ f : heatC0GeneratorDomain n,
    HeatC0GeneratorHasValue f.1 (heatC0Generator n f)
  closed : IsClosed (heatC0GeneratorGraph n : Set (HeatC0Space n × HeatC0Space n))
  dense_domain : Dense (heatC0GeneratorDomain n : Set (HeatC0Space n))
  classical_core : ∀ (f : HeatC0Space n) (hf : SourceHeatTestCore n (fun x => f x)),
      HeatC0GeneratorHasValue f (heatC0ClassicalHalfLaplacian hf)
  closure_classical : (heatC0GeneratorGraph n : Set (HeatC0Space n × HeatC0Space n)) =
    closure (heatC0ClassicalCoreGraph n)

/-- Actual positive contraction C₀ semigroup with full closed infinitesimal
generator equal to the closure of the classical half-Laplacian on C_c∞. -/
theorem chaleur_C0_generator_source_theorem (n : ℕ) : SourceHeatC0GeneratorConclusions n := by
  exact {
    actual_action := fun t f x => heatC0Action_apply t f x
    positive := fun t f hf x => heatC0Operator_positive t f hf x
    contraction := heatC0Operator_contracts n
    initial := heatC0Operator_zero n
    semigroup := heatC0Operator_semigroup n
    strong_continuity := heatC0Operator_strongContinuous n
    domain := heatC0Generator_mem_domain
    generator := heatC0Generator_spec n
    closed := heatC0GeneratorGraph_isClosed n
    dense_domain := heatC0GeneratorDomain_dense n
    classical_core := fun f hf => heatC0Generator_classical_core hf
    closure_classical := heatC0GeneratorGraph_eq_closure_classical n }

/-- Combined positive-dimensional source heat theorem, including its classical
pointwise and full C₀ closed-operator generator interpretations. -/
theorem chaleur_positive_dimension_with_C0_generator_source_theorem (n : ℕ) (hn : 0 < n) :
    SourceHeatConclusions n ∧ SourceHeatClassicalGeneratorConclusions n ∧
      SourceHeatC0GeneratorConclusions n :=
  ⟨chaleur_positive_dimension_source_theorem n hn,chaleur_classical_generator_source_theorem n,
    chaleur_C0_generator_source_theorem n⟩

end ProSto.Gaussian
