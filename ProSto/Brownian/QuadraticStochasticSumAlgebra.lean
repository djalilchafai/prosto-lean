import ProSto.Brownian.BmvarSourceMeshLimit

/-! French2124–2192 / English2081–2150: actual left, averaged and right
quadratic stochastic sums. The initial square is retained until zero start
is justified. These algebraic identities do not assume a stochastic limit. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

def quadraticStochasticLeftSum (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, x i*(x (i+1)-x i)

def quadraticStochasticAverageSum (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, ((x (i+1)+x i)/2)*(x (i+1)-x i)

def quadraticStochasticRightSum (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, x (i+1)*(x (i+1)-x i)

theorem quadraticStochasticLeftSum_identity (x : ℕ → ℝ) (n : ℕ) :
    quadraticStochasticLeftSum x n =
      ((x n)^2-(x 0)^2-(∑ i ∈ Finset.range n, |x (i+1)-x i|^2))/2 := by
  have h : ∀ n, 2*quadraticStochasticLeftSum x n+
      (∑ i ∈ Finset.range n, |x (i+1)-x i|^2)=(x n)^2-(x 0)^2 := by
    intro n
    induction n with
    | zero => simp [quadraticStochasticLeftSum]
    | succ n ih =>
      simp only [quadraticStochasticLeftSum,Finset.sum_range_succ] at ih ⊢
      rw [sq_abs]
      nlinarith
  linarith [h n]

theorem quadraticStochasticAverageSum_identity (x : ℕ → ℝ) (n : ℕ) :
    quadraticStochasticAverageSum x n = ((x n)^2-(x 0)^2)/2 := by
  induction n with
  | zero => simp [quadraticStochasticAverageSum]
  | succ n ih =>
    simp only [quadraticStochasticAverageSum,Finset.sum_range_succ] at ih ⊢
    rw [ih]
    ring

theorem quadraticStochasticRightSum_identity (x : ℕ → ℝ) (n : ℕ) :
    quadraticStochasticRightSum x n =
      ((x n)^2-(x 0)^2+(∑ i ∈ Finset.range n, |x (i+1)-x i|^2))/2 := by
  have h : quadraticStochasticRightSum x n=quadraticStochasticLeftSum x n+
      (∑ i ∈ Finset.range n, |x (i+1)-x i|^2) := by
    unfold quadraticStochasticRightSum quadraticStochasticLeftSum
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [sq_abs]
    ring
  rw [h,quadraticStochasticLeftSum_identity]
  ring

def brownianQuadraticPartitionLeft {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    {u v : ℝ} (δ : IntervalPartition u v) (ω : Ω) : ℝ :=
  quadraticStochasticLeftSum (fun i => B (δ.point i).toNNReal ω) δ.numSteps

def brownianQuadraticPartitionAverage {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    {u v : ℝ} (δ : IntervalPartition u v) (ω : Ω) : ℝ :=
  quadraticStochasticAverageSum (fun i => B (δ.point i).toNNReal ω) δ.numSteps

def brownianQuadraticPartitionRight {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    {u v : ℝ} (δ : IntervalPartition u v) (ω : Ω) : ℝ :=
  quadraticStochasticRightSum (fun i => B (δ.point i).toNNReal ω) δ.numSteps

theorem brownianQuadraticPartitionLeft_identity {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    {u v : ℝ} (δ : IntervalPartition u v) (ω : Ω) :
    brownianQuadraticPartitionLeft B δ ω =
      ((B v.toNNReal ω)^2-(B u.toNNReal ω)^2-
        brownianPartitionQuadraticVariation (fun t => B t.toNNReal) δ ω)/2 := by
  simpa only [brownianQuadraticPartitionLeft,δ.point_last,δ.point_zero,
    brownianPartitionQuadraticVariation] using
      quadraticStochasticLeftSum_identity (fun i => B (δ.point i).toNNReal ω) δ.numSteps

theorem brownianQuadraticPartitionAverage_identity {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    {u v : ℝ} (δ : IntervalPartition u v) (ω : Ω) :
    brownianQuadraticPartitionAverage B δ ω =
      ((B v.toNNReal ω)^2-(B u.toNNReal ω)^2)/2 := by
  simpa only [brownianQuadraticPartitionAverage,δ.point_last,δ.point_zero] using
    quadraticStochasticAverageSum_identity (fun i => B (δ.point i).toNNReal ω) δ.numSteps

theorem brownianQuadraticPartitionRight_identity {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    {u v : ℝ} (δ : IntervalPartition u v) (ω : Ω) :
    brownianQuadraticPartitionRight B δ ω =
      ((B v.toNNReal ω)^2-(B u.toNNReal ω)^2+
        brownianPartitionQuadraticVariation (fun t => B t.toNNReal) δ ω)/2 := by
  simpa only [brownianQuadraticPartitionRight,δ.point_last,δ.point_zero,
    brownianPartitionQuadraticVariation] using
      quadraticStochasticRightSum_identity (fun i => B (δ.point i).toNNReal ω) δ.numSteps

end ProSto.Brownian
