import ProSto.Markov.SourceDirectedPageRank

/-! PageRank with a restart row for dangling pages decoupled from the jump law.

Source: `ch-markov.tex`, v2 lines 2956–2963 (corrected source v2), example "PageRank et
GoogleBots": the PageRank is the unique invariant law of the kernel `α Q + (1-α) 1 r`, where
`Q` is the simple walk on the links *with a restart row for the pages without out-link*,
`0 < α < 1` and `r` has full support. In v2 the restart row `ρ` of `Q` is arbitrary; the
earlier endpoint `pageRank_stationary_walk` fixed it to the jump law `r`. Here `ρ` and `r`
are independent. We reuse `directedLinkRow out ρ` (the simple link walk with restart row `ρ`)
from `ProSto.Markov.SourceDirectedPageRank`. -/
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The PageRank kernel `follow • Q_ρ + jump • 1 r`, where `Q_ρ = directedLinkRow out ρ`
is the simple walk on the links with restart row `ρ` on dangling pages and `r` is the jump law. -/
def surferKernelDecoupled (out : E → Finset E) (ρ r : PMF E) (follow jump : ℝ≥0∞) (x y : E) :
    ℝ≥0∞ := follow * directedLinkRow out ρ x y + jump * r y

omit [Fintype E] [DecidableEq E] in
/-- The original `surferKernel` is the special case `ρ = r`. -/
theorem surferKernel_eq_decoupled (out : E → Finset E) (r : PMF E) (follow jump : ℝ≥0∞) :
    surferKernel out r follow jump = surferKernelDecoupled out r r follow jump := rfl

variable [MeasurableSpace E] [MeasurableSingletonClass E]

/-- Corrected source v2, `ch-markov.tex` l. 2956–2963. For an arbitrary restart row `ρ` on
pages without out-link and an arbitrary full-support jump law `r`, with `follow + jump = 1` and
`0 < jump`, the kernel `K = follow • Q_ρ + jump • 1 r` is stochastic, has a unique invariant
probability `π` (the PageRank), `π` satisfies the recursive balance
`π y = follow * ∑ₓ Q_ρ(x,y) π x + jump * r y`, and the empirical occupation frequencies of any
Markov chain with kernel `K` (the GoogleBots) converge a.s. to `π`. -/
theorem pageRank_stationary_walk_decoupled (out : E → Finset E) (ρ r : PMF E)
    (full : ∀ y, 0 < r y) (follow jump : ℝ≥0∞) (weights : follow + jump = 1)
    (positive : 0 < jump) (x₀ : E) :
    let K := surferKernelDecoupled out ρ r follow jump
    (∀ x, ∑' y, K x y = 1) ∧
    (∃! π : E → ℝ≥0∞, InvariantENNWeight K π ∧ (∑' x, π x) = 1) ∧
    ∀ (π : E → ℝ≥0∞), InvariantENNWeight K π → (∑' x, π x) = 1 →
      (∀ y, π y = follow * (∑' x, directedLinkRow out ρ x y * π x) + jump * r y) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (S : SourceMarkovProcess Ω E), S.transition = K →
        ∀ᵐ ω ∂S.measure, ∀ y, Tendsto (fun n : ℕ =>
          (∑ k ∈ Finset.range n, if S.trajectory ω k = y then (1:ℝ) else 0) / n) atTop
            (𝓝 (π y).toReal) := by
  intro K
  have rows (x : E) : ∑' y, K x y = 1 := by
    simp only [K, surferKernelDecoupled, ENNReal.tsum_add, ENNReal.tsum_mul_left, PMF.tsum_coe,
      mul_one, weights]
  have ir (x y : E) : sourceKernelLeads K x y := by
    refine ⟨1, by decide, ?_⟩
    rw [countableKernelPower_one]
    exact (pos_iff_ne_zero.mpr (mul_ne_zero positive.ne' (full y).ne')).trans_le le_add_self
  refine ⟨rows, (finite_irreducible_positiveRecurrent K rows ir x₀).2.2, ?_⟩
  intro π inv norm
  constructor
  · intro y
    rw [← inv y]
    change (∑' x, (follow * directedLinkRow out ρ x y + jump * r y) * π x) = _
    simp only [add_mul, mul_assoc, ENNReal.tsum_add, ENNReal.tsum_mul_left, norm, mul_one]
  · intro Ω mΩ S sK
    let p : PMF E := ⟨π, ENNReal.summable.hasSum_iff.mpr norm⟩
    have atoms (y : E) : p.toMeasure {y} = π y :=
      p.toMeasure_apply_singleton y (measurableSet_singleton y)
    have h := empirical_histogram_invariant_mass S (sK ▸ ir) p.toMeasure
      (by simpa only [atoms, sK] using inv)
    filter_upwards [h] with ω hω
    simpa only [atoms] using hω.1

end ProSto.Markov
