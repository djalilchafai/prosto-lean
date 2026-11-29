import ProSto.Markov.KolmogorovSourceKernelBridge

/-!
# The source Kolmogorov criterion and proportionality for genuine weights

Source: ch-markov.tex, Kolmogorov's reversibility characterization. Source
irreducibility means one communicating class, hence includes a state; the
positive-power clause is the chapter's equivalent path formulation.
Singleton masses of a source measure are finite and the measure is nonzero.
-/
open Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [DecidableEq E]

def SourceCycleIrreducible (K : E → E → ℝ≥0∞) : Prop :=
  Nonempty E ∧ ∀ x y, ∃ n : ℕ, 0 < n ∧ 0 < countableKernelPower K n x y

def SourceReversibleWeight (K : E → E → ℝ≥0∞) (μ : E → ℝ≥0∞) : Prop :=
  (∀ x, μ x ≠ ⊤) ∧ (∃ x, 0 < μ x) ∧ SourceDetailedBalance μ K

theorem sourceReversibleWeight_pos (K : E → E → ℝ≥0∞)
    (hrow : ∀ x, ∑' y, K x y = 1) (hirr : SourceCycleIrreducible K)
    (μ : E → ℝ≥0∞) (hμ : SourceReversibleWeight K μ) : ∀ x, 0 < μ x :=
  invariantENNWeight_pos_of_irreducible K μ
    (source_reversible_implies_invariant μ K hrow hμ.2.2) hμ.2.1 hirr.2

theorem sourceKernelCycles_of_reversibleWeight (K : E → E → ℝ≥0∞)
    (hrow : ∀ x, ∑' y, K x y = 1) (hirr : SourceCycleIrreducible K)
    (μ : E → ℝ≥0∞) (hμ : SourceReversibleWeight K μ) : SourceKernelCycleIdentity K := by
  intro n a ha
  have hh := sourceDetailedBalance_chain_product μ K hμ.2.2 n a
  rw [ha] at hh
  exact (ENNReal.mul_right_inj (sourceReversibleWeight_pos K hrow hirr μ hμ (a 0)).ne'
    (hμ.1 (a 0))).mp hh

/-- Construct a full-support finite-at-each-point reversible weight from the
original stochastic rows, symmetric support, irreducibility and cycle law. -/
theorem sourceReversibleWeight_of_kernelCycles (K : E → E → ℝ≥0∞)
    (hrow : ∀ x, ∑' y, K x y = 1) (hirr : SourceCycleIrreducible K)
    (hsym : ∀ x y, 0 < K x y ↔ 0 < K y x) (hc : SourceKernelCycleIdentity K) :
    ∃ μ, SourceReversibleWeight K μ := by
  let R := sourceCycleRealKernel K
  have hr : ∀ x y, 0 ≤ R x y := fun _ _ => ENNReal.toReal_nonneg
  have hs : ∀ x y, 0 < R x y ↔ 0 < R y x := sourceCycleRealKernel_symmetricSupport K hrow hsym
  have hp : ∀ x y, Nonempty (SourceCyclePath R x y) := by
    intro x y
    obtain ⟨n, _, hn⟩ := hirr.2 x y
    exact sourceCyclePath_of_power_positive K hrow n x y hn
  let o : E := Classical.choice hirr.1
  let m := sourceCyclePotential hp o
  have hm : ∀ x, 0 < m x := sourceCyclePotential_pos hs hp o
  have hdb : ∀ x y, m x * R x y = m y * R y x :=
    sourceCyclePotential_detailedBalance hr hs (sourcePositiveCycleIdentity_of_kernelCycles K hc) hp o
  have hKR (x y : E) : ENNReal.ofReal (R x y) = K x y :=
    ENNReal.ofReal_toReal (sourceCycleKernel_entry_finite K hrow x y)
  refine ⟨fun x => ENNReal.ofReal (m x), (fun _ => ENNReal.ofReal_ne_top),
    ⟨o, ENNReal.ofReal_pos.mpr (hm o)⟩, ?_⟩
  intro x y
  have hh := congrArg ENNReal.ofReal (hdb x y)
  simpa only [ENNReal.ofReal_mul (hm x).le, ENNReal.ofReal_mul (hm y).le, hKR] using hh

/-- Every admissible reversible weight is proportional to every other one;
no finite total-mass or invariant probability premise is added. -/
theorem sourceReversibleWeights_proportional (K : E → E → ℝ≥0∞)
    (hrow : ∀ x, ∑' y, K x y = 1) (hirr : SourceCycleIrreducible K)
    (hsym : ∀ x y, 0 < K x y ↔ 0 < K y x)
    (μ ν : E → ℝ≥0∞) (hμ : SourceReversibleWeight K μ) (hν : SourceReversibleWeight K ν) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ⊤ ∧ ∀ x, μ x = c * ν x := by
  let R := sourceCycleRealKernel K
  have hs : ∀ x y, 0 < R x y ↔ 0 < R y x := sourceCycleRealKernel_symmetricSupport K hrow hsym
  have hp : ∀ x y, Nonempty (SourceCyclePath R x y) := by
    intro x y
    obtain ⟨n, _, hn⟩ := hirr.2 x y
    exact sourceCyclePath_of_power_positive K hrow n x y hn
  let o : E := Classical.choice hirr.1
  have hmp (x : E) : 0 < (μ x).toReal :=
    ENNReal.toReal_pos (sourceReversibleWeight_pos K hrow hirr μ hμ x).ne' (hμ.1 x)
  have hnp (x : E) : 0 < (ν x).toReal :=
    ENNReal.toReal_pos (sourceReversibleWeight_pos K hrow hirr ν hν x).ne' (hν.1 x)
  have hmd : ∀ x y, (μ x).toReal * R x y = (μ y).toReal * R y x := by
    intro x y
    simpa only [ENNReal.toReal_mul, R, sourceCycleRealKernel] using congrArg ENNReal.toReal (hμ.2.2 x y)
  have hnd : ∀ x y, (ν x).toReal * R x y = (ν y).toReal * R y x := by
    intro x y
    simpa only [ENNReal.toReal_mul, R, sourceCycleRealKernel] using congrArg ENNReal.toReal (hν.2.2 x y)
  have hm := sourceRealDetailedBalance_proportional hs hp o (fun x => (μ x).toReal) hmd
  have hn := sourceRealDetailedBalance_proportional hs hp o (fun x => (ν x).toReal) hnd
  let c : ℝ := (μ o).toReal / (ν o).toReal
  have hc : 0 < c := div_pos (hmp o) (hnp o)
  refine ⟨ENNReal.ofReal c, ENNReal.ofReal_pos.mpr hc, ENNReal.ofReal_ne_top, ?_⟩
  intro x
  have he : (μ x).toReal = c * (ν x).toReal := by
    rw [hm x, hn x]
    dsimp only [c]
    field_simp [(hnp o).ne']
  have hh := congrArg ENNReal.ofReal he
  simpa only [ENNReal.ofReal_toReal (hμ.1 x), ENNReal.ofReal_mul hc.le,
    ENNReal.ofReal_toReal (hν.1 x)] using hh

theorem kolmogorov_weight_source_theorem (K : E → E → ℝ≥0∞)
    (hrow : ∀ x, ∑' y, K x y = 1) (hirr : SourceCycleIrreducible K)
    (hsym : ∀ x y, 0 < K x y ↔ 0 < K y x) :
    ((∃ μ, SourceReversibleWeight K μ) ↔ SourceKernelCycleIdentity K) ∧
    (∀ μ ν, SourceReversibleWeight K μ → SourceReversibleWeight K ν →
      ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ⊤ ∧ ∀ x, μ x = c * ν x) := by
  refine ⟨⟨?_, sourceReversibleWeight_of_kernelCycles K hrow hirr hsym⟩,
    sourceReversibleWeights_proportional K hrow hirr hsym⟩
  rintro ⟨μ, hμ⟩
  exact sourceKernelCycles_of_reversibleWeight K hrow hirr μ hμ

end ProSto.Markov
