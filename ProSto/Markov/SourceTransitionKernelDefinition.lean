import ProSto.Markov.SourceMarkovDefinitionHomogeneity
import ProSto.Markov.SourceMarkovProcessLawTransfer
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Initial law and transition kernel, `ch-markov.tex` lines 189–260:
theorem "Caractérisation par loi initiale et noyau de transition" (191–201),
the remarks and proof following it (203–220), and the abstract notion of
transition kernel / transition matrix with the two-state kernel (231–260). -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

namespace ProSto.Markov

universe u w
variable {Ω : Type u} {E : Type*} [MeasurableSpace Ω] [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E]

/-- Lines 192–198: the law of a (homogeneous) source chain is entirely
characterized by the initial law `ν = Loi(X₀)` and the transition kernel
`𝐏 : E × E → [0,1]`, `𝐏(x,y) = ℙ(X₁ = y | X₀ = x)` (for charged `x`):
the atoms of `X₀` are `ν`, the kernel takes values in `[0,1]`, it is the
one-step conditional probability, and any source chain (on any sample space)
with the same `ν` and `𝐏` has the same trajectory law. -/
theorem source_cm_law_characterization (S : SourceMarkovProcess Ω E) :
    (∀ x, S.measure {ω | S.trajectory ω 0 = x} = S.initialLaw x) ∧
    (∀ x y, S.transition x y ≤ 1) ∧
    (∀ x y, S.measure {ω | S.trajectory ω 0 = x} ≠ 0 →
      S.measure[{ω | S.trajectory ω 1 = y} | {ω | S.trajectory ω 0 = x}] = S.transition x y) ∧
    (∀ (Ω' : Type w) [MeasurableSpace Ω'] (R : SourceMarkovProcess Ω' E),
      R.initialLaw = S.initialLaw → R.transition = S.transition →
        R.measure.map R.trajectory = S.measure.map S.trajectory) := by
  refine ⟨S.initial_atom, fun x y => ?_, fun x y hx => ?_, fun Ω' _ R hν hK =>
    sourceMarkovProcess_law_unique R S hν hK⟩
  · rw [← S.transition_row_sum x]
    exact ENNReal.le_tsum y
  · exact source_sourceMarkovProcess_transition_at S 0 x y hx

/-- Line 199: the law `CM(E,ν,𝐏)` on `E^ℕ` of a chain with initial law `ν`
and kernel `𝐏`. -/
def sourceCM (ν : E → ℝ≥0∞) (hν : ∑' z, ν z = 1)
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) : Measure (ℕ → E) :=
  (sourceMarkovProcess_from_initial_kernel ν hν K hK).measure.map
    (sourceMarkovProcess_from_initial_kernel ν hν K hK).trajectory

/-- Line 199: every source chain has law `CM(E,ν,𝐏)` for its own `ν,𝐏`,
and `CM(E,ν,𝐏)` is a probability law on `E^ℕ`. -/
theorem source_cm_notation (S : SourceMarkovProcess Ω E) :
    S.measure.map S.trajectory =
        sourceCM S.initialLaw S.initialLaw_sum S.transition S.transition_row_sum ∧
      IsProbabilityMeasure
        (sourceCM S.initialLaw S.initialLaw_sum S.transition S.transition_row_sum) := by
  let T := sourceMarkovProcess_from_initial_kernel S.initialLaw S.initialLaw_sum
    S.transition S.transition_row_sum
  have hT : T.initialLaw = S.initialLaw ∧ T.transition = S.transition := ⟨rfl, rfl⟩
  refine ⟨sourceMarkovProcess_law_unique S T hT.1.symm hT.2.symm, ?_⟩
  let _ := T.probability
  exact (Measure.isProbabilityMeasure_map_iff T.measurable_trajectory.aemeasurable).mpr
    inferInstance

/-- Line 203: each pair `(ν,𝐏)` defines a unique law on `E^ℕ`: the law
`CM(E,ν,𝐏)` is realized by a source chain with these data, and every source
chain with these data has this law. -/
theorem source_cm_pair_unique_law (ν : E → ℝ≥0∞) (hν : ∑' z, ν z = 1)
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) :
    (∃ S : SourceMarkovProcess (ℕ → E) E, S.initialLaw = ν ∧ S.transition = K ∧
        S.measure.map S.trajectory = sourceCM ν hν K hK) ∧
      ∀ R : SourceMarkovProcess Ω E, R.initialLaw = ν → R.transition = K →
        R.measure.map R.trajectory = sourceCM ν hν K hK := by
  refine ⟨⟨sourceMarkovProcess_from_initial_kernel ν hν K hK, rfl, rfl, rfl⟩, ?_⟩
  intro R hR hK'
  exact sourceMarkovProcess_law_unique R _ hR hK'

omit [Countable E] in
/-- Lines 207–209: if `(Xₙ)` and `(Yₙ)` have the same law on `E^ℕ` and `X` is a
`CM(E,ν,𝐏)`, then `Y` is a `CM(E,ν,𝐏)`: the actual process `Y` on its own
space satisfies the source Markov definition with the same `ν` and `𝐏`. -/
theorem source_cm_same_law_transfer {Ω' : Type*} [MeasurableSpace Ω']
    (S : SourceMarkovProcess Ω E) (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (Y : Ω' → ℕ → E) (hY : Measurable Y)
    (hLaw : μ'.map Y = S.measure.map S.trajectory) :
    ∃ R : SourceMarkovProcess Ω' E, R.measure = μ' ∧ R.trajectory = Y ∧
      R.initialLaw = S.initialLaw ∧ R.transition = S.transition :=
  ⟨sourceMarkovProcess_transfer_same_law S μ' inferInstance Y hY hLaw, rfl, rfl, rfl, rfl⟩

/-- Lines 212–220: by homogeneity `𝐏_{n,n+1}(x,y) = 𝐏(x,y)` for all `n`
(charged `x`), and with `ν = Loi(X₀)` the definition gives
`ℙ(Xₙ=xₙ,…,X₀=x₀) = ν(x₀) ∏_{k<n} 𝐏(x_k,x_{k+1})`. -/
theorem source_cm_proof_chain (S : SourceMarkovProcess Ω E) :
    (∀ n x y, S.measure {ω | S.trajectory ω n = x} ≠ 0 →
      S.measure[{ω | S.trajectory ω (n + 1) = y} | {ω | S.trajectory ω n = x}] =
        S.transition x y) ∧
    ∀ (n : ℕ) (a : Fin (n + 1) → E),
      S.measure {ω | ∀ i : Fin (n + 1), S.trajectory ω i.val = a i} =
        S.measure {ω | S.trajectory ω 0 = a 0} * ∏ i : Fin n,
          S.transition (a ⟨i.val, by omega⟩) (a ⟨i.val + 1, by omega⟩) := by
  refine ⟨fun n x y hx => source_sourceMarkovProcess_transition_at S n x y hx, fun n a => ?_⟩
  rw [S.initial_atom]
  exact sourceMarkovProcess_prefix_probability S n a

omit [Countable E] in
/-- Lines 231–237: `𝐏 : E × E → ℝ` is a transition kernel iff every row
`𝐏(x,·) = ∑_y 𝐏(x,y) δ_y` is a law on `E`; equivalently
`0 ≤ 𝐏(x,y) ≤ 1` and `∑_z 𝐏(x,z) = 1` (as a genuinely convergent series). -/
def IsSourceTransitionKernel (P : E → E → ℝ) : Prop :=
  ∀ x, (∀ y, 0 ≤ P x y) ∧
    IsProbabilityMeasure (Measure.sum fun y => ENNReal.ofReal (P x y) • Measure.dirac y)

omit [Countable E] [MeasurableSingletonClass E] in
theorem source_transition_kernel_iff (P : E → E → ℝ) :
    IsSourceTransitionKernel P ↔ ∀ x, (∀ y, 0 ≤ P x y ∧ P x y ≤ 1) ∧ HasSum (P x) 1 := by
  have huniv (x : E) : (Measure.sum fun y => ENNReal.ofReal (P x y) • Measure.dirac y) univ =
      ∑' y, ENNReal.ofReal (P x y) := by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp
  constructor
  · intro h x
    obtain ⟨hnn, hprob⟩ := h x
    have hsum : ∑' y, ENNReal.ofReal (P x y) = 1 := by rw [← huniv x]; exact hprob.measure_univ
    have hne : ∑' y, ENNReal.ofReal (P x y) ≠ ⊤ := by rw [hsum]; exact ENNReal.one_ne_top
    have hsumm : Summable (P x) := by
      have := ENNReal.summable_toReal hne
      simpa [ENNReal.toReal_ofReal (hnn _)] using this
    refine ⟨fun y => ⟨hnn y, ?_⟩, ?_⟩
    · have : ENNReal.ofReal (P x y) ≤ 1 :=
        (ENNReal.le_tsum (f := fun y => ENNReal.ofReal (P x y)) y).trans hsum.le
      exact (ENNReal.ofReal_le_one).mp this
    · have ht : ∑' y, P x y = 1 := by
        have := ENNReal.tsum_toReal_eq (f := fun y => ENNReal.ofReal (P x y))
          (fun _ => ENNReal.ofReal_ne_top)
        rw [hsum] at this
        simpa [ENNReal.toReal_ofReal (hnn _)] using this.symm
      exact ht ▸ hsumm.hasSum
  · intro h x
    obtain ⟨hb, hs⟩ := h x
    refine ⟨fun y => (hb y).1, ⟨?_⟩⟩
    rw [huniv x, ← ENNReal.ofReal_tsum_of_nonneg (fun y => (hb y).1) hs.summable, hs.tsum_eq,
      ENNReal.ofReal_one]

omit [Countable E] in
/-- The row measure `∑_y 𝐏(x,y) δ_y` charges `y` with mass `𝐏(x,y)`. -/
theorem source_transition_kernel_row_atom (P : E → E → ℝ) (x y : E) :
    (Measure.sum fun z => ENNReal.ofReal (P x z) • Measure.dirac z) {y} = ENNReal.ofReal (P x y) := by
  classical
  rw [Measure.sum_apply _ (measurableSet_singleton y)]
  simp only [Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton y),
    smul_eq_mul]
  rw [tsum_eq_single y]
  · simp
  · intro z hz
    simp only [Set.indicator, mem_singleton_iff, hz, ite_false, mul_zero]

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
/-- Lines 238–252: after numbering the elements of `E` by an index set `I`
(`E = {x₀,x₁,…}`), a transition kernel becomes the square matrix
`(𝐏(xᵢ,xⱼ))ᵢⱼ`, each row of which is a law (entries in `[0,1]` summing to `1`);
and a countable `E` can always be numbered, by `ℕ` when it is infinite and by
`Fin (card E)` when it is finite. -/
theorem source_transition_matrix {I : Type*} (e : I ≃ E) (P : E → E → ℝ)
    (hP : ∀ x, (∀ y, 0 ≤ P x y ∧ P x y ≤ 1) ∧ HasSum (P x) 1) :
    (∀ i, (∀ j, 0 ≤ P (e i) (e j) ∧ P (e i) (e j) ≤ 1) ∧
      HasSum (fun j => P (e i) (e j)) 1) := by
  intro i
  refine ⟨fun j => (hP (e i)).1 (e j), ?_⟩
  exact (e.hasSum_iff (f := P (e i))).mpr (hP (e i)).2

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
theorem source_countable_state_numbering :
    (Infinite E → Nonempty (ℕ ≃ E)) ∧ (Finite E → Nonempty (Fin (Nat.card E) ≃ E)) :=
  ⟨fun _ => nonempty_equiv_of_countable, fun _ => ⟨(Finite.equivFin E).symm⟩⟩

/-- Lines 253–259: the two-state kernel on `E = {0,1}`. -/
def twoStateKernel (p₀ p₁ : ℝ) : Fin 2 → Fin 2 → ℝ :=
  ![![1 - p₀, p₀], ![p₁, 1 - p₁]]

/-- Lines 253–260: for `p₀,p₁ ∈ [0,1]` the two-state kernel satisfies
`𝐏(0,1) = 1 - 𝐏(0,0) = p₀`, `𝐏(1,0) = 1 - 𝐏(1,1) = p₁`, it is a transition
kernel (and it is one only when `p₀,p₁ ∈ [0,1]`), viewed as a `2×2` matrix it
is `!![1-p₀, p₀; p₁, 1-p₁]`, and every transition kernel on `{0,1}` is of
this form, with `p₀ = 𝐏(0,1)` and `p₁ = 𝐏(1,0)`. -/
theorem source_two_state_kernel :
    (∀ p₀ p₁ : ℝ, twoStateKernel p₀ p₁ 0 1 = p₀ ∧ 1 - twoStateKernel p₀ p₁ 0 0 = p₀ ∧
        twoStateKernel p₀ p₁ 1 0 = p₁ ∧ 1 - twoStateKernel p₀ p₁ 1 1 = p₁ ∧
        Matrix.of (twoStateKernel p₀ p₁) = !![1 - p₀, p₀; p₁, 1 - p₁]) ∧
    (∀ p₀ p₁ : ℝ, IsSourceTransitionKernel (twoStateKernel p₀ p₁) ↔
        p₀ ∈ Icc (0 : ℝ) 1 ∧ p₁ ∈ Icc (0 : ℝ) 1) ∧
    (∀ P : Fin 2 → Fin 2 → ℝ, IsSourceTransitionKernel P →
        P 0 1 ∈ Icc (0 : ℝ) 1 ∧ P 1 0 ∈ Icc (0 : ℝ) 1 ∧ P = twoStateKernel (P 0 1) (P 1 0)) := by
  have hrow (f : Fin 2 → ℝ) : HasSum f 1 ↔ f 0 + f 1 = 1 := by
    constructor
    · intro h
      have := (hasSum_fintype f).unique h
      simpa [Fin.sum_univ_two] using this
    · intro h
      have := hasSum_fintype f
      simpa [Fin.sum_univ_two, h] using this
  refine ⟨fun p₀ p₁ => ⟨rfl, by simp [twoStateKernel], rfl, by simp [twoStateKernel], ?_⟩,
    fun p₀ p₁ => ?_, fun P hP => ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · rw [source_transition_kernel_iff]
    constructor
    · intro h
      have h0 := (h 0).1 1
      have h1 := (h 1).1 0
      exact ⟨⟨h0.1, h0.2⟩, ⟨h1.1, h1.2⟩⟩
    · rintro ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩ x
      fin_cases x
      · refine ⟨fun y => ?_, (hrow _).mpr (by simp [twoStateKernel])⟩
        fin_cases y <;> simp [twoStateKernel] <;> constructor <;> linarith
      · refine ⟨fun y => ?_, (hrow _).mpr (by simp [twoStateKernel])⟩
        fin_cases y <;> simp [twoStateKernel] <;> constructor <;> linarith
  · rw [source_transition_kernel_iff] at hP
    have r0 := (hrow _).mp (hP 0).2
    have r1 := (hrow _).mp (hP 1).2
    refine ⟨⟨((hP 0).1 1).1, ((hP 0).1 1).2⟩, ⟨((hP 1).1 0).1, ((hP 1).1 0).2⟩, ?_⟩
    funext i j
    fin_cases i <;> fin_cases j <;> simp [twoStateKernel] <;> linarith

end ProSto.Markov
