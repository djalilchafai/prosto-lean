import ProSto.Poisson.SourceCtmcConstantRateGenerator
import ProSto.Markov.SourceMarkovProcessLawTransfer

/-! Repair for ch-poisson.tex line 1656 ("C'est le cas par exemple pour le
processus de Poisson composé de l'exemple `ppc`"), example `ppc` lines 1212–1231.

On an arbitrary countable group `G` (not necessarily commutative), consider a
constant-rate construction whose kernel is the right random-walk kernel
`P(x,y) = η(x⁻¹ y)`.  Then the increments `ε_{n+1} = Z_n⁻¹ Z_{n+1}` are i.i.d.
with law `η`, independent of `Z_0` (joint law `Law(Z_0) ⊗ η^{⊗ℕ}`), `Z` is the
right random walk `Z_{n+1} = Z_n ε_{n+1}`, the counting process `N` of the jump
clock is a `PPS(0,λ)` independent of `Z`, and `X_t = Z_{N_t}`: `X` is literally
a compound Poisson process of example `ppc`; its generator is
`Q(x,y) = λ(η(x⁻¹y) − 1_{x=y})`.

The increment law is obtained by building the explicit right random walk on
`G × (ℕ → G)` with law `ν ⊗ η^{⊗ℕ}`, checking the primitive Markov rule, and
using uniqueness of the trajectory law of a source Markov chain given its
initial law and kernel. -/

open MeasureTheory ProbabilityTheory Set Filter Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace ProSto.Poisson
open ProSto.Markov

variable {Ω : Type*} [MeasurableSpace Ω]
variable {G : Type*} [Group G] [Countable G] [MeasurableSpace G] [MeasurableSingletonClass G]

/-- The discrete measure `Σ_g w(g) δ_g`. -/
def sourceDiscreteMeasure (w : G → ℝ≥0∞) : Measure G := Measure.sum (fun g => w g • Measure.dirac g)

theorem sourceDiscreteMeasure_singleton (w : G → ℝ≥0∞) (g : G) :
    sourceDiscreteMeasure w {g} = w g :=
  Measure.sum_smul_dirac_singleton

theorem sourceDiscreteMeasure_isProbability (w : G → ℝ≥0∞) (hw : ∑' g, w g = 1) :
    IsProbabilityMeasure (sourceDiscreteMeasure w) := by
  constructor
  rw [sourceDiscreteMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simpa using hw

/-- The right random walk `g, g e_0, g e_0 e_1, …`. -/
def sourceRightWalk (q : G × (ℕ → G)) : ℕ → G
  | 0 => q.1
  | n+1 => sourceRightWalk q n * q.2 n

theorem sourceRightWalk_measurable (n : ℕ) : Measurable (fun q : G × (ℕ → G) => sourceRightWalk q n) := by
  induction n with
  | zero => exact measurable_fst
  | succ n ih =>
    exact (measurable_of_countable (fun p : G × G => p.1 * p.2)).comp
      (ih.prodMk ((measurable_pi_apply n).comp measurable_snd))

theorem sourceRightWalk_history (q : G × (ℕ → G)) (m : ℕ) (b : ℕ → G) :
    (∀ i, i ≤ m → sourceRightWalk q i = b i) ↔
      q.1 = b 0 ∧ ∀ i, i < m → q.2 i = (b i)⁻¹ * b (i+1) := by
  constructor
  · intro h
    refine ⟨h 0 (Nat.zero_le _), fun i hi => ?_⟩
    have h1 := h (i+1) hi
    have h0 := h i hi.le
    change sourceRightWalk q i * q.2 i = b (i+1) at h1
    rw [h0] at h1
    rw [← h1, inv_mul_cancel_left]
  · rintro ⟨h0, hs⟩ i hi
    induction i with
    | zero => exact h0
    | succ i ih =>
      change sourceRightWalk q i * q.2 i = b (i+1)
      rw [ih (Nat.le_of_succ_le hi), hs i hi, mul_inv_cancel_left]

theorem sourceRightWalk_history_measure (ν η : G → ℝ≥0∞) (hν : ∑' g, ν g = 1) (hη : ∑' g, η g = 1)
    (m : ℕ) (b : ℕ → G) :
    ((sourceDiscreteMeasure ν).prod (Measure.infinitePi (fun _ : ℕ => sourceDiscreteMeasure η)))
      {q | ∀ i, i ≤ m → sourceRightWalk q i = b i} =
      ν (b 0) * ∏ i ∈ Finset.range m, η ((b i)⁻¹ * b (i+1)) := by
  have := sourceDiscreteMeasure_isProbability η hη
  have := sourceDiscreteMeasure_isProbability ν hν
  have hset : {q : G × (ℕ → G) | ∀ i, i ≤ m → sourceRightWalk q i = b i} =
      {b 0} ×ˢ Set.pi (↑(Finset.range m)) (fun i => {(b i)⁻¹ * b (i+1)}) := by
    ext q
    rw [Set.mem_ofPred_eq, sourceRightWalk_history]
    simp [Set.mem_prod, Set.mem_pi]
  rw [hset, Measure.prod_prod, Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton _),
    sourceDiscreteMeasure_singleton]
  simp_rw [sourceDiscreteMeasure_singleton]

/-- The explicit right random walk is a source Markov chain with initial law
`ν` and kernel `P(x,y) = η(x⁻¹y)`. -/
def sourceRightWalkProcess (ν η : G → ℝ≥0∞) (hν : ∑' g, ν g = 1) (hη : ∑' g, η g = 1) :
    SourceMarkovProcess (G × (ℕ → G)) G := by
  have hpη := sourceDiscreteMeasure_isProbability η hη
  have hpν := sourceDiscreteMeasure_isProbability ν hν
  refine sourceMarkovProcess_of_markov_condition (fun n q => sourceRightWalk q n)
    sourceRightWalk_measurable
    ((sourceDiscreteMeasure ν).prod (Measure.infinitePi (fun _ : ℕ => sourceDiscreteMeasure η)))
    inferInstance ν hν (fun x y => η (x⁻¹ * y)) ?_ ?_ ?_
  · intro x
    rw [← hη]
    exact (Equiv.mulLeft x⁻¹).tsum_eq η
  · intro z
    have h := sourceRightWalk_history_measure ν η hν hη 0 (fun _ => z)
    simp only [nonpos_iff_eq_zero, forall_eq, Finset.range_zero, Finset.prod_empty, mul_one] at h
    exact h
  · intro n a y hpos
    let b : ℕ → G := fun i => if h : i < n+1 then a ⟨i, h⟩ else y
    have hA : {q : G × (ℕ → G) | ∀ i : Fin (n+1), sourceRightWalk q i.val = a i} =
        {q | ∀ i, i ≤ n → sourceRightWalk q i = b i} := by
      ext q
      simp only [Set.mem_ofPred_eq, b]
      constructor
      · intro h i hi
        rw [dite_eq_left (Nat.lt_succ_of_le hi)]; exact h ⟨i, Nat.lt_succ_of_le hi⟩
      · intro h i
        have := h i.val (Nat.le_of_lt_succ i.isLt)
        rwa [dite_eq_left i.isLt] at this
    have hB : {q : G × (ℕ → G) | (∀ i : Fin (n+1), sourceRightWalk q i.val = a i) ∧
        sourceRightWalk q (n+1) = y} = {q | ∀ i, i ≤ n+1 → sourceRightWalk q i = b i} := by
      ext q
      simp only [Set.mem_ofPred_eq, b]
      constructor
      · rintro ⟨h, hy⟩ i hi
        rcases Nat.lt_or_ge i (n+1) with hlt | hge
        · rw [dite_eq_left hlt]; exact h ⟨i, hlt⟩
        · have : i = n+1 := le_antisymm hi hge
          subst this; rw [dite_eq_right (lt_irrefl _)]; exact hy
      · intro h
        refine ⟨fun i => ?_, ?_⟩
        · have := h i.val (Nat.le_succ_of_le (Nat.le_of_lt_succ i.isLt))
          rwa [dite_eq_left i.isLt] at this
        · have := h (n+1) le_rfl
          rwa [dite_eq_right (lt_irrefl _)] at this
    change ((sourceDiscreteMeasure ν).prod (Measure.infinitePi (fun _ : ℕ => sourceDiscreteMeasure η)))
        {q | ∀ i : Fin (n+1), sourceRightWalk q i.val = a i} ≠ 0 at hpos
    change ((sourceDiscreteMeasure ν).prod (Measure.infinitePi (fun _ : ℕ => sourceDiscreteMeasure η)))
        {q | (∀ i : Fin (n+1), sourceRightWalk q i.val = a i) ∧ sourceRightWalk q (n+1) = y} /
      ((sourceDiscreteMeasure ν).prod (Measure.infinitePi (fun _ : ℕ => sourceDiscreteMeasure η)))
        {q | ∀ i : Fin (n+1), sourceRightWalk q i.val = a i} = η ((a (Fin.last n))⁻¹ * y)
    rw [hA] at hpos ⊢
    rw [hB, sourceRightWalk_history_measure ν η hν hη (n+1) b, Finset.prod_range_succ, ← mul_assoc]
    rw [sourceRightWalk_history_measure ν η hν hη n b] at hpos ⊢
    have hfin : ν (b 0) * ∏ i ∈ Finset.range n, η ((b i)⁻¹ * b (i+1)) ≠ ∞ := by
      rw [← sourceRightWalk_history_measure ν η hν hη n b]; exact measure_ne_top _ _
    rw [div_eq_mul_inv, mul_comm _ (η _), mul_assoc, ENNReal.mul_inv_cancel hpos hfin, mul_one]
    simp [b, Fin.last]

/-- Line 1656 (repair): the compound Poisson process of example `ppc` on a
countable group is a constant-rate chain with kernel `η(x⁻¹y)`; conversely
every such construction is that object: increments `ε_{n+1} = Z_n⁻¹ Z_{n+1}`
i.i.d. of law `η` and independent of `Z_0`, `Z_{n+1} = Z_n ε_{n+1}`, `N` a
`PPS(0,λ)` independent of `Z`, `X_t = Z_{N_t}`, and
`Q(x,y) = λ(η(x⁻¹y) − 1_{x=y})`. -/
theorem source_gen_compound_poisson_right_walk (C : SourceCtmcOriginalConstruction Ω G) (c : ℝ)
    (hconst : ∀ x, C.rate x = c) (η : G → ℝ≥0∞)
    (hK : ∀ x y, C.chain.transition x y = η (x⁻¹ * y)) :
    let ε : ℕ → Ω → G := fun k ω => (C.chain.trajectory ω k)⁻¹ * C.chain.trajectory ω (k+1)
    (∑' g, η g = 1) ∧
    HasLaw (fun ω => (C.chain.trajectory ω 0, fun k => ε k ω))
      ((sourceDiscreteMeasure C.chain.initialLaw).prod
        (Measure.infinitePi (fun _ : ℕ => sourceDiscreteMeasure η))) C.chain.measure ∧
    (∀ k, HasLaw (ε k) (sourceDiscreteMeasure η) C.chain.measure) ∧
    iIndepFun ε C.chain.measure ∧
    IndepFun (fun ω => C.chain.trajectory ω 0) (fun ω k => ε k ω) C.chain.measure ∧
    (∀ n ω, C.chain.trajectory ω (n+1) = C.chain.trajectory ω n * ε n ω) ∧
    PpsSourceCounting C.chain.measure (sourceGenCount C) c ∧
    IndepFun C.chain.trajectory (sourceGenCount C) C.chain.measure ∧
    (∀ ω (t : ℝ≥0), C.path ω t = C.chain.trajectory ω (sourceGenCount C ω t)) ∧
    ∀ x y, C.generator x y = c * ((η (x⁻¹ * y)).toReal - if x = y then 1 else 0) := by
  intro ε
  let P := C.chain.measure
  let _ := C.chain.probability
  have hη : ∑' g, η g = 1 := by
    have h := C.chain.transition_row_sum 1
    simp only [hK, inv_one, one_mul] at h
    exact h
  have hν := C.chain.initialLaw_sum
  have hpη := sourceDiscreteMeasure_isProbability η hη
  have hpν := sourceDiscreteMeasure_isProbability C.chain.initialLaw hν
  let R := sourceRightWalkProcess C.chain.initialLaw η hν hη
  have hlaw : Measure.map C.chain.trajectory P = Measure.map R.trajectory R.measure :=
    sourceMarkovProcess_law_unique C.chain R rfl (funext fun x => funext fun y => hK x y)
  let F : (ℕ → G) → G × (ℕ → G) := fun z => (z 0, fun k => (z k)⁻¹ * z (k+1))
  have hF : Measurable F := by
    refine (measurable_pi_apply 0).prodMk (measurable_pi_iff.mpr fun k => ?_)
    have hp : Measurable (fun z : ℕ → G => (z k, z (k+1))) :=
      (measurable_pi_apply k).prodMk (measurable_pi_apply (k+1))
    exact (measurable_of_countable (fun p : G × G => p.1⁻¹ * p.2)).comp hp
  have hFR : F ∘ R.trajectory = id := by
    funext q
    obtain ⟨g, e⟩ := q
    simp only [Function.comp, F, id]
    refine Prod.ext rfl (funext fun k => ?_)
    change (sourceRightWalk (g, e) k)⁻¹ * (sourceRightWalk (g, e) k * e k) = e k
    rw [inv_mul_cancel_left]
  let μ' := (sourceDiscreteMeasure C.chain.initialLaw).prod
    (Measure.infinitePi (fun _ : ℕ => sourceDiscreteMeasure η))
  have hjoint : HasLaw (fun ω => (C.chain.trajectory ω 0, fun k => ε k ω)) μ' P := by
    refine ⟨(hF.comp C.chain.measurable_trajectory).aemeasurable, ?_⟩
    have hc : (fun ω => (C.chain.trajectory ω 0, fun k => ε k ω)) = F ∘ C.chain.trajectory := rfl
    rw [hc, ← Measure.map_map hF C.chain.measurable_trajectory, hlaw,
      Measure.map_map hF R.measurable_trajectory, hFR, Measure.map_id]
    rfl
  have hεall : HasLaw (fun ω k => ε k ω) (Measure.infinitePi (fun _ : ℕ => sourceDiscreteMeasure η)) P :=
    (measurePreserving_snd (μ := sourceDiscreteMeasure C.chain.initialLaw)).hasLaw.fun_comp hjoint
  have hZ0 : HasLaw (fun ω => C.chain.trajectory ω 0) (sourceDiscreteMeasure C.chain.initialLaw) P :=
    (measurePreserving_fst (ν := Measure.infinitePi (fun _ : ℕ => sourceDiscreteMeasure η))).hasLaw.fun_comp hjoint
  have hεk : ∀ k, HasLaw (ε k) (sourceDiscreteMeasure η) P := fun k =>
    (measurePreserving_eval_infinitePi (fun _ : ℕ => sourceDiscreteMeasure η) k).comp_hasLaw hεall
  have hiε : iIndepFun ε P := (iIndepFun_iff_hasLaw_Pi_infinitePi hεk hεall.aemeasurable).mpr hεall
  have hind : IndepFun (fun ω => C.chain.trajectory ω 0) (fun ω k => ε k ω) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hZ0.aemeasurable hεall.aemeasurable, hZ0.map_eq,
      hεall.map_eq]
    exact hjoint.map_eq
  obtain ⟨-, -, -, hpps, hindN, hpath, hgen, -⟩ := source_gen_constant_rate_example C c hconst
  refine ⟨hη, hjoint, hεk, hiε, hind, fun n ω => by simp [ε], hpps, hindN, hpath, fun x y => ?_⟩
  rw [hgen]
  unfold sourceGenKernelReal
  rw [hK]

end ProSto.Poisson
