import ProSto.Poisson.CtmcSourceDivergenceCriterion
import ProSto.Poisson.CtmcActualGeneratorRow
import ProSto.Markov.SourceMarkovActualEdgeSupport

/-! ch-poisson.tex 2109–2119 ("Exemple de processus explosif").
Pure-birth generator `Q(x,x+1) = -Q(x,x) = a_x` on `ℕ` with `a_x > 0` and
`∑ 1/a_x < ∞`: its canonical representation is `λ = a`, `P(x,x+1) = 1`; every
Markov chain with kernel `P` satisfies `Z_n = Z_0 + n`; the reciprocal-rate
series along the chain is `∑_{z ≥ Z_0} 1/a_z < ∞`; and for the original clock
construction of the course (state/step exponential array independent of the
chain) `P(T_∞ = ∞) = 0`, for an arbitrary initial law. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson
open ProSto.Markov

/-- Line 2110: the generator `Q(x,x+1) = -Q(x,x) = a_x`, zero elsewhere. -/
def sourcePureBirthGenerator (a : ℕ → ℝ) (x y : ℕ) : ℝ :=
  if y = x + 1 then a x else if y = x then -a x else 0

/-- Line 2114: the jump kernel `P(x,x+1) = 1`. -/
def sourcePureBirthKernel (x y : ℕ) : ℝ≥0∞ := if y = x + 1 then 1 else 0

theorem sourcePureBirthKernel_row (x : ℕ) : ∑' y, sourcePureBirthKernel x y = 1 := by
  unfold sourcePureBirthKernel; rw [tsum_ite_eq]

/-- Lines 2109–2111: a conservative generator (nonnegative off-diagonal
entries, rows summing to `0`) with `Q(x,x+1) = -Q(x,x) = a_x` is exactly the
pure-birth generator: all other entries vanish. -/
theorem source_pureBirth_generator_determined (a : ℕ → ℝ) (Q : ℕ → ℕ → ℝ)
    (hoff : ∀ x y, x ≠ y → 0 ≤ Q x y) (hrow : ∀ x, HasSum (Q x) 0)
    (hup : ∀ x, Q x (x + 1) = a x) (hdiag : ∀ x, Q x x = -a x) :
    Q = sourcePureBirthGenerator a := by
  funext x y
  unfold sourcePureBirthGenerator
  split_ifs with h1 h2
  · subst h1; exact hup x
  · subst h2; exact hdiag y
  · -- the row minus the two prescribed entries sums to zero with nonnegative terms
    let R : ℕ → ℝ := fun z => if z = x + 1 ∨ z = x then 0 else Q x z
    have hR0 : ∀ z, 0 ≤ R z := by
      intro z; simp only [R]; split_ifs with hz
      · exact le_rfl
      · push Not at hz; exact hoff x z (Ne.symm hz.2)
    have hdecomp : ∀ z, Q x z = R z + ((if z = x + 1 then a x else 0) + (if z = x then -a x else 0)) := by
      intro z; simp only [R]
      by_cases hz1 : z = x + 1
      · subst hz1; simp [hup x]
      · by_cases hz2 : z = x
        · subst hz2; simp [hdiag z]
        · simp [hz1, hz2]
    have hA : HasSum (fun z => (if z = x + 1 then a x else 0) + (if z = x then -a x else 0)) 0 := by
      have := (hasSum_ite_eq (x + 1) (a x)).add (hasSum_ite_eq x (-a x))
      simpa using this
    have hRs : HasSum R 0 := by
      have h := (hrow x).sub hA
      simp only [sub_zero] at h
      convert h using 1
      funext z; rw [hdecomp z]; ring
    have hRz := (hasSum_zero_iff_of_nonneg hR0).1 hRs
    have := congrFun hRz y
    simp only [R, Pi.zero_apply] at this
    rw [ite_eq_right (by push Not; exact ⟨h1, h2⟩)] at this
    exact this

/-- Lines 2112–2115: the canonical representation `Q = D_λ(P - I)`:
`λ = a`, `P(x,x+1) = 1` give `Q`, and conversely any representation with
positive rates and a kernel with zero diagonal (the canonical one) is this one. -/
theorem source_pureBirth_canonical_representation (a : ℕ → ℝ) (ha : ∀ x, 0 < a x) :
    sourceCtmcGenerator a sourcePureBirthKernel = sourcePureBirthGenerator a ∧
    (∀ x, ∑' y, sourcePureBirthKernel x y = 1) ∧
    ∀ (r : ℕ → ℝ) (K : ℕ → ℕ → ℝ≥0∞), (∀ x, ∑' y, K x y = 1) → (∀ x, K x x = 0) →
      sourceCtmcGenerator r K = sourcePureBirthGenerator a → r = a ∧ K = sourcePureBirthKernel := by
  refine ⟨?_, sourcePureBirthKernel_row, ?_⟩
  · funext x y
    unfold sourceCtmcGenerator sourcePureBirthKernel sourcePureBirthGenerator
    by_cases h1 : y = x + 1
    · subst h1; simp
    · by_cases h2 : y = x
      · subst h2; simp
      · simp [h1, h2]
  · intro r K hK hK0 hQ
    have hr : r = a := by
      funext x
      have := congrFun (congrFun hQ x) x
      unfold sourceCtmcGenerator sourcePureBirthGenerator at this
      simp [hK0 x] at this
      linarith
    refine ⟨hr, ?_⟩
    subst hr
    funext x y
    have hQxy := congrFun (congrFun hQ x) y
    unfold sourceCtmcGenerator sourcePureBirthGenerator at hQxy
    have hfin : K x y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
      ((hK x) ▸ ENNReal.le_tsum y)
    unfold sourcePureBirthKernel
    by_cases h1 : y = x + 1
    · subst h1
      simp only [show x + 1 ≠ x by omega, ite_false, sub_zero, ite_true] at hQxy ⊢
      have : (K x (x + 1)).toReal = 1 := by
        have := mul_left_cancel₀ (ha x).ne' (hQxy.trans (mul_one _).symm); exact this
      rw [← ENNReal.ofReal_toReal hfin, this, ENNReal.ofReal_one]
    · by_cases h2 : y = x
      · subst h2; simp [h1, hK0 y]
      · simp only [h1, h2, ite_false, sub_zero] at hQxy ⊢
        have : (K x y).toReal = 0 := by
          rcases mul_eq_zero.1 hQxy with h | h
          · exact absurd h (ha x).ne'
          · exact h
        rcases (ENNReal.toReal_eq_zero_iff _).1 this with h | h
        · exact h
        · exact absurd h hfin

/-- Lines 2115–2116: every Markov chain with kernel `P` satisfies
`Z_n = Z_0 + n` for all `n`, almost surely (whatever the initial law). -/
theorem source_pureBirth_chain_deterministic {Ω : Type*} [MeasurableSpace Ω]
    (C : SourceMarkovProcess Ω ℕ) (hP : C.transition = sourcePureBirthKernel) :
    ∀ᵐ ω ∂C.measure, ∀ n, C.trajectory ω n = C.trajectory ω 0 + n := by
  filter_upwards [sourceMarkovProcess_estimP_positive_edges_ae C] with ω h n
  induction n with
  | zero => rfl
  | succ n ih =>
    have := h n
    rw [hP] at this
    unfold sourcePureBirthKernel at this
    split_ifs at this with he
    · rw [he, ih]; ring
    · exact absurd this (lt_irrefl 0)

/-- Lines 2117–2118: `∑_n 1/λ(Z_n) = ∑_{z ≥ Z_0} 1/a_z < ∞` along every such path. -/
theorem source_pureBirth_reciprocal_series (a : ℕ → ℝ) (ha : ∀ x, 0 < a x)
    (hs : Summable (fun x => 1 / a x)) (z0 : ℕ) :
    (∑' n, ENNReal.ofReal (1 / a (z0 + n))) = ENNReal.ofReal (∑' n, 1 / a (z0 + n)) ∧
    (∑' n, 1 / a (z0 + n)) = ∑' z : {z : ℕ // z0 ≤ z}, 1 / a z ∧
    (∑' n, ENNReal.ofReal (1 / a (z0 + n))) < ⊤ := by
  have hs' : Summable (fun n => 1 / a (z0 + n)) := by
    have := (summable_nat_add_iff z0).2 hs
    simpa [add_comm] using this
  have hnn : ∀ n, 0 ≤ 1 / a (z0 + n) := fun n => (one_div_pos.2 (ha _)).le
  have e1 : (∑' n, ENNReal.ofReal (1 / a (z0 + n))) = ENNReal.ofReal (∑' n, 1 / a (z0 + n)) :=
    (ENNReal.ofReal_tsum_of_nonneg hnn hs').symm
  refine ⟨e1, ?_, by rw [e1]; exact ENNReal.ofReal_lt_top⟩
  have hinj : Function.Injective (fun n : ℕ => (⟨z0 + n, by omega⟩ : {z : ℕ // z0 ≤ z})) := by
    intro m n h; simpa using congrArg Subtype.val h
  have hsurj : Function.Surjective (fun n : ℕ => (⟨z0 + n, by omega⟩ : {z : ℕ // z0 ≤ z})) := by
    intro ⟨z, hz⟩; exact ⟨z - z0, by ext; simp; omega⟩
  exact Equiv.tsum_eq (Equiv.ofBijective _ ⟨hinj, hsurj⟩) (fun z => 1 / a z.1)

/-- Lines 2118–2119 ("Explosion p.s. !"): for the original construction
(chain with kernel `P` and arbitrary initial law, exponential array
`A(x,k) ~ Exp(a_x)` i.i.d. and independent of the chain), the explosion time
`T_∞ = ∑_k A(Z_k,k)` satisfies `P(T_∞ = ∞) = 0`, i.e. `T_∞ < ∞` a.s. -/
theorem source_pureBirth_explosion {Ω : Type*} [MeasurableSpace Ω]
    (C : SourceMarkovProcess Ω ℕ) (hP : C.transition = sourcePureBirthKernel)
    (a : ℕ → ℝ) (ha : ∀ x, 0 < a x) (hs : Summable (fun x => 1 / a x))
    (A : ℕ × ℕ → Ω → ℝ) (hA : ∀ q, Measurable (A q))
    (hlaw : ∀ q, HasLaw (A q) (expMeasure (a q.1)) C.measure)
    (hiA : iIndepFun A C.measure) (hZA : IndepFun C.trajectory (fun ω q => A q ω) C.measure) :
    C.measure {ω | nonExplosionTotalTime (sourceCtmcHolding (fun k ω => C.trajectory ω k) A) ω = ∞} = 0 ∧
    ∀ᵐ ω ∂C.measure, nonExplosionTotalTime (sourceCtmcHolding (fun k ω => C.trajectory ω k) A) ω < ∞ := by
  have := C.probability
  have hZ (k : ℕ) : Measurable (fun ω => C.trajectory ω k) :=
    (measurable_pi_apply k).comp C.measurable_trajectory
  have hdiv := sourceCtmc_divergence_probability C.measure (fun k ω => C.trajectory ω k) hZ A hA a ha
    hlaw hiA hZA
  have hfin : ∀ᵐ ω ∂C.measure, (∑' k, ENNReal.ofReal (1 / a (C.trajectory ω k))) ≠ ∞ := by
    filter_upwards [source_pureBirth_chain_deterministic C hP] with ω h
    have e : (fun k => ENNReal.ofReal (1 / a (C.trajectory ω k))) =
        fun k => ENNReal.ofReal (1 / a (C.trajectory ω 0 + k)) := funext fun k => by rw [h k]
    rw [e]
    exact (source_pureBirth_reciprocal_series a ha hs (C.trajectory ω 0)).2.2.ne
  have hnull : C.measure {ω | (∑' k, ENNReal.ofReal (1 / a (C.trajectory ω k))) = ∞} = 0 :=
    measure_eq_zero_iff_ae_notMem.2 (by filter_upwards [hfin] with ω h; exact h)
  have h0 := hdiv.trans hnull
  refine ⟨h0, ?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ω h
  exact lt_top_iff_ne_top.2 h

end ProSto.Poisson
