import ProSto.Poisson.SourceCtmcGeneratorDefinition
import ProSto.Poisson.PpsCharacterizationSourceClauses
import ProSto.Poisson.SourcePoissonClockNonexplosion

/-! Source bindings for example `ppc-gen` of ch-poisson.tex (lines 1642–1664,
active part 1643–1656): when the clock rate is constant `λ ≡ c`, the counting
process of the jump clock `(T_n)` is a simple Poisson process `PPS(0,c)`
independent of `(Z_n)`, the process is `X_t = Z_{N_t}`, and the generator is
`Q = c(P − I)`; this covers the compound Poisson process of example `ppc`
(kernel `P(x,y) = η({y − x})` on a countable additive group).

The constant-rate law computation (re-indexing the i.i.d. clock array along
`k ↦ (Z_k,k)`) follows the same argument as the companion module for lines
1456–1464; it is reproduced here so that this module only depends on accepted
modules. -/

open MeasureTheory ProbabilityTheory Set Filter Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace ProSto.Poisson

variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E]

/-- Selection of the clock coordinates along a path: `k ↦ a(z_k, k)`. -/
def sourceGenSelect (z : ℕ → E) (a : E × ℕ → ℝ) : ℕ → ℝ := fun k => a (z k, k)

theorem sourceGenSelect_measurable :
    Measurable (fun q : (ℕ → E) × (E × ℕ → ℝ) => sourceGenSelect q.1 q.2) := by
  rw [measurable_pi_iff]
  intro k
  have h1 : Measurable (fun q : (E × ℕ → ℝ) × E => q.1 (q.2, k)) :=
    measurable_from_prod_countable_left (fun e => measurable_pi_apply (e, k))
  exact h1.comp (measurable_snd.prodMk ((measurable_pi_apply k).comp measurable_fst))

theorem infinitePi_map_sourceGenSelect (c : ℝ) (hc : 0 < c) (z : ℕ → E) :
    (Measure.infinitePi (fun _ : E × ℕ => expMeasure c)).map (sourceGenSelect z) =
      Measure.infinitePi (fun _ : ℕ => expMeasure c) := by
  have : IsProbabilityMeasure (expMeasure c) := isProbabilityMeasure_expMeasure hc
  have hcoord : iIndepFun (fun (q : E × ℕ) (a : E × ℕ → ℝ) => a q)
      (Measure.infinitePi (fun _ : E × ℕ => expMeasure c)) :=
    iIndepFun_infinitePi (X := fun _ (x : ℝ) => x) (fun _ => measurable_id)
  have hinj : Function.Injective (fun k : ℕ => (z k, k)) := fun i j h => congrArg Prod.snd h
  have hlaw : ∀ k, HasLaw (fun a : E × ℕ → ℝ => a (z k, k)) (expMeasure c)
      (Measure.infinitePi (fun _ : E × ℕ => expMeasure c)) := fun k =>
    ⟨(measurable_pi_apply _).aemeasurable, Measure.infinitePi_map_eval _ _⟩
  exact ((hcoord.precomp hinj).hasLaw_infinitePi hlaw
    (measurable_pi_iff.mpr (fun k => measurable_pi_apply (z k, k))).aemeasurable).map_eq

/-- The selected holding times of the construction. -/
abbrev sourceGenWaits (C : SourceCtmcOriginalConstruction Ω E) (ω : Ω) : ℕ → ℝ :=
  fun k => sourceCtmcWait (fun k ω => C.chain.trajectory ω k) C.waits k ω

/-- The counting process `N_t` of the jump clock `T_n` of the construction. -/
abbrev sourceGenCount (C : SourceCtmcOriginalConstruction Ω E) (ω : Ω) (t : ℝ) : ℕ :=
  sourcePoissonCount (sourceGenWaits C ω) t

/-- Example `ppc-gen`, lines 1643–1655: if `λ ≡ c` then the holding times are
i.i.d. `Exp(c)` and independent of `(Z_n)`, so the counting process `(N_t)` of
`(T_n)` is a `PPS(0,c)` (counting map of i.i.d. `Exp(c)` waits) independent of
`(Z_n)`; `X_t = Z_{N_t}`; and the generator is `Q = c(P − I)`, i.e.
`Q(x,y) = cP(x,y)` for `x ≠ y` and `Q(x,x) = c(P(x,x) − 1)`. -/
theorem source_gen_constant_rate_example (C : SourceCtmcOriginalConstruction Ω E) (c : ℝ)
    (hconst : ∀ x, C.rate x = c) :
    (∀ k, HasLaw (fun ω => sourceGenWaits C ω k) (expMeasure c) C.chain.measure) ∧
    iIndepFun (fun k ω => sourceGenWaits C ω k) C.chain.measure ∧
    IndepFun C.chain.trajectory (sourceGenWaits C) C.chain.measure ∧
    PpsSourceCounting C.chain.measure (sourceGenCount C) c ∧
    IndepFun C.chain.trajectory (sourceGenCount C) C.chain.measure ∧
    (∀ ω (t : ℝ≥0), C.path ω t = C.chain.trajectory ω (sourceGenCount C ω t)) ∧
    (∀ x y, C.generator x y = c * (sourceGenKernelReal C x y - if x = y then 1 else 0)) ∧
    (∀ x y, C.generator x y =
      c * (if x ≠ y then sourceGenKernelReal C x y else sourceGenKernelReal C x x - 1)) := by
  let P := C.chain.measure
  let _ := C.chain.probability
  have hc : 0 < c := hconst (Classical.choice (sourceCtmcOriginalConstruction_state_nonempty C)) ▸
    C.rate_pos _
  have : IsProbabilityMeasure (expMeasure c) := isProbabilityMeasure_expMeasure hc
  have hlaw : ∀ q, HasLaw (C.waits q) (expMeasure c) P := fun q => hconst q.1 ▸ C.wait_law q
  have hZm : Measurable C.chain.trajectory := C.chain.measurable_trajectory
  have hAm : Measurable (fun ω q => C.waits q ω) := measurable_pi_iff.mpr C.measurable_waits
  have hWm : Measurable (sourceGenWaits C) :=
    measurable_pi_iff.mpr (fun k => sourceCtmcWait_measurable _
      (ProSto.Markov.sourceMarkovProcess_coordinate_measurable C.chain) C.waits C.measurable_waits k)
  have hAlaw : P.map (fun ω q => C.waits q ω) = Measure.infinitePi (fun _ : E × ℕ => expMeasure c) :=
    (C.independent_waits.hasLaw_infinitePi hlaw hAm.aemeasurable).map_eq
  have hjointA : P.map (fun ω => (C.chain.trajectory ω, (fun q => C.waits q ω))) =
      (P.map C.chain.trajectory).prod (Measure.infinitePi (fun _ : E × ℕ => expMeasure c)) := by
    rw [← hAlaw]
    exact (indepFun_iff_map_prod_eq_prod_map_map hZm.aemeasurable hAm.aemeasurable).mp
      C.independent_chain_waits
  let G : (ℕ → E) × (E × ℕ → ℝ) → (ℕ → E) × (ℕ → ℝ) := fun q => (q.1, sourceGenSelect q.1 q.2)
  have hG : Measurable G := measurable_fst.prodMk sourceGenSelect_measurable
  have hjoint : P.map (fun ω => (C.chain.trajectory ω, sourceGenWaits C ω)) =
      (P.map C.chain.trajectory).prod (Measure.infinitePi (fun _ : ℕ => expMeasure c)) := by
    have hcomp : (fun ω => (C.chain.trajectory ω, sourceGenWaits C ω)) =
        G ∘ (fun ω => (C.chain.trajectory ω, (fun q => C.waits q ω))) := rfl
    rw [hcomp, ← Measure.map_map hG (hZm.prodMk hAm), hjointA]
    ext S hS
    rw [Measure.map_apply hG hS, Measure.prod_apply (hG hS), Measure.prod_apply hS]
    apply lintegral_congr
    intro z
    have hpre : Prod.mk z ⁻¹' (G ⁻¹' S) = sourceGenSelect z ⁻¹' (Prod.mk z ⁻¹' S) := rfl
    have hsel : Measurable (sourceGenSelect (E := E) z) :=
      measurable_pi_iff.mpr (fun k => measurable_pi_apply (z k, k))
    rw [hpre, ← Measure.map_apply hsel (measurable_prodMk_left hS),
      infinitePi_map_sourceGenSelect c hc z]
  have hWlaw : P.map (sourceGenWaits C) = Measure.infinitePi (fun _ : ℕ => expMeasure c) := by
    have h := congrArg (fun μ => μ.map Prod.snd) hjoint
    change (P.map _).map Prod.snd = _ at h
    rw [Measure.map_map measurable_snd (hZm.prodMk hWm), Measure.map_snd_prod] at h
    simp only [measure_univ, one_smul] at h
    exact h
  have hWhas : HasLaw (sourceGenWaits C) (Measure.infinitePi (fun _ : ℕ => expMeasure c)) P :=
    ⟨hWm.aemeasurable, hWlaw⟩
  have hWk : ∀ k, HasLaw (fun ω => sourceGenWaits C ω k) (expMeasure c) P := fun k =>
    (measurePreserving_eval_infinitePi (fun _ : ℕ => expMeasure c) k).comp_hasLaw hWhas
  have hiW : iIndepFun (fun k ω => sourceGenWaits C ω k) P :=
    (iIndepFun_iff_hasLaw_Pi_infinitePi hWk hWm.aemeasurable).mpr hWhas
  have hZW : IndepFun C.chain.trajectory (sourceGenWaits C) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hZm.aemeasurable hWm.aemeasurable, hWlaw]
    exact hjoint
  have hcountm : Measurable (fun (w : ℕ → ℝ) (t : ℝ) => sourcePoissonCount w t) :=
    measurable_pi_iff.mpr (fun t => measurable_sourcePoissonCount t)
  have hgen : ∀ x y, C.generator x y = c * (sourceGenKernelReal C x y - if x = y then 1 else 0) := by
    intro x y
    have := (source_gen_generator_discrete_generator C x y).2
    rw [this, hconst]; rfl
  refine ⟨hWk, hiW, hZW, ?_, hZW.comp measurable_id hcountm, fun ω t => rfl, hgen, fun x y => ?_⟩
  · exact ⟨fun k ω => sourceGenWaits C ω k, fun k => (measurable_pi_apply k).comp hWm, hWk, hiW,
      Filter.Eventually.of_forall (fun ω t _ => rfl)⟩
  · rw [hgen]
    by_cases h : x = y
    · subst h; simp
    · simp [h]

/-- Line 1656: the compound Poisson process of example `ppc` is such a case:
on a countable additive group, with kernel `P(x,y) = η({y − x})` (random-walk
kernel) and constant rate `λ`, the process is `X_t = Z_{N_t}` with `(N_t)` a
`PPS(0,λ)` independent of `(Z_n)`, and its generator is
`Q(x,y) = λ(η({y − x}) − 1_{x=y})`. -/
theorem source_gen_compound_poisson_case {G : Type*} [AddCommGroup G] [Countable G]
    [MeasurableSpace G] [MeasurableSingletonClass G]
    (C : SourceCtmcOriginalConstruction Ω G) (c : ℝ) (hconst : ∀ x, C.rate x = c)
    (η : G → ℝ≥0∞) (hK : ∀ x y, C.chain.transition x y = η (y - x)) :
    PpsSourceCounting C.chain.measure (sourceGenCount C) c ∧
    IndepFun C.chain.trajectory (sourceGenCount C) C.chain.measure ∧
    (∀ ω (t : ℝ≥0), C.path ω t = C.chain.trajectory ω (sourceGenCount C ω t)) ∧
    ∀ x y, C.generator x y = c * ((η (y - x)).toReal - if x = y then 1 else 0) := by
  obtain ⟨-, -, -, hpps, hind, hpath, hgen, -⟩ := source_gen_constant_rate_example C c hconst
  refine ⟨hpps, hind, hpath, fun x y => ?_⟩
  rw [hgen]
  unfold sourceGenKernelReal
  rw [hK]

end ProSto.Poisson
