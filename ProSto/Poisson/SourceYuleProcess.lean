import ProSto.Poisson.SourceExplosivePureBirth
import ProSto.Poisson.SourceCtmcSynthesis

/-! ch-poisson.tex 2248–2250 (repair): "Le processus de naissance pure à temps
continu avec taux linéaires est appelé processus de Yule."

The Yule process of parameter `λ > 0` is the continuous-time pure-birth
process on the population sizes `ℕ* = {1,2,…}` with linear rates
`a_x = λ x` and jump kernel `P(x,x+1) = 1`. To use the course's original
construction (which requires positive rates at every state) the population
`x ∈ ℕ*` is encoded by the state `x - 1 ∈ ℕ`: the state `k` carries the rate
`λ (k+1)`. We prove: its generator is `Q(x,x+1) = -Q(x,x) = λx`; for every
original chain/clock construction with these data there is no explosion
(`∑ 1/(λx) = ∞`, contrast with the explosive example 2109–2119); and the
Yule process exists as an original construction (`SourceCtmcOriginalConstruction`)
for every initial law. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal
noncomputable section
namespace ProSto.Poisson
open ProSto.Markov

/-- Linear Yule rate on the encoded state `k` (population `k+1`): `λ (k+1)`. -/
def yuleRate (lam : ℝ) (k : ℕ) : ℝ := lam * ((k : ℝ) + 1)

/-- The Yule generator in population coordinates: `Q(x,x+1) = λx = -Q(x,x)`. -/
def yuleGenerator (lam : ℝ) : ℕ → ℕ → ℝ := sourcePureBirthGenerator (yuleRate lam)

theorem yuleRate_pos {lam : ℝ} (hl : 0 < lam) (k : ℕ) : 0 < yuleRate lam k := by
  unfold yuleRate; positivity

/-- Sanity lemma: the Yule data `(λ(x) = λ x, P(x,x+1) = 1)` give the pure-birth
generator with linear rates, `Q(x,x+1) = λ x = -Q(x,x)` for the population
`x = k+1`, and its canonical representation is unique. -/
theorem source_yule_generator (lam : ℝ) (hl : 0 < lam) :
    sourceCtmcGenerator (yuleRate lam) sourcePureBirthKernel = yuleGenerator lam ∧
    (∀ k : ℕ, yuleGenerator lam k (k + 1) = lam * ((k + 1 : ℕ) : ℝ) ∧
      yuleGenerator lam k k = -(lam * ((k + 1 : ℕ) : ℝ))) ∧
    (∀ k : ℕ, ∑' m, sourcePureBirthKernel k m = 1) := by
  obtain ⟨h1, h2, -⟩ := source_pureBirth_canonical_representation (yuleRate lam) (yuleRate_pos hl)
  refine ⟨h1, fun k => ?_, h2⟩
  unfold yuleGenerator sourcePureBirthGenerator yuleRate
  push_cast
  simp

/-- The Yule process does not explode: for every original construction (chain
with kernel `P(x,x+1)=1`, arbitrary initial law, clocks `A(k,j) ~ Exp(λ(k+1))`
i.i.d. and independent of the chain), `T_∞ = ∞` almost surely. -/
theorem source_yule_nonexplosion {Ω : Type*} [MeasurableSpace Ω] (lam : ℝ) (hl : 0 < lam)
    (C : SourceMarkovProcess Ω ℕ) (hP : C.transition = sourcePureBirthKernel)
    (A : ℕ × ℕ → Ω → ℝ) (hA : ∀ q, Measurable (A q))
    (hlaw : ∀ q, HasLaw (A q) (expMeasure (yuleRate lam q.1)) C.measure)
    (hiA : iIndepFun A C.measure) (hZA : IndepFun C.trajectory (fun ω q => A q ω) C.measure) :
    ∀ᵐ ω ∂C.measure,
      nonExplosionTotalTime (sourceCtmcHolding (fun k ω => C.trajectory ω k) A) ω = ∞ := by
  have := C.probability
  have hZ (k : ℕ) : Measurable (fun ω => C.trajectory ω k) :=
    (measurable_pi_apply k).comp C.measurable_trajectory
  refine sourceCtmc_nonexplosion_of_reciprocal_divergence C.measure (fun k ω => C.trajectory ω k)
    hZ A hA (yuleRate lam) (yuleRate_pos hl) hlaw hiA hZA ?_
  filter_upwards [source_pureBirth_chain_deterministic C hP] with ω h hs
  have e : (fun k => 1 / yuleRate lam (C.trajectory ω k)) =
      fun k => (1 / lam) * (1 / ((((C.trajectory ω 0 + 1 + k : ℕ) : ℝ)))) := by
    funext k; rw [h k]; unfold yuleRate; push_cast; field_simp; ring
  rw [e] at hs
  have h2 := (hs.mul_left lam)
  have h3 : Summable (fun k : ℕ => 1 / (((C.trajectory ω 0 + 1 + k : ℕ) : ℝ))) := by
    refine h2.congr fun k => ?_
    field_simp
  have h4 : Summable (fun k : ℕ => 1 / ((k : ℕ) : ℝ)) := by
    refine (summable_nat_add_iff (f := fun k : ℕ => 1 / ((k : ℕ) : ℝ))
      (C.trajectory ω 0 + 1)).1 ?_
    refine h3.congr fun k => ?_
    show _ = 1 / (((k + (C.trajectory ω 0 + 1) : ℕ) : ℝ)); congr 2; omega
  exact Real.not_summable_one_div_natCast h4

/-- The Yule process is realized by the original construction: for every
initial law there is a `SourceCtmcOriginalConstruction` (positive rates,
nonexplosion included) with rates `λ(k+1)`, kernel `P(x,x+1) = 1`, hence
generator the Yule generator. -/
theorem source_yule_original_construction (lam : ℝ) (hl : 0 < lam)
    (ν : ℕ → ℝ≥0∞) (hν : ∑' x, ν x = 1) :
    ∃ C : SourceCtmcOriginalConstruction ((ℕ → ℕ) × (ℕ × ℕ → ℝ)) ℕ,
      C.chain.initialLaw = ν ∧ C.chain.transition = sourcePureBirthKernel ∧
      C.rate = yuleRate lam ∧ C.generator = yuleGenerator lam := by
  obtain ⟨S, A, hν', hK, hAm, hlaw, hiA, hZA, -⟩ :=
    source_ctmc_construction_from_rate_kernel sourcePureBirthKernel sourcePureBirthKernel_row
      (yuleRate lam) (yuleRate_pos hl) ν hν
  refine ⟨⟨S, A, hAm, yuleRate lam, yuleRate_pos hl, hlaw, hiA, hZA,
    source_yule_nonexplosion lam hl S hK A hAm hlaw hiA hZA⟩, hν', hK, rfl, ?_⟩
  show sourceCtmcGenerator (yuleRate lam) S.transition = yuleGenerator lam
  rw [hK]; exact (source_yule_generator lam hl).1

end ProSto.Poisson
