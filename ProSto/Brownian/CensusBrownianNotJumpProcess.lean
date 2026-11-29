import ProSto.Brownian.BrownianNowhereDifferentiableFullSourceTheorem
import ProSto.Brownian.BmFullSourceTheorem
import ProSto.Brownian.EnglishBrownianInitialDefinitions

/-!
# Brownian motion is not a jump process

Source: `ch-poisson.tex` (v2), caption of table `tab:discr-cont`, lines 2048–2051:
"Les chaînes de Markov à temps continu et espace discret sont des processus de sauts
markoviens, au sens où l'aléa des trajectoires ne provient que des sauts (et de la
condition initiale). [...] Le mouvement brownien [...] est markovien, mais n'est pas un
processus à sauts."

The "not a jump process" clause, made precise: almost surely, a (scalar) Brownian path
has no jumps (it is continuous) and is constant on no nondegenerate interval `[a,b]`;
so it is not piecewise constant between jumps, and its randomness does not come from
jumps. Hypotheses are exactly those of the accepted scalar endpoint
`brownian_nowhere_differentiable_full_source_theorem` (measurable coordinates,
independent increments, `B_t - B_s ~ N(0, t-s)`, a.s. continuous paths); they are
satisfied by the accepted actual construction (`census_brownian_not_jump_process_nonvacuous`).

The Brownian motion of the next chapter (`ch-brownien`) is `d`-dimensional
(`IsFrenchSourceBrownian d`, values in `Fin d → ℝ`); `census_french_brownian_not_jump_process`
transfers the statement to it for `0 < d` through coordinate `0` (for `d = 0` the path is
constant and the claim is false, so that case is excluded).
-/
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

/-- `ch-poisson.tex` v2 l.2050–2051: a.s. Brownian paths are continuous and constant on
no nondegenerate interval, hence not paths of a jump process. -/
theorem census_brownian_not_jump_process
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (B t))
    (hi : HasIndepIncrements B P)
    (hl : ∀ s t : ℝ≥0, s ≤ t → HasLaw (fun ω => B t ω - B s ω) (gaussianReal 0 (t - s)) P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω)) :
    ∀ᵐ ω ∂P, Continuous (fun t => B t ω) ∧
      ∀ a b : ℝ≥0, a < b → ¬ ∀ t : ℝ≥0, a ≤ t → t ≤ b → B t ω = B a ω := by
  filter_upwards [brownian_nowhere_differentiable_full_source_theorem P B hm hi hl hc, hc]
    with ω hω hcω
  refine ⟨hcω, fun a b hab hconst => hω.1 a ⟨0, (b : ℝ) - a, ?_, fun t hat hδ => ?_⟩⟩
  · have : (a : ℝ) < b := by exact_mod_cast hab
    linarith
  · have htb : t ≤ b := by
      have : (t : ℝ) ≤ b := by linarith
      exact_mod_cast this
    show |B t ω - B a ω| ≤ _
    rw [hconst t hat htb]
    simp only [sub_self, abs_zero, Nat.cast_zero, zero_mul, le_refl]

/-- Non-vacuity: the accepted actual scalar Brownian construction satisfies the
hypotheses, hence the conclusion. -/
theorem census_brownian_not_jump_process_nonvacuous :
    ∀ᵐ ω ∂preBrownianNormalProduct, Continuous (fun t => brownianSourceScalarModel t ω) ∧
      ∀ a b : ℝ≥0, a < b →
        ¬ ∀ t : ℝ≥0, a ≤ t → t ≤ b →
          brownianSourceScalarModel t ω = brownianSourceScalarModel a ω := by
  have hB := (bm_source_scalar_exists_full).1
  refine census_brownian_not_jump_process _ _ brownianSourceScalarModel_measurable
    hB.toIsPreBrownianReal.hasIndepIncrements ?_ hB.cont
  intro s t hst
  have hdist : nndist (t:ℝ) (s:ℝ) = t - s := by
    apply NNReal.eq
    simp only [coe_nndist, Real.dist_eq]
    rw [abs_of_nonneg (sub_nonneg.mpr (show (s:ℝ) ≤ t from hst)), NNReal.coe_sub hst]
  convert hB.toIsPreBrownianReal.hasLaw_sub t s using 1
  congr 1
  exact hdist.symm

/-- `ch-poisson.tex` v2 l.2050–2051 for the course Brownian motion in `ℝ^d`, `0 < d`
(`IsFrenchSourceBrownian d`): almost surely the path is continuous and constant on no
nondegenerate interval `[a,b]`, hence not the path of a jump process. -/
theorem census_french_brownian_not_jump_process
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    (hd : 0 < d) {B : ℝ≥0 → Ω → Fin d → ℝ} (hB : IsFrenchSourceBrownian d P B) :
    ∀ᵐ ω ∂P, Continuous (fun t => B t ω) ∧
      ∀ a b : ℝ≥0, a < b → ¬ ∀ t : ℝ≥0, a ≤ t → t ≤ b → B t ω = B a ω := by
  let i0 : Fin d := ⟨0, hd⟩
  let X : ℝ≥0 → Ω → ℝ := fun t ω => B t ω i0
  have hm : ∀ t, Measurable (X t) := fun t => (measurable_pi_apply i0).comp (hB.measurable t)
  have hvec : HasIndepIncrements B P := hB.toIsEnglishSourceBrownian.hasIndepIncrements
  have hi : HasIndepIncrements X P := by
    intro n t ht
    exact (hvec n t ht).comp (fun _ (x : Fin d → ℝ) => x i0) (fun _ => measurable_pi_apply i0)
  have hl : ∀ s t : ℝ≥0, s ≤ t → HasLaw (fun ω => X t ω - X s ω) (gaussianReal 0 (t - s)) P := by
    intro s t hst
    have he : HasLaw (fun x : Fin d → ℝ => x i0) (gaussianReal 0 (t - s))
        (sourceBrownianGaussian d (t - s)) :=
      (measurePreserving_eval (fun _ : Fin d => gaussianReal 0 (t - s)) i0).hasLaw
    exact he.comp (hB.increment_law s t hst)
  have hc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) := by
    filter_upwards [hB.continuous_ae] with ω hω
    exact (continuous_apply i0).comp hω
  filter_upwards [census_brownian_not_jump_process P X hm hi hl hc, hB.continuous_ae]
    with ω hω hcω
  refine ⟨hcω, fun a b hab hconst => hω.2 a b hab fun t hat htb => ?_⟩
  show B t ω i0 = B a ω i0
  rw [hconst t hat htb]

end ProSto.Brownian
