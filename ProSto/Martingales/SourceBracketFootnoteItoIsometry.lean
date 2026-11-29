import ProSto.Martingales.SourceBracketRemarks
import ProSto.Martingales.SourceContinuousBracketsCoincide
import ProSto.Martingales.CadlagJumpBracketSourceTheorem
import ProSto.Martingales.CadlagDiscreteFloorEmbedding
import ProSto.Martingales.SourceDiscreteTransformFormula

/-!
# The footnote on the two brackets (lines 1428–1436)

Source: `ch-martingales.tex`, footnote of lines 1428–1436:
“Pour les martingales à temps continu et à trajectoires continues, les deux
crochets se confondent. Ce n'est plus le cas en général pour les martingales
càdlàg en raison de la présence de sauts. Les martingales à temps discret
peuvent être vues comme des martingales à temps continu spéciales dont les
trajectoires constantes par morceaux n'ont que des sauts en quelque sorte. Le
crochet droit intervient naturellement dans les inégalités de
Burkholder--Davis--Gundy, tandis que l'isométrie d'Itô peut faire intervenir
indistinctement les deux crochets car leur différence est une martingale donc
l'intégrale contre un processus prévisible a la même espérance.”

* continuous paths, the brackets coincide: accepted
  `source_continuous_brackets_coincide_full` (bound in the stage);
* càdlàg, they differ in general (jumps): `source_footnote_cadlag_brackets_differ`
  (re-export of the accepted counterexample);
* discrete time as piecewise-constant continuous time:
  `source_footnote_discrete_as_continuous_time`;
* Burkholder–Davis–Gundy: a citation, not formalized;
* the Itô isometry with either bracket (discrete time, the course's setting):
  `source_bracket_difference_predictable_transform` (the transform of the
  martingale `[M] - ⟨M⟩` by a predictable process is a martingale, so the
  integrals of a predictable process against `[M]` and against `⟨M⟩` have the
  same expectation) and `source_ito_isometry_either_bracket`
  (`E((H·M)ₙ²) = E(∑ H_k² Δ[M]_k) = E(∑ H_k² Δ⟨M⟩_k)`).

Predictability is encoded as `H (k+1)` being `ℱ k`-strongly measurable for
every `k` (the value `H 0` is never used by the transform); integrability
hypotheses are the minimal ones making every expectation a genuine integral.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace ProSto.Martingales

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-! ## Continuous-time sentences (lines 1430–1433) -/

/-- Line 1430: for càdlàg martingales the right bracket (quadratic variation,
limit in probability of sums of squared increments as the mesh tends to 0) and
the predictable bracket need not coincide, because of jumps. -/
theorem source_footnote_cadlag_brackets_differ :
    IsSourceCadlagRightQuadraticVariation cadlagJumpFiltration cadlagJumpProbability
        cadlagJumpProcess cadlagJumpRightClock ∧
    IsSourceCadlagPredictableCompensator cadlagJumpFiltration cadlagJumpProbability
        cadlagJumpProcess cadlagJumpPredictableClock ∧
    Martingale (fun t ω => cadlagJumpRightClock t ω - cadlagJumpPredictableClock t ω)
        cadlagJumpFiltration cadlagJumpProbability ∧
    (∀ t : ℝ≥0, 1 ≤ t →
        ¬ cadlagJumpRightClock t =ᵐ[cadlagJumpProbability] cadlagJumpPredictableClock t) ∧
    (∀ ω, Tendsto (fun t => cadlagJumpProcess t ω) (𝓝[<] (1 : ℝ≥0)) (𝓝 (0 : ℝ)) ∧
        cadlagJumpProcess 1 ω ≠ 0) :=
  cadlagJump_brackets_source_counterexample

/-- Lines 1430–1433: a discrete-time martingale `(M_n)` is the continuous-time
martingale `t ↦ M_{⌊t⌋}` for the filtration `ℱ_{⌊t⌋}`, with càdlàg piecewise
constant paths (moving only by jumps at integers), equal to `M_n` at time `n`. -/
theorem source_footnote_discrete_as_continuous_time {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (F : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M F P) :
    Martingale (sourceDiscreteFloorProcess M) (sourceDiscreteFloorFiltration F) P ∧
    (∀ ω, IsCadlag fun t => sourceDiscreteFloorProcess M t ω) ∧
    (∀ t ω, sourceDiscreteFloorProcess M t ω = M ⌊(t : ℝ)⌋₊ ω) ∧
    ∀ n : ℕ, sourceDiscreteFloorProcess M (n : ℝ≥0) = M n :=
  ⟨sourceDiscreteFloorProcess_martingale P F M hM,
    fun ω => sourceDiscreteFloorProcess_cadlag M ω, fun _ _ => rfl,
    fun n => sourceDiscreteFloorProcess_at_nat M n⟩

/-! ## Itô isometry with either bracket (lines 1434–1436) -/

theorem sourceFootnote_discreteTransform_eq_range (G X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    discreteTransform G X n ω = ∑ k ∈ Finset.range n, G (k + 1) ω * (X (k + 1) ω - X k ω) := by
  induction n with
  | zero => simp [discreteTransform]
  | succ n ih =>
    have h := (source_discrete_transform_formula G X).2.2 n ω
    rw [Finset.sum_range_succ, ← ih]
    linarith

theorem sourceFootnote_rightBracket_increment (M : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    sourceRightBracket M (k + 1) ω - sourceRightBracket M k ω = (M (k + 1) ω - M k ω) ^ 2 := by
  rw [sourceRightBracket_eq_range, sourceRightBracket_eq_range, Finset.sum_range_succ]
  ring

theorem sourceFootnote_obliqueBracket_increment (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ)
    (k : ℕ) (ω : Ω) :
    obliqueBracket ℱ μ M (k + 1) ω - obliqueBracket ℱ μ M k ω =
      obliqueBracketIncrement ℱ μ M k ω := by
  simp only [obliqueBracket, Finset.sum_range_succ, Finset.sum_apply]
  ring

/-- Lines 1434–1436 (“leur différence est une martingale donc l'intégrale contre
un processus prévisible a la même espérance”): for a square-integrable
martingale `M` and a predictable `G` with `G_k Δ[M]_k` integrable, the
integrals `(G·[M])ₙ` and `(G·⟨M⟩)ₙ` are integrable, the integral
`G·([M] - ⟨M⟩)` of `G` against the martingale `[M] - ⟨M⟩` is a martingale, and
`E((G·[M])ₙ) = E((G·⟨M⟩)ₙ)` for every `n`. -/
theorem source_bracket_difference_predictable_transform [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hL2 : ∀ n, MemLp (M n) 2 μ) (G : ℕ → Ω → ℝ)
    (hG : ∀ k, StronglyMeasurable[ℱ k] (G (k + 1)))
    (hGi : ∀ k, Integrable (fun ω => G (k + 1) ω * (M (k + 1) ω - M k ω) ^ 2) μ) :
    (∀ n, Integrable (discreteTransform G (sourceRightBracket M) n) μ) ∧
    (∀ n, Integrable (discreteTransform G (obliqueBracket ℱ μ M) n) μ) ∧
    Martingale (discreteTransform G
      (fun n ω => sourceRightBracket M n ω - obliqueBracket ℱ μ M n ω)) ℱ μ ∧
    ∀ n, ∫ ω, discreteTransform G (sourceRightBracket M) n ω ∂μ =
      ∫ ω, discreteTransform G (obliqueBracket ℱ μ M) n ω ∂μ := by
  set W : ℕ → Ω → ℝ := fun k ω => (M (k + 1) ω - M k ω) ^ 2 with hWdef
  set V : ℕ → Ω → ℝ := fun k => obliqueBracketIncrement ℱ μ M k with hVdef
  have hW : ∀ k, Integrable (W k) μ := fun k => ((hL2 (k + 1)).sub (hL2 k)).integrable_sq
  have hGW : ∀ k, Integrable (G (k + 1) * W k) μ := fun k => hGi k
  have hpull : ∀ k, μ[G (k + 1) * W k | ℱ k] =ᵐ[μ] G (k + 1) * V k := fun k =>
    condExp_mul_of_stronglyMeasurable_left (hG k) (hGW k) (hW k)
  have hGV : ∀ k, Integrable (G (k + 1) * V k) μ := fun k =>
    integrable_condExp.congr (hpull k)
  have hVm : ∀ k, StronglyMeasurable[ℱ k] (V k) := fun k => stronglyMeasurable_condExp
  have hMa := hM.stronglyAdapted
  have hWm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (W k) := fun k =>
    (((hMa (k + 1)).sub ((hMa k).mono (ℱ.mono (Nat.le_succ k))))).pow 2
  have hR : ∀ n, discreteTransform G (sourceRightBracket M) n =
      ∑ k ∈ Finset.range n, G (k + 1) * W k := fun n => by
    funext ω
    rw [sourceFootnote_discreteTransform_eq_range, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sourceFootnote_rightBracket_increment]; rfl
  have hO : ∀ n, discreteTransform G (obliqueBracket ℱ μ M) n =
      ∑ k ∈ Finset.range n, G (k + 1) * V k := fun n => by
    funext ω
    rw [sourceFootnote_discreteTransform_eq_range, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sourceFootnote_obliqueBracket_increment]; rfl
  have hD : ∀ n, discreteTransform G
      (fun n ω => sourceRightBracket M n ω - obliqueBracket ℱ μ M n ω) n =
      ∑ k ∈ Finset.range n, (G (k + 1) * W k - G (k + 1) * V k) := fun n => by
    funext ω
    rw [sourceFootnote_discreteTransform_eq_range, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 := sourceFootnote_rightBracket_increment M k ω
    have h2 := sourceFootnote_obliqueBracket_increment (μ := μ) ℱ M k ω
    simp only [Pi.sub_apply, Pi.mul_apply, hWdef, hVdef]
    rw [← h1, ← h2]; ring
  have hRi : ∀ n, Integrable (discreteTransform G (sourceRightBracket M) n) μ := fun n => by
    rw [hR n]; exact integrable_finsetSum' _ fun k _ => hGW k
  have hOi : ∀ n, Integrable (discreteTransform G (obliqueBracket ℱ μ M) n) μ := fun n => by
    rw [hO n]; exact integrable_finsetSum' _ fun k _ => hGV k
  refine ⟨hRi, hOi, ?_, ?_⟩
  · refine martingale_of_condExp_sub_eq_zero_nat ?_ ?_ ?_
    · intro n
      rw [hD n]
      refine Finset.stronglyMeasurable_sum _ fun k hk => ?_
      have hkn : k + 1 ≤ n := Finset.mem_range.mp hk
      have hGk : StronglyMeasurable[ℱ n] (G (k + 1)) :=
        (hG k).mono (ℱ.mono (Nat.le_of_succ_le hkn))
      exact (hGk.mul ((hWm k).mono (ℱ.mono hkn))).sub
        (hGk.mul ((hVm k).mono (ℱ.mono (Nat.le_of_succ_le hkn))))
    · intro n
      rw [hD n]
      exact integrable_finsetSum' _ fun k _ => (hGW k).sub (hGV k)
    · intro i
      have hinc : discreteTransform G
          (fun n ω => sourceRightBracket M n ω - obliqueBracket ℱ μ M n ω) (i + 1) -
          discreteTransform G
          (fun n ω => sourceRightBracket M n ω - obliqueBracket ℱ μ M n ω) i =
          G (i + 1) * W i - G (i + 1) * V i := by
        rw [hD, hD, Finset.sum_range_succ]; abel
      rw [hinc]
      have hc : μ[G (i + 1) * V i | ℱ i] = G (i + 1) * V i :=
        condExp_of_stronglyMeasurable (ℱ.le i) ((hG i).mul (hVm i)) (hGV i)
      filter_upwards [condExp_sub (hGW i) (hGV i) (ℱ i), hpull i] with ω h1 h2
      rw [h1, Pi.sub_apply, h2, hc, Pi.zero_apply, sub_self]
  · intro n
    rw [hR n, hO n]
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun k _ => hGW k, integral_finsetSum _ fun k _ => hGV k]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← integral_condExp (ℱ.le k)]
    exact integral_congr_ae (hpull k)

/-- Lines 1434–1436, the Itô isometry with either bracket (discrete time): for
a square-integrable martingale `M` and a predictable `H` with
`H_k (M_k - M_{k-1}) ∈ L²` for every `k`, the stochastic integral `(H·M)ₙ` is
in `L²`, the integrals of `H²` against `[M]` and `⟨M⟩` are integrable, and
`E((H·M)ₙ²) = E((H²·[M])ₙ) = E((H²·⟨M⟩)ₙ)`, where
`(H²·[M])ₙ = ∑_{k=1}^n H_k² (M_k - M_{k-1})²` and
`(H²·⟨M⟩)ₙ = ∑_{k=1}^n H_k² (⟨M⟩_k - ⟨M⟩_{k-1})`. Moreover `H²·([M] - ⟨M⟩)` is
a martingale. -/
theorem source_ito_isometry_either_bracket [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hL2 : ∀ n, MemLp (M n) 2 μ) (H : ℕ → Ω → ℝ)
    (hH : ∀ k, StronglyMeasurable[ℱ k] (H (k + 1)))
    (hHM : ∀ k, MemLp (fun ω => H (k + 1) ω * (M (k + 1) ω - M k ω)) 2 μ) :
    (∀ n, MemLp (discreteTransform H M n) 2 μ) ∧
    (∀ n, Integrable (discreteTransform (fun k ω => H k ω ^ 2) (sourceRightBracket M) n) μ) ∧
    (∀ n, Integrable (discreteTransform (fun k ω => H k ω ^ 2) (obliqueBracket ℱ μ M) n) μ) ∧
    Martingale (discreteTransform (fun k ω => H k ω ^ 2)
      (fun n ω => sourceRightBracket M n ω - obliqueBracket ℱ μ M n ω)) ℱ μ ∧
    ∀ n, ∫ ω, discreteTransform H M n ω ^ 2 ∂μ =
        ∫ ω, discreteTransform (fun k ω => H k ω ^ 2) (sourceRightBracket M) n ω ∂μ ∧
      ∫ ω, discreteTransform (fun k ω => H k ω ^ 2) (sourceRightBracket M) n ω ∂μ =
        ∫ ω, discreteTransform (fun k ω => H k ω ^ 2) (obliqueBracket ℱ μ M) n ω ∂μ := by
  set D : ℕ → Ω → ℝ := fun k ω => H (k + 1) ω * (M (k + 1) ω - M k ω) with hDdef
  have hG : ∀ k, StronglyMeasurable[ℱ k] ((fun k ω => H k ω ^ 2) (k + 1)) := fun k =>
    (hH k).pow 2
  have hGi : ∀ k, Integrable
      (fun ω => (fun k ω => H k ω ^ 2) (k + 1) ω * (M (k + 1) ω - M k ω) ^ 2) μ := fun k => by
    refine (hHM k).integrable_sq.congr (Eventually.of_forall fun ω => ?_)
    simp only; ring
  obtain ⟨hRi, hOi, hmart, hEq⟩ :=
    source_bracket_difference_predictable_transform ℱ M hM hL2 (fun k ω => H k ω ^ 2) hG hGi
  have hS : ∀ n, discreteTransform H M n = ∑ k ∈ Finset.range n, D k := fun n => by
    funext ω
    rw [sourceFootnote_discreteTransform_eq_range, Finset.sum_apply]
  have hSL : ∀ n, MemLp (discreteTransform H M n) 2 μ := fun n => by
    rw [hS n]; exact memLp_finsetSum' _ fun k _ => hHM k
  have hMa := hM.stronglyAdapted
  have hSm : ∀ n, StronglyMeasurable[ℱ n] (discreteTransform H M n) := fun n => by
    rw [hS n]
    refine Finset.stronglyMeasurable_sum _ fun k hk => ?_
    have hkn : k + 1 ≤ n := Finset.mem_range.mp hk
    exact ((hH k).mono (ℱ.mono (Nat.le_of_succ_le hkn))).mul
      (((hMa (k + 1)).mono (ℱ.mono hkn)).sub ((hMa k).mono (ℱ.mono (Nat.le_of_succ_le hkn))))
  -- orthogonality of the increments of `H·M`
  have hcross : ∀ n, ∫ ω, discreteTransform H M n ω * D n ω ∂μ = 0 := fun n => by
    set Y : Ω → ℝ := fun ω => discreteTransform H M n ω * H (n + 1) ω with hY
    set Δ : Ω → ℝ := fun ω => M (n + 1) ω - M n ω with hΔ
    have hYm : StronglyMeasurable[ℱ n] Y := (hSm n).mul (hH n)
    have hΔi : Integrable Δ μ := (hM.integrable (n + 1)).sub (hM.integrable n)
    have hYΔ : Integrable (Y * Δ) μ := by
      refine ((hSL n).integrable_mul (hHM n)).congr (Eventually.of_forall fun ω => ?_)
      simp only [Pi.mul_apply, hY, hΔ]; ring
    have hΔc : μ[Δ | ℱ n] =ᵐ[μ] 0 := by
      have hc : μ[M n | ℱ n] = M n :=
        condExp_of_stronglyMeasurable (ℱ.le n) (hMa n) (hM.integrable n)
      filter_upwards [condExp_sub (hM.integrable (n + 1)) (hM.integrable n) (ℱ n),
        hM.condExp_ae_eq (Nat.le_succ n)] with ω h1 h2
      have : Δ = M (n + 1) - M n := rfl
      rw [this, h1, Pi.sub_apply, h2, hc, Pi.zero_apply, sub_self]
    have hpull := condExp_mul_of_stronglyMeasurable_left hYm hYΔ hΔi
    have h0 : ∫ ω, (Y * Δ) ω ∂μ = 0 := by
      rw [← integral_condExp (ℱ.le n)]
      refine (integral_congr_ae (hpull.trans ?_)).trans (integral_zero _ _)
      filter_upwards [hΔc] with ω h
      simp [h]
    rw [← h0]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [Pi.mul_apply, hY, hΔ, hDdef]; ring
  have hsq : ∀ n, ∫ ω, discreteTransform H M n ω ^ 2 ∂μ =
      ∑ k ∈ Finset.range n, ∫ ω, D k ω ^ 2 ∂μ := by
    intro n
    induction n with
    | zero => simp [discreteTransform]
    | succ n ih =>
      have hsplit : (fun ω => discreteTransform H M (n + 1) ω ^ 2) =
          fun ω => discreteTransform H M n ω ^ 2 +
            (2 * (discreteTransform H M n ω * D n ω) + D n ω ^ 2) := by
        funext ω
        have := congrFun (hS (n + 1)) ω
        rw [Finset.sum_range_succ, Pi.add_apply, ← congrFun (hS n) ω] at this
        rw [this]; ring
      have i1 : Integrable (fun ω => discreteTransform H M n ω ^ 2) μ := (hSL n).integrable_sq
      have i2 : Integrable (fun ω => 2 * (discreteTransform H M n ω * D n ω)) μ :=
        ((hSL n).integrable_mul (hHM n)).const_mul 2
      have i3 : Integrable (fun ω => D n ω ^ 2) μ := (hHM n).integrable_sq
      have i23 : Integrable (fun ω => 2 * (discreteTransform H M n ω * D n ω) + D n ω ^ 2) μ :=
        i2.add i3
      rw [hsplit, integral_add i1 i23, integral_add i2 i3,
        integral_const_mul, hcross n, ih, Finset.sum_range_succ]
      ring
  refine ⟨hSL, hRi, hOi, hmart, fun n => ⟨?_, hEq n⟩⟩
  rw [hsq n]
  have hR : (fun ω => discreteTransform (fun k ω => H k ω ^ 2) (sourceRightBracket M) n ω) =
      fun ω => ∑ k ∈ Finset.range n, D k ω ^ 2 := by
    funext ω
    rw [sourceFootnote_discreteTransform_eq_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sourceFootnote_rightBracket_increment]
    simp only [hDdef]; ring
  rw [hR, integral_finsetSum _ fun k _ => (hHM k).integrable_sq]

end ProSto.Martingales
