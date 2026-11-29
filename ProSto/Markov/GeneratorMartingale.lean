import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Martingales associated with a Markov transition operator

Source: `ch-markov.tex`, theorem `mark-mart`, lines 1313–1360.

The course writes the compensated process as the sum of the centered
one-step increments
`f(Xₖ₊₁) - (P f)(Xₖ)`.  This file follows that algebra.  The weak Markov
conditional-expectation identity is an explicit premise: the project does
not yet construct a general Markov-chain law from its initial distribution
and transition kernel.
-/

open MeasureTheory

namespace ProSto.Markov

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}

/-- The generator associated with a transition expectation `P f`. -/
def markovGenerator (f Pf : E → ℝ) : E → ℝ := Pf - f

/-- The compensated process from `mark-mart`: `f(Xₙ) - f(X₀)` minus the
accumulated generator. -/
def markovGeneratorCompensated
    (X : ℕ → Ω → E) (f Pf : E → ℝ) : ℕ → Ω → ℝ :=
  fun n ω => f (X n ω) - f (X 0 ω) -
    ∑ k ∈ Finset.range n, markovGenerator f Pf (X k ω)

/-- The centered transition increment at time `n`. -/
def markovCenteredIncrement
    (X : ℕ → Ω → E) (f Pf : E → ℝ) (n : ℕ) : Ω → ℝ :=
  fun ω => f (X (n + 1) ω) - Pf (X n ω)

/-- The piecewise-constant version of the generator appearing in the final
integral formula of `mark-mart`. -/
noncomputable def markovGeneratorStaircase
    (X : ℕ → Ω → E) (f Pf : E → ℝ) (ω : Ω) (t : ℝ) : ℝ :=
  markovGenerator f Pf (X (⌊t⌋₊) ω)

/-- Integrating the staircase generator from `0` to the integer time `n`
gives the discrete accumulated generator. -/
theorem markovGeneratorStaircase_intervalIntegral
    (X : ℕ → Ω → E) (f Pf : E → ℝ) (ω : Ω) (n : ℕ) :
    (∫ t in (0 : ℝ)..(n : ℝ), markovGeneratorStaircase X f Pf ω t) =
      ∑ k ∈ Finset.range n, markovGenerator f Pf (X k ω) := by
  have hIntStep (k : ℕ) : IntervalIntegrable
      (markovGeneratorStaircase X f Pf ω) volume (k : ℝ) (k + 1) := by
    have hEq : Set.EqOn (markovGeneratorStaircase X f Pf ω)
        (fun _ : ℝ => markovGenerator f Pf (X k ω)) (Set.uIoo (k : ℝ) (k + 1)) := by
      intro t ht
      have hle : (k : ℝ) ≤ (k : ℝ) + 1 := le_add_of_nonneg_right (by norm_num)
      have ht' : t ∈ Set.Ioo (k : ℝ) (k + 1) := by
        simpa [Set.uIoo_of_le hle] using ht
      simp only [markovGeneratorStaircase]
      rw [Nat.floor_eq_on_Ico k t ⟨le_of_lt ht'.1, ht'.2⟩]
    have hInt : IntervalIntegrable
        (fun _ : ℝ => markovGenerator f Pf (X k ω)) volume (k : ℝ) (k + 1) :=
      intervalIntegrable_const
    exact hInt.congr_uIoo hEq.symm
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (f := markovGeneratorStaircase X f Pf ω) (μ := volume)
    (a := fun k : ℕ => (k : ℝ)) (n := n) (fun k hk => by
      simpa only [Nat.cast_add, Nat.cast_one] using hIntStep k)
  calc
    (∫ t in (0 : ℝ)..(n : ℝ), markovGeneratorStaircase X f Pf ω t) =
        ∑ k ∈ Finset.range n,
          ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ),
            markovGeneratorStaircase X f Pf ω t := by
          simpa only [Nat.cast_zero] using hsum.symm
    _ = ∑ k ∈ Finset.range n, markovGenerator f Pf (X k ω) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hEq : Set.EqOn (markovGeneratorStaircase X f Pf ω)
          (fun _ : ℝ => markovGenerator f Pf (X k ω))
          (Set.uIoo (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
        intro t ht
        have hle : (k : ℝ) ≤ (k : ℝ) + 1 := le_add_of_nonneg_right (by norm_num)
        have ht' : t ∈ Set.Ioo (k : ℝ) (k + 1) := by
          simpa [Set.uIoo_of_le hle] using ht
        simp only [markovGeneratorStaircase]
        rw [Nat.floor_eq_on_Ico k t ⟨le_of_lt ht'.1, ht'.2⟩]
      rw [intervalIntegral.integral_congr_uIoo hEq]
      simp

/-- The last displayed decomposition in the source: the value `f(Xₙ)` is the
initial value, plus the compensated martingale, plus the integrated staircase
generator. -/
theorem markovGenerator_doobDecomposition
    (X : ℕ → Ω → E) (f Pf : E → ℝ) (n : ℕ) (ω : Ω) :
    f (X n ω) = f (X 0 ω) + markovGeneratorCompensated X f Pf n ω +
      (∫ t in (0 : ℝ)..(n : ℝ), markovGeneratorStaircase X f Pf ω t) := by
  rw [markovGeneratorStaircase_intervalIntegral]
  simp only [markovGeneratorCompensated]
  simp only [markovGenerator]
  ring

/-- The source's algebraic identity: the compensated process is the sum of
the centered one-step increments. -/
theorem markovGeneratorCompensated_eq_sum_centered
    (X : ℕ → Ω → E) (f Pf : E → ℝ) (n : ℕ) :
    markovGeneratorCompensated X f Pf n =
      fun ω => ∑ k ∈ Finset.range n, markovCenteredIncrement X f Pf k ω := by
  funext ω
  induction n with
  | zero => simp [markovGeneratorCompensated]
  | succ n ih =>
      simp only [markovGeneratorCompensated, markovGenerator,
        markovCenteredIncrement] at ih ⊢
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [Pi.sub_apply] at ih ⊢
      rw [← ih]
      simp only [sub_eq_add_neg]
      abel_nf

private theorem markovGeneratorCompensated_integrable
    (μ : Measure Ω) (X : ℕ → Ω → E) (f Pf : E → ℝ)
    (hFint : ∀ n, Integrable (fun ω => f (X n ω)) μ)
    (hPfint : ∀ n, Integrable (fun ω => Pf (X n ω)) μ) :
    ∀ n, Integrable (markovGeneratorCompensated X f Pf n) μ := by
  intro n
  rw [markovGeneratorCompensated_eq_sum_centered]
  apply integrable_finsetSum
  intro k hk
  have hkF : Integrable (fun ω => f (X (k + 1) ω)) μ := hFint (k + 1)
  have hkPf : Integrable (fun ω => Pf (X k ω)) μ := hPfint k
  exact hkF.sub hkPf

private theorem markovGeneratorCompensated_stronglyAdapted
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → E) (f Pf : E → ℝ)
    (hFadapt : StronglyAdapted ℱ (fun n ω => f (X n ω)))
    (hPfadapt : StronglyAdapted ℱ (fun n ω => Pf (X n ω))) :
    StronglyAdapted ℱ (markovGeneratorCompensated X f Pf) := by
  intro n
  rw [markovGeneratorCompensated_eq_sum_centered]
  have hsum : StronglyMeasurable[ℱ n]
      (∑ k ∈ Finset.range n,
        fun ω => markovCenteredIncrement X f Pf k ω) := by
    refine Finset.stronglyMeasurable_sum _ fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hkSucc : k + 1 ≤ n := Nat.succ_le_of_lt hk
    have hNext : StronglyMeasurable[ℱ n] (fun ω => f (X (k + 1) ω)) :=
      (hFadapt (k + 1)).mono (ℱ.mono hkSucc)
    have hPrev : StronglyMeasurable[ℱ n] (fun ω => Pf (X k ω)) :=
      (hPfadapt k).mono (ℱ.mono (Nat.le_of_lt hk))
    exact hNext.sub hPrev
  have hsumApply :
      (∑ k ∈ Finset.range n,
        fun ω => markovCenteredIncrement X f Pf k ω) =
        (fun ω => ∑ k ∈ Finset.range n,
          markovCenteredIncrement X f Pf k ω) := by
    funext ω
    exact Finset.sum_apply ω (Finset.range n) fun k ω =>
      markovCenteredIncrement X f Pf k ω
  rw [← hsumApply]
  exact hsum

/-- The compensated process is a martingale under the one-step conditional
expectation identity of a Markov chain.  This is the main construction in
`mark-mart`, before the harmonic/subharmonic/superharmonic consequences.
The abstract interface states measurability of `Pf` explicitly, so the
compensator is adapted at every point; in a concrete Markov kernel this is
provided by measurability of the kernel integral. Integrability of `Pf(Xₙ)` is
derived from integrability of `f(Xₙ₊₁)` and the weak Markov identity. -/
theorem markovGeneratorCompensated_isMartingale
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    [MeasurableSpace E]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → E) (f Pf : E → ℝ)
    (hXadapt : ∀ n, Measurable[ℱ n] (X n))
    (hfMeas : Measurable f) (hPfMeas : Measurable Pf)
    (hFint : ∀ n, Integrable (fun ω => f (X n ω)) μ)
    (hWeakMarkov : ∀ n,
      μ[fun ω => f (X (n + 1) ω) | ℱ n] =ᵐ[μ]
        fun ω => Pf (X n ω)) :
    Martingale (markovGeneratorCompensated X f Pf) ℱ μ := by
  let M := markovGeneratorCompensated X f Pf
  let Z := markovCenteredIncrement X f Pf
  have hFadapt : StronglyAdapted ℱ (fun n ω => f (X n ω)) := by
    intro n
    exact (hfMeas.comp (hXadapt n)).stronglyMeasurable
  have hPfadapt : StronglyAdapted ℱ (fun n ω => Pf (X n ω)) := by
    intro n
    exact (hPfMeas.comp (hXadapt n)).stronglyMeasurable
  have hPfint : ∀ n, Integrable (fun ω => Pf (X n ω)) μ := by
    intro n
    have hCE : Integrable
        (μ[fun ω => f (X (n + 1) ω) | ℱ n]) μ := integrable_condExp
    exact hCE.congr (hWeakMarkov n)
  have hMint : ∀ n, Integrable (M n) μ := by
    intro n
    exact markovGeneratorCompensated_integrable μ X f Pf hFint hPfint n
  have hMadapt : StronglyAdapted ℱ M :=
    markovGeneratorCompensated_stronglyAdapted ℱ X f Pf hFadapt hPfadapt
  have hZint (n : ℕ) : Integrable (Z n) μ :=
    (hFint (n + 1)).sub (hPfint n)
  have hZcond (n : ℕ) : μ[Z n | ℱ n] =ᵐ[μ] 0 := by
    have hSub := condExp_sub (hFint (n + 1)) (hPfint n) (ℱ n)
    have hPast : μ[fun ω => Pf (X n ω) | ℱ n] =ᵐ[μ]
        fun ω => Pf (X n ω) :=
      Filter.Eventually.of_forall fun ω =>
        congrFun (condExp_of_stronglyMeasurable (ℱ.le n) (hPfadapt n)
          (hPfint n)) ω
    calc
      μ[Z n | ℱ n] =ᵐ[μ]
          μ[(fun ω => f (X (n + 1) ω)) - (fun ω => Pf (X n ω)) | ℱ n] := by
            rfl
      _ =ᵐ[μ] μ[fun ω => f (X (n + 1) ω) | ℱ n] -
          μ[fun ω => Pf (X n ω) | ℱ n] := hSub
      _ =ᵐ[μ] 0 := by
            filter_upwards [hWeakMarkov n, hPast] with ω hMarkov hPastω
            simp [hMarkov, hPastω]
  have hStep (n : ℕ) : M (n + 1) = fun ω => M n ω + Z n ω := by
    change markovGeneratorCompensated X f Pf (n + 1) =
      fun ω => markovGeneratorCompensated X f Pf n ω +
        markovCenteredIncrement X f Pf n ω
    funext ω
    simp only [markovGeneratorCompensated, markovGenerator,
      markovCenteredIncrement, Finset.sum_range_succ]
    simp only [Pi.sub_apply]
    ring_nf
  have hMcond (n : ℕ) : M n =ᵐ[μ] μ[M (n + 1) | ℱ n] := by
    have hAdd := condExp_add (hMint n) (hZint n) (ℱ n)
    have hMself : μ[M n | ℱ n] =ᵐ[μ] M n :=
      Filter.Eventually.of_forall fun ω =>
        congrFun (condExp_of_stronglyMeasurable (ℱ.le n) (hMadapt n)
          (hMint n)) ω
    calc
      M n =ᵐ[μ] μ[M n + Z n | ℱ n] := by
        filter_upwards [hAdd, hMself, hZcond n] with ω hAddω hSelfω hZω
        have hAddω' : μ[M n + Z n | ℱ n] ω =
            μ[M n | ℱ n] ω + μ[Z n | ℱ n] ω := by
          simpa only [Pi.add_apply] using hAddω
        rw [hAddω', hSelfω, hZω]
        simp
      _ =ᵐ[μ] μ[M (n + 1) | ℱ n] := by
        apply condExp_congr_ae
        filter_upwards [] with ω
        exact congrFun (hStep n).symm ω
  exact martingale_nat hMadapt hMint hMcond

/-- The source's harmonic consequence: `f(Xₙ)` is a martingale when
`P f = f`. -/
theorem markov_harmonic_isMartingale
    (μ : Measure Ω) [IsFiniteMeasure μ] [MeasurableSpace E]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → E) (f Pf : E → ℝ)
    (hXadapt : ∀ n, Measurable[ℱ n] (X n))
    (hfMeas : Measurable f)
    (hFint : ∀ n, Integrable (fun ω => f (X n ω)) μ)
    (hWeakMarkov : ∀ n,
      μ[fun ω => f (X (n + 1) ω) | ℱ n] =ᵐ[μ]
        fun ω => Pf (X n ω))
    (hHarmonic : ∀ x, Pf x = f x) :
    Martingale (fun n ω => f (X n ω)) ℱ μ := by
  apply martingale_nat
    (fun n => (hfMeas.comp (hXadapt n)).stronglyMeasurable) hFint
  intro n
  filter_upwards [hWeakMarkov n] with ω hw
  change f (X n ω) = μ[fun ω => f (X (n + 1) ω) | ℱ n] ω
  rw [hw, hHarmonic]

/-- The source's subharmonic consequence: `f(Xₙ)` is a submartingale when
`f ≤ P f`. -/
theorem markov_subharmonic_isSubmartingale
    (μ : Measure Ω) [IsFiniteMeasure μ] [MeasurableSpace E]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → E) (f Pf : E → ℝ)
    (hXadapt : ∀ n, Measurable[ℱ n] (X n))
    (hfMeas : Measurable f)
    (hFint : ∀ n, Integrable (fun ω => f (X n ω)) μ)
    (hWeakMarkov : ∀ n,
      μ[fun ω => f (X (n + 1) ω) | ℱ n] =ᵐ[μ]
        fun ω => Pf (X n ω))
    (hSubharmonic : ∀ x, f x ≤ Pf x) :
    Submartingale (fun n ω => f (X n ω)) ℱ μ := by
  apply submartingale_nat
    (fun n => (hfMeas.comp (hXadapt n)).stronglyMeasurable) hFint
  intro n
  filter_upwards [hWeakMarkov n] with ω hw
  change f (X n ω) ≤ μ[fun ω => f (X (n + 1) ω) | ℱ n] ω
  rw [hw]
  exact hSubharmonic (X n ω)

/-- The source's superharmonic consequence: `f(Xₙ)` is a supermartingale when
`P f ≤ f`. -/
theorem markov_superharmonic_isSupermartingale
    (μ : Measure Ω) [IsFiniteMeasure μ] [MeasurableSpace E]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → E) (f Pf : E → ℝ)
    (hXadapt : ∀ n, Measurable[ℱ n] (X n))
    (hfMeas : Measurable f)
    (hFint : ∀ n, Integrable (fun ω => f (X n ω)) μ)
    (hWeakMarkov : ∀ n,
      μ[fun ω => f (X (n + 1) ω) | ℱ n] =ᵐ[μ]
        fun ω => Pf (X n ω))
    (hSuperharmonic : ∀ x, Pf x ≤ f x) :
    Supermartingale (fun n ω => f (X n ω)) ℱ μ := by
  apply supermartingale_nat
    (fun n => (hfMeas.comp (hXadapt n)).stronglyMeasurable) hFint
  intro n
  filter_upwards [hWeakMarkov n] with ω hw
  change μ[fun ω => f (X (n + 1) ω) | ℱ n] ω ≤ f (X n ω)
  rw [hw]
  exact hSuperharmonic (X n ω)

end ProSto.Markov
