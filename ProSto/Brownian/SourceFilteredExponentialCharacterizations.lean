import ProSto.Brownian.SourceFrenchBrownianFourierCharacterization

/-! The Fourier and Laplace exponential martingale criteria for a supplied
filtration, `ch-brownien.tex` lines 394–406. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ProSto.Brownian

/-- At a single frequency, the conditional Fourier identity is equivalent to
the compensated complex exponential being a martingale. -/
theorem conditional_fourier_frequency_iff_martingale
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → Fin d → ℝ) (ha : ∀ t, Measurable[F t] (B t))
    (freq : Fin d → ℝ) :
    (∀ s t : ℝ≥0, s < t →
      P[(fun ω => Complex.exp ((sourceBrownianDot freq (B t ω - B s ω) : ℂ) * Complex.I))
        | F s] =ᵐ[P] fun _ => Complex.exp
          (-((((t : ℝ) - (s : ℝ)) * sourceBrownianFrequencySquare freq / 2 : ℝ) : ℂ))) ↔
    Martingale (sourceBrownianFourierExponential B freq) F P := by
  constructor
  · intro h
    have hm (t : ℝ≥0) : Measurable (B t) := (ha t).mono (F.le _) le_rfl
    have hdot : Measurable (sourceBrownianDot freq) := by unfold sourceBrownianDot; fun_prop
    have hadapt (t : ℝ≥0) : StronglyMeasurable[F t] (sourceBrownianFourierExponential B freq t) := by
      have hb := hdot.comp (ha t)
      apply Measurable.stronglyMeasurable
      unfold sourceBrownianFourierExponential
      fun_prop
    have hint := sourceBrownian_fourier_exponential_integrable (P := P) hm freq
    refine ⟨hadapt, fun s t hst => ?_⟩
    rcases hst.eq_or_lt with rfl | hst
    · exact Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable (F.le _) (hadapt _) (hint _))
    let U := fun ω => Complex.exp ((sourceBrownianDot freq (B t ω - B s ω) : ℂ) * Complex.I)
    let H := fun ω => Complex.exp ((sourceBrownianDot freq (B s ω) : ℂ) * Complex.I +
      ((sourceBrownianFrequencySquare freq * (t : ℝ) / 2 : ℝ) : ℂ))
    have hH : StronglyMeasurable[F s] H := by
      have hs := hdot.comp (ha s)
      apply Measurable.stronglyMeasurable
      dsimp [H]
      fun_prop
    have hU : Integrable U P := by
      apply Integrable.mono' (integrable_const (1 : ℝ))
      · have hts := hdot.comp ((hm t).sub (hm s))
        exact (show Measurable U by dsimp [U]; fun_prop).aestronglyMeasurable
      · filter_upwards with ω
        simp [U, Complex.norm_exp]
    have he : (fun ω => H ω * U ω) = sourceBrownianFourierExponential B freq t := by
      funext ω
      dsimp [H, U, sourceBrownianFourierExponential]
      rw [← Complex.exp_add, sourceBrownianDot_sub]
      congr 1
      push_cast
      ring
    have hp := condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) hH
      (show Integrable (fun ω => H ω * U ω) P by rw [he]; exact hint t) hU
    change P[(fun ω => H ω * U ω) | F s] =ᵐ[P] fun ω => H ω * P[U | F s] ω at hp
    rw [he] at hp
    filter_upwards [hp, h s t hst] with ω hpω hc
    change P[U | F s] ω = _ at hc
    rw [hpω, hc]
    dsimp [H, sourceBrownianFourierExponential]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  · exact fun h s t hst => source_fourier_martingale_conditional P F B ha freq h s t hst.le

/-- The equivalence of clauses (iii) and (iv), with all frequencies quantified. -/
theorem conditional_fourier_iff_exponential_martingales
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → Fin d → ℝ) (ha : ∀ t, Measurable[F t] (B t)) :
    sourceBrownianConditionalFourierCondition P F B ↔
      ∀ freq, Martingale (sourceBrownianFourierExponential B freq) F P := by
  constructor
  · exact fun h freq => (conditional_fourier_frequency_iff_martingale P F B ha freq).mp
      (fun s t hs => h s t hs freq)
  · exact fun h s t hs freq =>
      (conditional_fourier_frequency_iff_martingale P F B ha freq).mpr (h freq) s t hs

/-- The conditional Laplace transform determines the single-increment
Gaussian law and independence from the specified sigma-algebra. -/
theorem gaussian_increment_independent_iff_conditional_laplace
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (m : MeasurableSpace Ω) (hm : m ≤ mΩ) (D : Ω → Fin d → ℝ) (hD : Measurable[mΩ] D)
    (v : ℝ≥0) :
    (HasLaw D (sourceBrownianGaussian d v) P ∧
      Indep (MeasurableSpace.comap D inferInstance) m P) ↔
    ∀ freq : Fin d → ℝ, Integrable (fun ω => Real.exp (sourceBrownianDot freq (D ω))) P ∧
      P[(fun ω => Real.exp (sourceBrownianDot freq (D ω))) | m] =ᵐ[P]
        fun _ => Real.exp ((v : ℝ) * sourceBrownianFrequencySquare freq / 2) := by
  let : MeasurableSpace Ω := mΩ
  constructor
  · rintro ⟨hLaw, hi⟩ freq
    let g := fun x => Real.exp (sourceBrownianDot freq x)
    have hg : Measurable g := by unfold g sourceBrownianDot; fun_prop
    refine ⟨hLaw.integrable_comp (sourceBrownianGaussian_dot_exp_integrable freq v), ?_⟩
    have hc := condExp_indep_eq hD.comap_le hm ((hg.comp (comap_measurable D)).stronglyMeasurable) hi
    have he := hLaw.integral_comp (f := g) hg.aestronglyMeasurable
    change (∫ ω, g (D ω) ∂P) = _ at he
    simpa only [Function.comp_def, he, g, sourceBrownianGaussian_laplace_integral] using hc
  · intro h
    exact source_conditional_laplace_law_independent P m hm D hD v (fun r => (h r).1) (fun r => (h r).2)

/-- In an arbitrary supplied filtration, a continuous zero-start process is
filtered Brownian exactly when it is adapted and satisfies any of the four
source clauses on Gaussian increments, Fourier tests, or exponential martingales. -/
theorem filteredBrownian_exponential_characterizations
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → Fin d → ℝ)
    (h0 : ∀ᵐ ω ∂P, B 0 ω = 0) (hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω)) :
    let adapted := ∀ t, Measurable[F t] (B t)
    List.TFAE [IsSourceFilteredBrownian d P F B,
      adapted ∧ sourceBrownianPastIncrementCondition P F B,
      adapted ∧ sourceBrownianConditionalFourierCondition P F B,
      adapted ∧ ∀ freq, Martingale (sourceBrownianFourierExponential B freq) F P,
      adapted ∧ ∀ freq, Martingale (sourceBrownianLaplaceExponential B freq) F P] := by
  dsimp only
  tfae_have 1 ↔ 2 := by
    exact ⟨fun h => ⟨h.adapted, fun s t hs => ⟨h.increment_law s t hs, h.increment_indep s t hs⟩⟩,
      fun ⟨ha, h⟩ => ⟨ha, hc, h0, fun s t hs => (h s t hs).1, fun s t hs => (h s t hs).2⟩⟩
  tfae_have 2 ↔ 3 := by
    constructor <;> rintro ⟨ha, h⟩ <;> refine ⟨ha, fun s t hst => ?_⟩
    · have hm r := (ha r).mono (F.le r) le_rfl
      have htest := (gaussian_increment_independent_iff_conditional_fourier P (F s) (F.le s)
        (fun ω => B t ω - B s ω) ((hm t).sub (hm s)) (t-s)).mp (h s t hst)
      simpa only [NNReal.coe_sub hst.le] using htest
    · have hm r := (ha r).mono (F.le r) le_rfl
      apply (gaussian_increment_independent_iff_conditional_fourier P (F s) (F.le s)
        (fun ω => B t ω - B s ω) ((hm t).sub (hm s)) (t-s)).mpr
      simpa only [NNReal.coe_sub hst.le] using h s t hst
  tfae_have 3 ↔ 4 := by
    exact ⟨fun ⟨ha, h⟩ => ⟨ha, (conditional_fourier_iff_exponential_martingales P F B ha).mp h⟩,
      fun ⟨ha, h⟩ => ⟨ha, (conditional_fourier_iff_exponential_martingales P F B ha).mpr h⟩⟩
  tfae_have 2 ↔ 5 := by
    constructor
    · rintro ⟨ha, h⟩
      have hB : IsSourceFilteredBrownianFromStart d P F B :=
        ⟨ha, hc, fun s t hs => (h s t hs).1, fun s t hs => (h s t hs).2⟩
      exact ⟨ha, sourceBrownian_laplace_exponential_martingale hB h0⟩
    · rintro ⟨ha, h⟩
      refine ⟨ha, fun s t hs => ?_⟩
      have hm r := (ha r).mono (F.le r) le_rfl
      apply (gaussian_increment_independent_iff_conditional_laplace P (F s) (F.le s)
        (fun ω => B t ω - B s ω) ((hm t).sub (hm s)) (t-s)).mpr
      intro freq
      simpa only [NNReal.coe_sub hs.le] using
        source_laplace_martingale_conditional P F B ha h freq s t hs.le
  tfae_finish

/-- For an adapted source process the Fourier and Laplace families of
compensated exponentials characterize one another in the same filtration. -/
theorem fourier_exponential_martingales_iff_laplace_exponential_martingales
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → Fin d → ℝ)
    (ha : ∀ t, Measurable[F t] (B t)) (h0 : ∀ᵐ ω ∂P, B 0 ω = 0)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω)) :
    (∀ freq, Martingale (sourceBrownianFourierExponential B freq) F P) ↔
      ∀ freq, Martingale (sourceBrownianLaplaceExponential B freq) F P := by
  have h := (filteredBrownian_exponential_characterizations P F B h0 hc).out 4 5
  exact ⟨fun hM => (h.mp ⟨ha, hM⟩).2, fun hN => (h.mpr ⟨ha, hN⟩).2⟩

end ProSto.Brownian
