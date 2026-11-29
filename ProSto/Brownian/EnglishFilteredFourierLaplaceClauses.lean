import ProSto.Brownian.SourceFilteredExponentialCharacterizations
import ProSto.Brownian.EnglishBrownianContinuityClauses
import ProSto.Brownian.EnglishBrownianInitialSourceResolution

/-! The English natural-filtration theorem, and the exact bare reading of
the four filtered clauses in the English definition omitting continuity. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
  (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → Fin d → ℝ)

theorem englishBrownian_natural_filtration_history
    (hm : ∀ t, Measurable (B t)) (t : ℝ≥0) :
    Filtration.natural B (fun r => (hm r).stronglyMeasurable) t =
      MeasurableSpace.comap (fun ω (s : Iic t) => B s.1 ω) inferInstance :=
  Filtration.natural_eq_comap _ _ _

theorem englishBrownian_fourier_laplace_characterizations
    (hm : ∀ t, Measurable (B t)) (h0 : ∀ᵐ ω ∂P, B 0 ω=0)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω)) :
    let G := Filtration.natural B (fun t => (hm t).stronglyMeasurable)
    List.TFAE [IsEnglishSourceBrownian d P B, sourceBrownianPastIncrementCondition P G B,
      sourceBrownianConditionalFourierCondition P G B,
      ∀ u, Martingale (sourceBrownianFourierExponential B u) G P,
      ∀ u, Martingale (sourceBrownianLaplaceExponential B u) G P] := by
  have he : IsEnglishSourceBrownian d P B ↔ IsFrenchSourceBrownian d P B :=
    ⟨fun h => h.isFrench_of_deterministic_initial 0 h0,fun h => h.toIsEnglishSourceBrownian⟩
  rw [propext he]
  exact frenchBrownian_fourier_laplace_characterizations P B hm h0 hc

private theorem bare_laplace_forward (hB : IsEnglishFilteredBrownianBare d P F B) (u : Fin d → ℝ) :
    Martingale (sourceBrownianLaplaceExponential B u) F P := by
  have hm t := (hB.adapted t).mono (F.le t) le_rfl
  have hg : Measurable (sourceBrownianDot u) := by unfold sourceBrownianDot;fun_prop
  have hinc (s t : ℝ≥0) (hst : s < t) :=
    (gaussian_increment_independent_iff_conditional_laplace P (F s) (F.le s)
      (fun ω => B t ω-B s ω) ((hm t).sub (hm s)) (t-s)).mp
      ⟨hB.increment_law s t hst,hB.increment_indep s t hst⟩ u
  have hi (t : ℝ≥0) : Integrable (fun ω => Real.exp (sourceBrownianDot u (B t ω))) P := by
    rcases (bot_le : (0 : ℝ≥0) ≤ t).eq_or_lt with rfl | ht
    · exact (integrable_const (Real.exp (sourceBrownianDot u 0))).congr
        (hB.zero_ae.mono fun ω he => by simp [he])
    · exact (hinc 0 t ht).1.congr (hB.zero_ae.mono fun ω he => by simp [he])
  have hint (t : ℝ≥0) : Integrable (sourceBrownianLaplaceExponential B u t) P := by
    apply ((hi t).const_mul (Real.exp (-sourceBrownianFrequencySquare u*(t:ℝ)/2))).congr
    filter_upwards with ω
    unfold sourceBrownianLaplaceExponential
    rw [← Real.exp_add];congr 1;ring
  refine ⟨fun r => ?_,fun s t hst => ?_⟩
  · have hh := hg.comp (hB.adapted r)
    apply Measurable.stronglyMeasurable
    unfold sourceBrownianLaplaceExponential;fun_prop
  · rcases hst.eq_or_lt with rfl | hst
    · exact Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable (F.le s)
        (by have hh := hg.comp (hB.adapted s);apply Measurable.stronglyMeasurable;unfold sourceBrownianLaplaceExponential;fun_prop) (hint s))
    let H := fun ω => Real.exp (sourceBrownianDot u (B s ω)-sourceBrownianFrequencySquare u*(t:ℝ)/2)
    let U := fun ω => Real.exp (sourceBrownianDot u (B t ω-B s ω))
    have hH : StronglyMeasurable[F s] H := by
      have hh := hg.comp (hB.adapted s)
      apply Measurable.stronglyMeasurable;unfold H;fun_prop
    have he : (fun ω => H ω*U ω)=sourceBrownianLaplaceExponential B u t := by
      funext ω;dsimp [H,U,sourceBrownianLaplaceExponential]
      rw [← Real.exp_add,sourceBrownianDot_sub];congr 1;ring
    have hp : Integrable (fun ω => H ω*U ω) P := he.symm ▸ hint t
    have hU : Integrable U P := (hinc s t hst).1
    have hPull := condExp_mul_of_stronglyMeasurable_left hH hp hU
    change P[(fun ω => H ω*U ω) | F s] =ᵐ[P] (fun ω => H ω*P[U | F s] ω) at hPull
    rw [he] at hPull
    filter_upwards [hPull,(hinc s t hst).2] with ω hp hc
    rw [hp];change H ω*P[fun x => Real.exp (sourceBrownianDot u (B t x-B s x)) | F s] ω = _
    rw [hc];dsimp [H,sourceBrownianLaplaceExponential]
    rw [← Real.exp_add,NNReal.coe_sub hst.le];congr 1;ring

theorem englishFilteredBrownian_bare_exponential_characterizations (h0 : ∀ᵐ ω ∂P, B 0 ω=0) :
    let adapted := ∀ t, Measurable[F t] (B t)
    List.TFAE [IsEnglishFilteredBrownianBare d P F B,
      adapted ∧ sourceBrownianPastIncrementCondition P F B,
      adapted ∧ sourceBrownianConditionalFourierCondition P F B,
      adapted ∧ ∀ u, Martingale (sourceBrownianFourierExponential B u) F P,
      adapted ∧ ∀ u, Martingale (sourceBrownianLaplaceExponential B u) F P] := by
  dsimp only
  tfae_have 1 ↔ 2 :=
    ⟨fun h => ⟨h.adapted,fun s t hs => ⟨h.increment_law s t hs,h.increment_indep s t hs⟩⟩,
      fun ⟨ha,h⟩ => ⟨ha,h0,fun s t hs => (h s t hs).1,fun s t hs => (h s t hs).2⟩⟩
  tfae_have 2 ↔ 3 := by
    constructor <;> rintro ⟨ha,h⟩ <;> refine ⟨ha,fun s t hst => ?_⟩
    · have hm r := (ha r).mono (F.le r) le_rfl
      simpa only [NNReal.coe_sub hst.le] using (gaussian_increment_independent_iff_conditional_fourier P (F s) (F.le s)
        (fun ω => B t ω - B s ω) ((hm t).sub (hm s)) (t-s)).mp (h s t hst)
    · have hm r := (ha r).mono (F.le r) le_rfl
      apply (gaussian_increment_independent_iff_conditional_fourier P (F s) (F.le s) (fun ω => B t ω - B s ω) ((hm t).sub (hm s)) (t-s)).mpr
      simpa only [NNReal.coe_sub hst.le] using h s t hst
  tfae_have 3 ↔ 4 :=
    ⟨fun ⟨ha,h⟩ => ⟨ha,(conditional_fourier_iff_exponential_martingales P F B ha).mp h⟩,
      fun ⟨ha,h⟩ => ⟨ha,(conditional_fourier_iff_exponential_martingales P F B ha).mpr h⟩⟩
  tfae_have 1 → 5 := fun h => ⟨h.adapted,bare_laplace_forward P F B h⟩
  tfae_have 5 → 2 := by
    rintro ⟨ha,h⟩
    refine ⟨ha,fun s t hs => ?_⟩
    have hm r := (ha r).mono (F.le r) le_rfl
    apply (gaussian_increment_independent_iff_conditional_laplace P (F s) (F.le s) (fun ω => B t ω - B s ω) ((hm t).sub (hm s)) (t-s)).mpr
    intro u
    simpa only [NNReal.coe_sub hs.le] using source_laplace_martingale_conditional P F B ha h u s t hs.le
  tfae_finish

end ProSto.Brownian
