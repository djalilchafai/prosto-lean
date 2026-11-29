import ProSto.Brownian.EnglishBrownianContinuityClauses

/-! Deterministic-time modifications preserve the filtered identities when
adaptedness is proved separately. No indistinguishability or continuity of the
modified process is inferred. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {B X : ℝ≥0 → Ω → Fin d → ℝ}

theorem englishFilteredBrownian_bare_of_fixed_time_modification
    (hB : IsSourceFilteredBrownian d P F B) (hX : ∀ t, Measurable[F t] (X t))
    (he : ∀ t, X t =ᵐ[P] B t) : IsEnglishFilteredBrownianBare d P F X := by
  refine ⟨hX,?_,?_,?_⟩
  · exact (he 0).trans hB.zero_ae
  · intro s t hst
    exact (hB.increment_law s t hst).congr ((he t).sub (he s))
  · intro s t hst
    have hi : @IndepFun Ω (Fin d → ℝ) Ω mΩ inferInstance (F s)
        (fun ω => B t ω-B s ω) id P := by
      change Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance)
        (MeasurableSpace.comap id (F s)) P
      simpa only [MeasurableSpace.comap_id] using hB.increment_indep s t hst
    have hj := hi.congr ((he t).sub (he s)).symm .rfl
    have hk : Indep (MeasurableSpace.comap (X t-X s) inferInstance)
        (MeasurableSpace.comap id (F s)) P := hj
    change Indep (MeasurableSpace.comap (X t-X s) inferInstance) (F s) P
    simpa only [MeasurableSpace.comap_id] using hk

theorem englishFilteredBrownian_fourier_of_fixed_time_modification
    (hB : IsSourceFilteredBrownian d P F B) (hX : ∀ t, Measurable[F t] (X t))
    (he : ∀ t, X t =ᵐ[P] B t) (freq : Fin d → ℝ) :
    Martingale (sourceBrownianFourierExponential X freq) F P := by
  have hb : IsSourceFilteredBrownianFromStart d P F B :=
    ⟨hB.adapted,hB.continuous_ae,hB.increment_law,hB.increment_indep⟩
  apply (sourceBrownian_fourier_exponential_martingale hb freq).congr
  · intro t
    have hg : Measurable (fun x : Fin d → ℝ => Complex.exp
        ((sourceBrownianDot freq x : ℂ)*Complex.I+
          ((sourceBrownianFrequencySquare freq*(t:ℝ)/2:ℝ):ℂ))) := by
      unfold sourceBrownianDot
      fun_prop
    exact (hg.comp (hX t)).stronglyMeasurable
  · intro t
    filter_upwards [he t] with ω hω
    simp only [sourceBrownianFourierExponential,hω]

theorem englishFilteredBrownian_laplace_of_fixed_time_modification
    (hB : IsSourceFilteredBrownian d P F B) (hX : ∀ t, Measurable[F t] (X t))
    (he : ∀ t, X t =ᵐ[P] B t) (freq : Fin d → ℝ) :
    Martingale (sourceBrownianLaplaceExponential X freq) F P := by
  have hb : IsSourceFilteredBrownianFromStart d P F B :=
    ⟨hB.adapted,hB.continuous_ae,hB.increment_law,hB.increment_indep⟩
  apply (sourceBrownian_laplace_exponential_martingale hb hB.zero_ae freq).congr
  · intro t
    have hg : Measurable (fun x : Fin d → ℝ => Real.exp
        (sourceBrownianDot freq x-sourceBrownianFrequencySquare freq*(t:ℝ)/2)) := by
      unfold sourceBrownianDot
      fun_prop
    exact (hg.comp (hX t)).stronglyMeasurable
  · intro t
    filter_upwards [he t] with ω hω
    simp only [sourceBrownianLaplaceExponential,hω]

end ProSto.Brownian
