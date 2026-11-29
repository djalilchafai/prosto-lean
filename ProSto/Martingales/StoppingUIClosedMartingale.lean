import ProSto.Martingales.StoppingUIInfiniteAtom

/-!
# Integrability and closure for the stopped UI martingale

Source: `ch-martingales.tex:2372–2390`. The source sums the conditional
absolute-integral estimates on `{T=n}` and the terminal identity on
`{T=∞}`. This module begins that assembly. The `marfer` representation
`E(M∞ | ℱₙ)=Mₙ` and measurability of the stopped candidate in `F_T` are
explicit interfaces; integrability of the stopped candidate is proved below,
not assumed.
-/

open MeasureTheory
open scoped ENNReal

namespace ProSto.Martingales

private def stoppingUIClosedAtom {Ω : Type*}
    (T : Ω → WithTop ℕ) (A : Set Ω) (k : WithTop ℕ) : Set Ω :=
  A ∩ {ω | T ω = k}

private theorem stoppingUIClosedTopMeasurable
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (T : Ω → WithTop ℕ)
    (hT : IsStoppingTime ℱ T) : MeasurableSet {ω | T ω = ⊤} := by
  have hEq : {ω | T ω = ⊤} = ⋂ n : ℕ, {ω | (n : WithTop ℕ) ≤ T ω} := by
    ext ω
    cases hω : T ω with
    | top => simp [hω]
    | coe n =>
        simp only [Set.mem_iInter, Set.mem_ofPred_eq]
        rw [hω]
        simp only [WithTop.coe_ne_top]
        constructor
        · intro h
          cases h
        · intro h
          have hn := h (n + 1)
          exact Nat.not_succ_le_self n (WithTop.coe_le_coe.mp hn)
  rw [hEq]
  exact MeasurableSet.iInter fun n => (ℱ.le n) _ (hT.measurableSet_ge n)

private theorem stoppingUIClosedAtom_measurable
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (T : Ω → WithTop ℕ)
    (hT : IsStoppingTime ℱ T) (A : Set Ω)
    (hA : MeasurableSet A) (k : WithTop ℕ) :
    MeasurableSet (stoppingUIClosedAtom T A k) := by
  cases k with
  | top => exact hA.inter (stoppingUIClosedTopMeasurable ℱ T hT)
  | coe n => exact hA.inter ((ℱ.le n) _ (hT.measurableSet_eq n))

private theorem stoppingUIClosedAtom_iUnion
    {Ω : Type*} (T : Ω → WithTop ℕ) (A : Set Ω) :
    (⋃ k : WithTop ℕ, stoppingUIClosedAtom T A k) = A := by
  ext ω
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp h
    exact hk.1
  · intro hA
    exact Set.mem_iUnion.mpr ⟨T ω, hA, rfl⟩

private theorem stoppingUIClosedAtom_pairwiseDisjoint
    {Ω : Type*} (T : Ω → WithTop ℕ) (A : Set Ω) :
    Pairwise (fun i j => Disjoint
      (stoppingUIClosedAtom T A i) (stoppingUIClosedAtom T A j)) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro ω hi hj
  exact hij (hi.2.symm.trans hj.2)

private theorem stoppingUIClosedAtom_lintegral_decomposition
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (T : Ω → WithTop ℕ) (hT : IsStoppingTime ℱ T)
    (A : Set Ω) (hA : MeasurableSet A) (f : Ω → ℝ≥0∞) :
    ∫⁻ ω in A, f ω ∂μ =
      ∑' k : WithTop ℕ, ∫⁻ ω in stoppingUIClosedAtom T A k, f ω ∂μ := by
  have hMeas : ∀ k, MeasurableSet (stoppingUIClosedAtom T A k) :=
    fun k => stoppingUIClosedAtom_measurable ℱ T hT A hA k
  have hDisj := stoppingUIClosedAtom_pairwiseDisjoint T A
  have hUnion := stoppingUIClosedAtom_iUnion T A
  have hRestrict : μ.restrict A = μ.restrict (⋃ k : WithTop ℕ,
      stoppingUIClosedAtom T A k) :=
    congrArg (fun s : Set Ω => μ.restrict s) hUnion.symm
  calc
    ∫⁻ ω in A, f ω ∂μ =
        ∫⁻ ω in ⋃ k : WithTop ℕ, stoppingUIClosedAtom T A k, f ω ∂μ := by
      rw [hRestrict]
    _ = ∑' k : WithTop ℕ, ∫⁻ ω in stoppingUIClosedAtom T A k, f ω ∂μ :=
      lintegral_iUnion hMeas hDisj f

private theorem stoppingUIClosedAtom_integral_decomposition
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (T : Ω → WithTop ℕ) (hT : IsStoppingTime ℱ T)
    (A : Set Ω) (hA : MeasurableSet A) (f : Ω → ℝ)
    (hInt : IntegrableOn f A μ) :
    ∫ ω in A, f ω ∂μ =
      ∑' k : WithTop ℕ, ∫ ω in stoppingUIClosedAtom T A k, f ω ∂μ := by
  have hMeas : ∀ k, MeasurableSet (stoppingUIClosedAtom T A k) :=
    fun k => stoppingUIClosedAtom_measurable ℱ T hT A hA k
  have hDisj := stoppingUIClosedAtom_pairwiseDisjoint T A
  have hUnion := stoppingUIClosedAtom_iUnion T A
  have hRestrict : μ.restrict A = μ.restrict (⋃ k : WithTop ℕ,
      stoppingUIClosedAtom T A k) :=
    congrArg (fun s : Set Ω => μ.restrict s) hUnion.symm
  have hIntUnion : IntegrableOn f (⋃ k : WithTop ℕ,
      stoppingUIClosedAtom T A k) μ := by
    simpa only [hUnion] using hInt
  calc
    ∫ ω in A, f ω ∂μ =
        ∫ ω in ⋃ k : WithTop ℕ, stoppingUIClosedAtom T A k, f ω ∂μ := by
      rw [hRestrict]
    _ = ∑' k : WithTop ℕ, ∫ ω in stoppingUIClosedAtom T A k, f ω ∂μ :=
      integral_iUnion hMeas hDisj hIntUnion

/-- Conditional Jensen on a finite stopping-time atom, expressed as an
ENNReal integral so that the countable atom sum can use Tonelli. -/
theorem stoppingUI_finiteAtom_lintegral_abs_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (Mlimit : Ω → ℝ)
    (T : Ω → WithTop ℕ) (hT : IsStoppingTime ℱ T)
    (A : Set Ω) (hA : MeasurableSet[hT.measurableSpace] A)
    (n : ℕ) (hMlimit : Integrable Mlimit μ)
    (hClosed : ∀ n, μ[Mlimit | ℱ n] =ᵐ[μ] M n) :
    ∫⁻ ω in A ∩ {ω | T ω = n}, ‖M n ω‖ₑ ∂μ ≤
      ∫⁻ ω in A ∩ {ω | T ω = n}, ‖Mlimit ω‖ₑ ∂μ := by
  let B : Set Ω := A ∩ {ω | T ω = n}
  have hBStopping : MeasurableSet[hT.measurableSpace] B := by
    exact hA.inter (hT.measurableSet_eq' n)
  have hB : MeasurableSet[ℱ n] B := by
    simpa [B] using (hT.measurableSet_inter_eq_iff A n).mp hBStopping
  have hMInt (n : ℕ) : Integrable (M n) μ := by
    exact integrable_condExp.congr (hClosed n)
  have hMRestricted : Integrable (M n) (μ.restrict B) :=
    (hMInt n).mono_measure Measure.restrict_le_self
  have hLimitRestricted : Integrable Mlimit (μ.restrict B) :=
    hMlimit.mono_measure Measure.restrict_le_self
  have hMNorm : ENNReal.ofReal (∫ ω in B, |M n ω| ∂μ) =
      ∫⁻ ω in B, ‖M n ω‖ₑ ∂μ := by
    simpa [Real.norm_eq_abs] using
      (ofReal_integral_norm_eq_lintegral_enorm hMRestricted)
  have hLimitNorm : ENNReal.ofReal (∫ ω in B, |Mlimit ω| ∂μ) =
      ∫⁻ ω in B, ‖Mlimit ω‖ₑ ∂μ := by
    simpa [Real.norm_eq_abs] using
      (ofReal_integral_norm_eq_lintegral_enorm hLimitRestricted)
  have hReal := stoppingUI_finiteAtom_absIntegral_le μ ℱ M Mlimit T hT
    A hA n hClosed
  have hENN := ENNReal.ofReal_le_ofReal hReal
  rw [hMNorm, hLimitNorm] at hENN
  exact hENN

/-- The stopped value is integrable whenever its stopped-sigma-algebra
measurability is supplied and the source's conditional atom bounds are
summed. This theorem derives finite absolute integral from `M∞∈L¹`; it does
not assume integrability of `M_T`. -/
theorem stoppingUIValue_integrable_of_closed
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (Mlimit : Ω → ℝ)
    (T : Ω → WithTop ℕ) (hT : IsStoppingTime ℱ T)
    (hMlimit : Integrable Mlimit μ)
    (hClosed : ∀ n, μ[Mlimit | ℱ n] =ᵐ[μ] M n)
    (hStoppedMeas : AEStronglyMeasurable[hT.measurableSpace]
      (stoppingUIValue M Mlimit T) μ) :
    Integrable (stoppingUIValue M Mlimit T) μ := by
  have hAtomBound : ∀ k : WithTop ℕ,
      ∫⁻ ω in stoppingUIClosedAtom T Set.univ k,
        ‖stoppingUIValue M Mlimit T ω‖ₑ ∂μ ≤
      ∫⁻ ω in stoppingUIClosedAtom T Set.univ k, ‖Mlimit ω‖ₑ ∂μ := by
    intro k
    cases k with
    | coe n =>
        let B : Set Ω := {ω | T ω = n}
        have hB : MeasurableSet B := (ℱ.le n) _ (hT.measurableSet_eq n)
        have hEq : stoppingUIValue M Mlimit T =ᵐ[μ.restrict B] M n := by
          filter_upwards [ae_restrict_mem hB] with ω hω
          have hTime : T ω = n := hω
          simp only [stoppingUIValue, hTime]
          change M (WithTop.untopD 0 (n : WithTop ℕ)) ω = M n ω
          rfl
        have hNormEq :
            (fun ω => ‖stoppingUIValue M Mlimit T ω‖ₑ) =ᵐ[μ.restrict B]
              (fun ω => ‖M n ω‖ₑ) := by
          filter_upwards [hEq] with ω hω
          rw [hω]
        calc
          ∫⁻ ω in stoppingUIClosedAtom T Set.univ (n : WithTop ℕ),
              ‖stoppingUIValue M Mlimit T ω‖ₑ ∂μ =
              ∫⁻ ω in B, ‖M n ω‖ₑ ∂μ := by
            simpa [stoppingUIClosedAtom, B] using lintegral_congr_ae hNormEq
          _ ≤ ∫⁻ ω in B, ‖Mlimit ω‖ₑ ∂μ := by
            simpa [B] using stoppingUI_finiteAtom_lintegral_abs_le μ ℱ
              M Mlimit T hT Set.univ MeasurableSet.univ n hMlimit hClosed
          _ = ∫⁻ ω in stoppingUIClosedAtom T Set.univ (n : WithTop ℕ),
              ‖Mlimit ω‖ₑ ∂μ := by
            simp [stoppingUIClosedAtom, B]
    | top =>
        let B : Set Ω := {ω | T ω = ⊤}
        have hB : MeasurableSet B := by
          exact stoppingUIClosedTopMeasurable ℱ T hT
        have hEq : stoppingUIValue M Mlimit T =ᵐ[μ.restrict B] Mlimit := by
          filter_upwards [ae_restrict_mem hB] with ω hω
          have hTop : T ω = ⊤ := hω
          simp [stoppingUIValue, hTop]
        have hNormEq :
            (fun ω => ‖stoppingUIValue M Mlimit T ω‖ₑ) =ᵐ[μ.restrict B]
              (fun ω => ‖Mlimit ω‖ₑ) := by
          filter_upwards [hEq] with ω hω
          rw [hω]
        exact le_of_eq <| by
          simpa [stoppingUIClosedAtom, Set.univ_inter, B] using
            (lintegral_congr_ae hNormEq)
  have hSumBound := ENNReal.tsum_le_tsum hAtomBound
  have hStoppedSum := stoppingUIClosedAtom_lintegral_decomposition
    μ ℱ T hT Set.univ MeasurableSet.univ
      (fun ω => ‖stoppingUIValue M Mlimit T ω‖ₑ)
  have hLimitSum := stoppingUIClosedAtom_lintegral_decomposition
    μ ℱ T hT Set.univ MeasurableSet.univ (fun ω => ‖Mlimit ω‖ₑ)
  have hBound : ∫⁻ ω, ‖stoppingUIValue M Mlimit T ω‖ₑ ∂μ ≤
      ∫⁻ ω, ‖Mlimit ω‖ₑ ∂μ := by
    calc
      ∫⁻ ω, ‖stoppingUIValue M Mlimit T ω‖ₑ ∂μ =
          ∑' k : WithTop ℕ,
            ∫⁻ ω in stoppingUIClosedAtom T Set.univ k,
              ‖stoppingUIValue M Mlimit T ω‖ₑ ∂μ := by
        simpa using hStoppedSum
      _ ≤ ∑' k : WithTop ℕ,
          ∫⁻ ω in stoppingUIClosedAtom T Set.univ k, ‖Mlimit ω‖ₑ ∂μ := hSumBound
      _ = ∫⁻ ω, ‖Mlimit ω‖ₑ ∂μ := by
        simpa using hLimitSum.symm
  have hFinite : ∫⁻ ω, ‖stoppingUIValue M Mlimit T ω‖ₑ ∂μ < ⊤ := by
    exact lt_of_le_of_lt hBound (hasFiniteIntegral_iff_enorm.mp hMlimit.2)
  have hStoppedMeasAmbient : AEStronglyMeasurable (stoppingUIValue M Mlimit T) μ :=
    hStoppedMeas.mono hT.measurableSpace_le
  exact ⟨hStoppedMeasAmbient, (hasFiniteIntegral_iff_enorm).2 hFinite⟩

/-- Summing the finite-atom identities and the `{T=∞}` identity gives the
source's integral test for the stopped value on every event in `F_T`. -/
theorem stoppingUIValue_setIntegral_eq_closed
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (Mlimit : Ω → ℝ)
    (T : Ω → WithTop ℕ) (hT : IsStoppingTime ℱ T)
    (hMlimit : Integrable Mlimit μ)
    (hClosed : ∀ n, μ[Mlimit | ℱ n] =ᵐ[μ] M n)
    (hStoppedMeas : AEStronglyMeasurable[hT.measurableSpace]
      (stoppingUIValue M Mlimit T) μ)
    (A : Set Ω) (hA : MeasurableSet[hT.measurableSpace] A) :
    ∫ ω in A, stoppingUIValue M Mlimit T ω ∂μ =
      ∫ ω in A, Mlimit ω ∂μ := by
  have hStoppedInt := stoppingUIValue_integrable_of_closed μ ℱ M Mlimit T hT
    hMlimit hClosed hStoppedMeas
  have hAambient : MeasurableSet A := hT.measurableSpace_le A hA
  have hStoppedDecomp := stoppingUIClosedAtom_integral_decomposition μ ℱ T hT
    A hAambient (stoppingUIValue M Mlimit T) hStoppedInt.integrableOn
  have hLimitDecomp := stoppingUIClosedAtom_integral_decomposition μ ℱ T hT
    A hAambient Mlimit hMlimit.integrableOn
  have hAtomEq : ∀ k : WithTop ℕ,
      ∫ ω in stoppingUIClosedAtom T A k, stoppingUIValue M Mlimit T ω ∂μ =
        ∫ ω in stoppingUIClosedAtom T A k, Mlimit ω ∂μ := by
    intro k
    cases k with
    | coe n =>
        simpa [stoppingUIClosedAtom] using
          stoppingUI_finiteAtom_setIntegral_eq μ ℱ M Mlimit T hT A hA n
            hMlimit hClosed
    | top =>
        simpa [stoppingUIClosedAtom] using
          stoppingUI_infiniteAtom_setIntegral_eq μ ℱ M Mlimit T hT A hA
  calc
    ∫ ω in A, stoppingUIValue M Mlimit T ω ∂μ =
        ∑' k : WithTop ℕ,
          ∫ ω in stoppingUIClosedAtom T A k, stoppingUIValue M Mlimit T ω ∂μ :=
      hStoppedDecomp
    _ = ∑' k : WithTop ℕ,
          ∫ ω in stoppingUIClosedAtom T A k, Mlimit ω ∂μ := by
      exact tsum_congr hAtomEq
    _ = ∫ ω in A, Mlimit ω ∂μ := hLimitDecomp.symm

/-- The stopped-value integral identity characterizes the conditional
expectation of `M∞` given the stopped sigma-algebra. -/
theorem stoppingUIValue_ae_eq_condExp
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (Mlimit : Ω → ℝ)
    (T : Ω → WithTop ℕ) (hT : IsStoppingTime ℱ T)
    (hMlimit : Integrable Mlimit μ)
    (hClosed : ∀ n, μ[Mlimit | ℱ n] =ᵐ[μ] M n)
    (hStoppedMeas : AEStronglyMeasurable[hT.measurableSpace]
      (stoppingUIValue M Mlimit T) μ) :
    μ[Mlimit | hT.measurableSpace] =ᵐ[μ] stoppingUIValue M Mlimit T := by
  have hStoppedInt := stoppingUIValue_integrable_of_closed μ ℱ M Mlimit T hT
    hMlimit hClosed hStoppedMeas
  have hSetIntegral : ∀ A : Set Ω, MeasurableSet[hT.measurableSpace] A →
      ∫ ω in A, stoppingUIValue M Mlimit T ω ∂μ =
        ∫ ω in A, Mlimit ω ∂μ := by
    intro A hA
    exact stoppingUIValue_setIntegral_eq_closed μ ℱ M Mlimit T hT
      hMlimit hClosed hStoppedMeas A hA
  have hCE := ae_eq_condExp_of_forall_setIntegral_eq hT.measurableSpace_le
    hMlimit (fun A hA hAfin => hStoppedInt.integrableOn)
    (fun A hA hAfin => hSetIntegral A hA)
    hStoppedMeas
  exact hCE.symm

end ProSto.Martingales
