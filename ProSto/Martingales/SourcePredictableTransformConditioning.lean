import ProSto.Martingales.PredictableTransformAESourceTheorem

/-! The complete conditional finite sum and its two increment cases in the proof
of the discrete predictable transform lemma. -/
open MeasureTheory Filter
namespace ProSto.Martingales

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ℱ : Filtration ℕ mΩ) (H X : ℕ → Ω → ℝ)

/-- L371–377. Boundedness of each raw coefficient is only assumed almost surely,
with the common deterministic bound of the source. -/
theorem source_predictable_transform_conditioning (hH : IsStronglyPredictable ℱ H)
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ k, ∀ᵐ ω ∂P, |H k ω| ≤ C)
    (ha : Adapted ℱ X) (hi : ∀ k, Integrable (X k) P) :
    Adapted ℱ (discreteTransform H X) ∧ (∀ k, Integrable (discreteTransform H X k) P) ∧
    ∀ n, P[discreteTransform H X (n+1) | ℱ n] =ᵐ[P] fun ω =>
      ∑ k ∈ Finset.Icc 1 (n+1), H k ω * P[fun w => X k w-X (k-1) w | ℱ n] ω := by
  obtain ⟨C,_,hC⟩ := hb
  let term (k : ℕ) (ω : Ω) := H k ω * (X k ω - X (k-1) ω)
  have hterm (k : ℕ) : Integrable (term k) P :=
    ((hi k).sub (hi (k-1))).bdd_mul
      ((hH.stronglyAdapted k).mono (ℱ.le k)).aestronglyMeasurable
      (by simpa only [Real.norm_eq_abs] using hC k)
  refine ⟨discreteTransform_adapted ℱ H X (fun k => (hH.stronglyAdapted k).measurable) ha,
    fun n => integrable_finsetSum _ fun k _ => hterm k, ?_⟩
  intro n
  let s := Finset.Icc 1 (n+1)
  have hsum : discreteTransform H X (n+1) = ∑ k ∈ s, term k := by
    funext ω
    simp [s,discreteTransform,term]
  rw [hsum]
  have he (k : ℕ) (hk : k ∈ s) :
      P[term k | ℱ n] =ᵐ[P] H k * P[fun w => X k w - X (k-1) w | ℱ n] := by
    obtain ⟨hpos,htop⟩ := Finset.mem_Icc.mp hk
    have hp : StronglyMeasurable[ℱ (k-1)] (H k) := by
      simpa only [Nat.sub_add_cancel hpos] using hH.measurable_add_one (k-1)
    exact condExp_mul_of_stronglyMeasurable_left (hp.mono (ℱ.mono (by omega)))
      (hterm k) ((hi k).sub (hi (k-1)))
  have hall : ∀ᵐ ω ∂P, ∀ k ∈ s,
      P[term k | ℱ n] ω = H k ω * P[fun w => X k w - X (k-1) w | ℱ n] ω := by
    rw [Finset.eventually_all]
    exact he
  filter_upwards [condExp_finsetSum (s := s) (f := term) (fun k _ => hterm k) (ℱ n),
    hall] with ω hs hw
  rw [hs,Finset.sum_apply]
  exact Finset.sum_congr rfl fun k hk => hw k hk

/-- L378–387. Only adaptation and integrability of X enter this case split. -/
theorem source_conditioned_increment_cases (ha : Adapted ℱ X) (hi : ∀ k, Integrable (X k) P)
    (n : ℕ) :
    (∀ k ∈ Finset.Icc 1 n,
      P[fun ω => X k ω-X (k-1) ω | ℱ n] =ᵐ[P] fun ω => X k ω-X (k-1) ω) ∧
    (P[fun ω => X (n+1) ω-X n ω | ℱ n] =ᵐ[P] P[X (n+1) | ℱ n] - X n) := by
  constructor
  · intro k hk
    have hkn := (Finset.mem_Icc.mp hk).2
    have hmeas := (ha.measurable_le hkn).sub (ha.measurable_le ((Nat.sub_le k 1).trans hkn))
    exact Filter.EventuallyEq.of_eq
      (condExp_of_stronglyMeasurable (ℱ.le n) hmeas.stronglyMeasurable ((hi k).sub (hi (k-1))))
  · have h := condExp_sub (hi (n+1)) (hi n) (ℱ n)
    rwa [condExp_of_stronglyMeasurable (ℱ.le n) (ha n).stronglyMeasurable (hi n)] at h

/-- L364–368. A coefficient known at the left endpoint becomes a right-indexed
predictable coefficient by assigning it to the following increment. -/
theorem source_left_endpoint_transform (ha : Adapted ℱ H) :
    let G : ℕ → Ω → ℝ := fun k => match k with | 0 => 0 | j+1 => H j
    IsStronglyPredictable ℱ G ∧
    (∀ n ω, discreteTransform G X (n+1) ω - discreteTransform G X n ω =
      H n ω * (X (n+1) ω - X n ω)) ∧
    ((∃ C : ℝ, 0<C ∧ ∀ k, ∀ᵐ ω ∂P, |H k ω| ≤ C) →
      Martingale X ℱ P → Martingale (discreteTransform G X) ℱ P) := by
  intro G
  have hp : IsStronglyPredictable ℱ G :=
    IsStronglyPredictable.iff_measurable_add_one.mpr
      ⟨stronglyMeasurable_const,fun n => (ha n).stronglyMeasurable⟩
  refine ⟨hp,fun n ω => by simp [discreteTransform, Finset.sum_Icc_succ_top, G],?_⟩
  rintro ⟨C,hpos,hC⟩ hm
  apply predictableTransformAE_source_martingale P ℱ G X hp _ hm
  refine ⟨C,hpos,?_⟩
  rintro (_|n)
  · exact ae_of_all _ fun ω => by simpa [G] using hpos.le
  · exact hC n

end ProSto.Martingales
