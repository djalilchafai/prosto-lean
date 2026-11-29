import ProSto.Brownian.KolmogorovTimeScaling

/-! Source finite-interval to half-line construction: local continuous
modifications are glued using their derived indistinguishability on overlaps.
The final moment-based endpoint derives all these local hypotheses. -/
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
noncomputable section
namespace ProSto.Brownian

def kolconHorizonIndex (t : ℝ≥0) : ℕ := Nat.ceil (t : ℝ)

theorem kolconHorizonIndex_lt (t : ℝ≥0) : t < kolconHorizon (kolconHorizonIndex t) := by
  have hh : (t : ℝ) ≤ (kolconHorizonIndex t : ℝ) := Nat.le_ceil _
  unfold kolconHorizon
  exact_mod_cast hh.trans_lt (lt_add_one (kolconHorizonIndex t : ℝ))

theorem kolcon_compatible_lifts_eq
    {Ω E : Type*} (Y : ℕ → unitInterval → Ω → E) (ω : Ω)
    (hcompat : ∀ m n, m ≤ n → ∀ u,
      Y m u ω = Y n (kolconNormalize n (kolconScaleTime m u)) ω)
    (m n : ℕ) (t : ℝ≥0) (hm : t ≤ kolconHorizon m) (hn : t ≤ kolconHorizon n) :
    Y m (kolconNormalize m t) ω = Y n (kolconNormalize n t) ω := by
  rcases le_total m n with hmn | hnm
  · simpa only [kolconScale_normalize m t hm] using hcompat m n hmn (kolconNormalize m t)
  · have hh := hcompat n m hnm (kolconNormalize n t)
    rw [kolconScale_normalize n t hn] at hh
    exact hh.symm

/-- Countable gluing, including simultaneous finite-horizon Hölder bounds. -/
theorem kolcon_glue_unit_modifications
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) (X : ℝ≥0 → Ω → E) (α : ℝ)
    (Y : ℕ → unitInterval → Ω → E)
    (hYm : ∀ n u, Measurable (Y n u))
    (hYc : ∀ n ω, Continuous (fun u => Y n u ω))
    (hYeq : ∀ n u, Y n u =ᵐ[P] X (kolconScaleTime n u))
    (hYHolder : ∀ n, ∀ᵐ ω ∂P, ∀ γ : ℝ, 0 < γ → γ < α →
      ∃ C : ℝ≥0, HolderWith C γ.toNNReal (fun u => Y n u ω)) :
    ∃ Z : ℝ≥0 → Ω → E, (∀ t, Measurable (Z t)) ∧
      (∀ ω, Continuous (fun t => Z t ω)) ∧ (∀ t, Z t =ᵐ[P] X t) ∧
      (∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∀ γ : ℝ, 0 < γ → γ < α →
        ∃ C : ℝ≥0, ∀ s t : ℝ≥0, s ≤ T → t ≤ T →
          edist (Z s ω) (Z t ω) ≤ C*edist s t^γ) := by
  classical
  have hcompat (m n : ℕ) : ∀ᵐ ω ∂P, m ≤ n → ∀ u,
      Y m u ω = Y n (kolconNormalize n (kolconScaleTime m u)) ω := by
    by_cases hmn : m ≤ n
    · have hc : Continuous (fun u => kolconNormalize n (kolconScaleTime m u)) :=
        (kolconNormalize_continuous n).comp (kolconScaleTime_continuous m)
      have heq : ∀ u, Y m u =ᵐ[P] (fun ω => Y n (kolconNormalize n (kolconScaleTime m u)) ω) := by
        intro u
        have htime : kolconScaleTime n (kolconNormalize n (kolconScaleTime m u)) = kolconScaleTime m u :=
          kolconScale_normalize n _ ((kolconScaleTime_le m u).trans (kolconHorizon_mono hmn))
        exact (hYeq m u).trans (by simpa only [htime] using (hYeq n (kolconNormalize n (kolconScaleTime m u))).symm)
      have hh := kolcon_continuous_versions_indistinguishable P (Y m)
        (fun u ω => Y n (kolconNormalize n (kolconScaleTime m u)) ω)
        (Filter.Eventually.of_forall (hYc m))
        (Filter.Eventually.of_forall (fun ω => (hYc n ω).comp hc)) heq
      exact hh.mono (fun ω hω _ => hω)
    · exact Filter.Eventually.of_forall (fun ω hh => (hmn hh).elim)
  have hboth : ∀ᵐ ω ∂P,
      (∀ m n, m ≤ n → ∀ u, Y m u ω = Y n (kolconNormalize n (kolconScaleTime m u)) ω) ∧
      (∀ n, ∀ γ : ℝ, 0 < γ → γ < α → ∃ C : ℝ≥0, HolderWith C γ.toNNReal (fun u => Y n u ω)) :=
    (ae_all_iff.mpr (fun m => ae_all_iff.mpr (hcompat m))).and (ae_all_iff.mpr hYHolder)
  obtain ⟨G, hGae, hGm, hG⟩ := hboth.exists_measurable_mem
  let Z : ℝ≥0 → Ω → E := fun t ω => if ω ∈ G then
    Y (kolconHorizonIndex t) (kolconNormalize (kolconHorizonIndex t) t) ω else 0
  have heqLocal (ω : Ω) (hω : ω ∈ G) (n : ℕ) (t : ℝ≥0) (ht : t ≤ kolconHorizon n) :
      Z t ω = Y n (kolconNormalize n t) ω := by
    simp only [Z, ite_eq_left hω]
    exact kolcon_compatible_lifts_eq Y ω (hG ω hω).1 _ _ t (kolconHorizonIndex_lt t).le ht
  have hZm (t : ℝ≥0) : Measurable (Z t) := (hYm _ _).ite hGm measurable_const
  have hZc (ω : Ω) : Continuous (fun t => Z t ω) := by
    by_cases hω : ω ∈ G
    · apply continuous_iff_continuousAt.mpr
      intro t
      let n := kolconHorizonIndex t
      have ht : t < kolconHorizon n := kolconHorizonIndex_lt t
      have hlocal := (hYc n ω).comp (kolconNormalize_continuous n)
      apply hlocal.continuousAt.congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds ht] with s hs
      exact heqLocal ω hω n s hs.le
    · simpa only [Z, ite_eq_right hω] using (continuous_const : Continuous (fun _ : ℝ≥0 => (0 : E)))
  refine ⟨Z, hZm, hZc, ?_, ?_⟩
  · intro t
    have hh := hYeq (kolconHorizonIndex t) (kolconNormalize (kolconHorizonIndex t) t)
    rw [kolconScale_normalize _ _ (kolconHorizonIndex_lt t).le] at hh
    filter_upwards [hGae, hh] with ω hω hEq
    exact (heqLocal ω hω _ _ (kolconHorizonIndex_lt t).le).trans hEq
  · filter_upwards [hGae] with ω hω
    intro T γ hγ hγlt
    let n := kolconHorizonIndex T
    obtain ⟨C, hC⟩ := (hG ω hω).2 n γ hγ hγlt
    refine ⟨C, fun s t hs ht => ?_⟩
    have hsH : s ≤ kolconHorizon n := hs.trans (kolconHorizonIndex_lt T).le
    have htH : t ≤ kolconHorizon n := ht.trans (kolconHorizonIndex_lt T).le
    rw [heqLocal ω hω n s hsH, heqLocal ω hω n t htH]
    have hh := hC (kolconNormalize n s) (kolconNormalize n t)
    rw [Real.coe_toNNReal _ hγ.le] at hh
    exact hh.trans (by gcongr 1; exact ENNReal.rpow_le_rpow (kolconNormalize_edist_le n s t hsH htH) hγ.le)

end ProSto.Brownian
