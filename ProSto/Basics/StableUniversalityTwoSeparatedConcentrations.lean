import ProSto.Basics.StableUniversalityConcentrationCentres

/-! A necessary affine-normalization obstruction. Two fixed-positive-mass
clusters with vanishing relative widths cannot weakly approach an atomless
law under ANY positive scaling or centering. The original walk's two cluster
estimates must be separately derived before this lemma can be applied. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

lemma stableUniversality_two_clusters_no_atomless_limit
    (μ : ℕ → ProbabilityMeasure ℝ) (ν : ProbabilityMeasure ℝ)
    [NullSingletonClass (ν : Measure ℝ)] (hμ : Tendsto μ atTop (𝓝 ν))
    (c s e : ℕ → ℝ) (hs : ∀ n, 0<s n) (he0 : ∀ n, 0≤e n)
    (he : Tendsto e atTop (𝓝 0)) {δ : ℝ} (hδ : 0<δ)
    (h0 : ∀ᶠ n in atTop, ENNReal.ofReal δ≤(μ n : Measure ℝ) (Icc (c n-s n*e n) (c n+s n*e n)))
    (h1 : ∀ᶠ n in atTop, ENNReal.ofReal δ≤(μ n : Measure ℝ)
      (Icc (c n+s n-s n*e n) (c n+s n+s n*e n))) : False := by
  obtain ⟨R,hR,hb0⟩ := stableUniversality_weak_concentration_centres_radius μ ν hμ c (fun n => s n*e n) hδ h0
  obtain ⟨T,hT,hb1⟩ := stableUniversality_weak_concentration_centres_radius μ ν hμ (fun n => c n+s n)
    (fun n => s n*e n) hδ h1
  have hbound : ∀ᶠ n in atTop, s n≤2*(R+T) := by
    filter_upwards [hb0,hb1,he.eventually (ge_mem_nhds (by norm_num : (0 : ℝ)<1/4))] with n hn0 hn1 hne
    have hh := abs_sub (c n+s n) (c n)
    have hsub : c n+s n-c n=s n := by ring
    rw [hsub,abs_of_pos (hs n)] at hh
    nlinarith
  have hw : Tendsto (fun n => s n*e n) atTop (𝓝 0) := by
    have hb : ∀ᶠ n in atTop, s n*e n≤(2*(R+T))*e n :=
      hbound.mono (fun n hn => mul_le_mul_of_nonneg_right hn (he0 n))
    have hz : Tendsto (fun n => (2*(R+T))*e n) atTop (𝓝 0) := by simpa using he.const_mul (2*(R+T))
    exact squeeze_zero' (Eventually.of_forall (fun n => mul_nonneg (hs n).le (he0 n))) hb hz
  exact stableUniversality_no_atomless_shrinking_intervals μ ν hμ c (fun n => s n*e n) hw hδ h0

end ProSto.Basics
