import ProSto.Conditioning.SourceConditionalIntegrablePositiveVersions
import ProSto.Conditioning.SourcePositiveConditionalMonotoneConvergence

/-! The printed DCT step E(D_n|B) decreases to zero: derive it by applying
positive source MCT to A-D_n under an actual integrable dominating A. Only
ordinary source input convergence/order is assumed in this supporting lemma;
no conditional convergence or conditional bound is an input. -/
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Conditioning

theorem sourceSignedCandidate_decreasing_to_zero
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (D : ℕ → Ω → ℝ) (A : Ω → ℝ)
    (hD : ∀ n, Integrable (D n) μ) (hA : Integrable A μ)
    (hp : ∀ᵐ ω ∂μ, (∀ n, 0 ≤ D n ω ∧ D n ω ≤ A ω) ∧
      Antitone (fun n => D n ω) ∧ Tendsto (fun n => D n ω) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, Antitone (fun n => sourceSignedConditionalCandidate μ B hB (D n) (hD n) ω) ∧
      Tendsto (fun n => sourceSignedConditionalCandidate μ B hB (D n) (hD n) ω) atTop (𝓝 0) := by
  let f (n : ℕ) : Ω → ℝ := fun ω => A ω-D n ω
  have hf (n : ℕ) : Integrable (f n) μ := hA.sub (hD n)
  have hfpos (n : ℕ) : 0 ≤ᵐ[μ] f n := hp.mono (fun ω h => sub_nonneg.mpr (h.1 n).2)
  have hApos : 0 ≤ᵐ[μ] A := hp.mono (fun ω h => (h.1 0).1.trans (h.1 0).2)
  let Z (n : ℕ) := sourceIntegrableOfReal (mΩ := mΩ) μ (f n) (hf n)
  let L := sourceIntegrableOfReal (mΩ := mΩ) μ A hA
  have hZm (n : ℕ) : Measurable[mΩ] (Z n) := sourceIntegrableOfReal_measurable (mΩ := mΩ) μ _ _
  have hLm : Measurable[mΩ] L := sourceIntegrableOfReal_measurable (mΩ := mΩ) μ _ _
  have hZa : ∀ᵐ ω ∂μ, ∀ n, Z n ω=ENNReal.ofReal (f n ω) :=
    ae_all_iff.mpr (fun n => sourceIntegrableOfReal_ae_eq (mΩ := mΩ) μ _ _)
  have hLa := sourceIntegrableOfReal_ae_eq (mΩ := mΩ) μ A hA
  have hZmono (n : ℕ) : Z n ≤ᵐ[μ] Z (n+1) := by
    filter_upwards [hZa,hp] with ω hz hp
    rw [hz n,hz (n+1)]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [f]
    linarith [hp.2.1 (Nat.le_succ n)]
  have hZlim : ∀ᵐ ω ∂μ, Tendsto (fun n => Z n ω) atTop (𝓝 (L ω)) := by
    filter_upwards [hZa,hLa,hp] with ω hz hl hp
    have ht : Tendsto (fun n => f n ω) atTop (𝓝 (A ω)) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := A ω)).sub hp.2.2
    have hc := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
    change L ω = ENNReal.ofReal (A ω) at hl
    rw [hl]
    exact hc.congr' (Eventually.of_forall fun n => (hz n).symm)
  have hMC := sourcePositiveCandidate_monotone_convergence μ B hB Z L hZm hLm hZmono hZlim
  have hR : ∀ᵐ ω ∂μ, ∀ n,
      (sourcePositiveConditionalCandidate μ B hB (Z n) (hZm n) ω).toReal=
        sourceSignedConditionalCandidate μ B hB (f n) (hf n) ω :=
    ae_all_iff.mpr (fun n => sourcePositiveOfIntegrable_toReal_ae_eq_signed (mΩ := mΩ) μ B hB _ _ (hfpos n))
  have hS := sourcePositiveOfIntegrable_ae_eq_ofReal_signed (mΩ := mΩ) μ B hB A hA hApos
  have hSt := sourcePositiveOfIntegrable_toReal_ae_eq_signed (mΩ := mΩ) μ B hB A hA hApos
  have hsub (n : ℕ) : sourceSignedConditionalCandidate μ B hB (f n) (hf n) =ᵐ[μ]
      fun ω => sourceSignedConditionalCandidate μ B hB A hA ω-
        sourceSignedConditionalCandidate μ B hB (D n) (hD n) ω := by
    have hh := sourceSignedCandidate_linear_combination μ B hB A (D n) hA (hD n) 1 (-1)
    have hc := sourceSignedCandidate_congr_ae μ B hB (f n)
      (fun ω => (1 : ℝ)*A ω+(-1 : ℝ)*D n ω) (hf n)
      ((hA.const_mul 1).add ((hD n).const_mul (-1)))
      (Eventually.of_forall fun ω => by dsimp only [f]; ring)
    exact hc.trans (hh.mono fun ω h => by simpa only [one_mul,neg_one_mul,sub_eq_add_neg] using h)

  have hanti (n : ℕ) := sourceSignedCandidate_mono μ B hB (D (n+1)) (D n) (hD (n+1)) (hD n)
    (hp.mono (fun ω h => h.2.1 (Nat.le_succ n)))
  filter_upwards [hMC,hR,hS,hSt,ae_all_iff.mpr hsub,ae_all_iff.mpr hanti] with ω hmc hr hs hst hsub hanti
  refine ⟨antitone_nat_of_succ_le hanti,?_⟩
  have hfin : sourcePositiveConditionalCandidate μ B hB L hLm ω ≠ ∞ := by
    rw [hs]
    exact ENNReal.ofReal_ne_top
  have hc := (ENNReal.continuousAt_toReal hfin).tendsto.comp hmc.2
  rw [hst] at hc
  have hconv : Tendsto (fun n => sourceSignedConditionalCandidate μ B hB (f n) (hf n) ω) atTop
      (𝓝 (sourceSignedConditionalCandidate μ B hB A hA ω)) :=
    hc.congr' (Eventually.of_forall hr)
  have hd := (tendsto_const_nhds (x := sourceSignedConditionalCandidate μ B hB A hA ω)).sub hconv
  have he : ∀ n, sourceSignedConditionalCandidate μ B hB A hA ω-
      sourceSignedConditionalCandidate μ B hB (f n) (hf n) ω =
        sourceSignedConditionalCandidate μ B hB (D n) (hD n) ω := by
    intro n
    linarith [hsub n]
  simpa only [sub_self] using hd.congr' (Eventually.of_forall he)

end ProSto.Conditioning
