import ProSto.Conditioning.SourcePositiveConditionalMonotoneConvergence

/-! Conditional Fatou, ch-conditionnement.tex454. The actual positive source
construction is used on the original probability space and arbitrary subtribu.
Tail infima increase to the actual liminf; conditional MCT and monotonicity
prove the inequality. No moment or desired conditional-law contract is input. -/
open MeasureTheory Filter
open scoped ENNReal Topology
namespace ProSto.Conditioning

theorem sourcePositiveCandidate_fatou
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : ℕ → Ω → ℝ≥0∞)
    (hX : ∀ n, Measurable[mΩ] (X n)) :
    sourcePositiveConditionalCandidate μ B hB
      (fun ω => liminf (fun n => X n ω) atTop) (Measurable.liminf hX) ≤ᵐ[μ]
      fun ω => liminf (fun n => sourcePositiveConditionalCandidate μ B hB (X n) (hX n) ω) atTop := by
  let Z (n : ℕ) (ω : Ω) : ℝ≥0∞ := ⨅ k, ⨅ (_ : n ≤ k), X k ω
  have hm (n : ℕ) : Measurable[mΩ] (Z n) :=
    Measurable.iInf fun k => Measurable.iInf fun _ => hX k
  have hbound (n k : ℕ) (hnk : n ≤ k) : Z n ≤ᵐ[μ] X k :=
    Eventually.of_forall fun ω => iInf_le_of_le k (iInf_le _ hnk)
  have hmono (n : ℕ) : Z n ≤ᵐ[μ] Z (n+1) := by
    apply Eventually.of_forall
    intro ω
    exact le_iInf fun k => le_iInf fun hk =>
      iInf_le_of_le k (iInf_le _ ((Nat.le_succ n).trans hk))
  have hs := sourcePositiveCandidate_iSup μ B hB Z hm hmono
  have he : (fun ω => ⨆ n, Z n ω) = fun ω => liminf (fun n => X n ω) atTop := by
    funext ω
    exact liminf_eq_iSup_iInf_of_nat.symm
  have hce := sourcePositiveCandidate_congr_ae μ B hB
    (fun ω => ⨆ n, Z n ω) (fun ω => liminf (fun n => X n ω) atTop)
    (Measurable.iSup hm) (Measurable.liminf hX) (Eventually.of_forall (congrFun he))
  have hlim := hs.trans hce
  have hb (n k : ℕ) : ∀ᵐ ω ∂μ, n ≤ k →
      sourcePositiveConditionalCandidate μ B hB (Z n) (hm n) ω ≤
        sourcePositiveConditionalCandidate μ B hB (X k) (hX k) ω := by
    by_cases hnk : n ≤ k
    · exact (sourcePositiveCandidate_mono μ B hB (Z n) (X k) (hm n) (hX k)
        (hbound n k hnk)).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hnk h).elim
  have hball : ∀ᵐ ω ∂μ, ∀ n k, n ≤ k →
      sourcePositiveConditionalCandidate μ B hB (Z n) (hm n) ω ≤
        sourcePositiveConditionalCandidate μ B hB (X k) (hX k) ω :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun k => hb n k
  filter_upwards [hlim,hball] with ω hlim hball
  rw [← hlim,liminf_eq_iSup_iInf_of_nat]
  exact iSup_le fun n => le_iSup_of_le n
    (le_iInf fun k => le_iInf fun hk => hball n k hk)

end ProSto.Conditioning
