import ProSto.Conditioning.SourceSignedConditionalBasicProperties
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Actual decreasing tail errors D_n=sup_{k>=n}|X_k-X| in the printed
conditional DCT proof, ch-conditionnement.tex466–477. No conditional bound,
remainder or convergence interface is assumed. Ordinary L1 representatives
are allowed; pointwise bounds are needed only on one derived AE event. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace ProSto.Conditioning

def sourceConditionalTailError {Ω : Type*} (X : ℕ → Ω → ℝ) (Z : Ω → ℝ)
    (n : ℕ) (ω : Ω) : ℝ := ⨆ k : ℕ, |X (n+k) ω-Z ω|

theorem sourceConditionalTailError_pointwise
    (u : ℕ → ℝ) (a b : ℝ) (hb : ∀ n, |u n| ≤ b)
    (hl : Tendsto u atTop (𝓝 a)) :
    let D : ℕ → ℝ := fun n => ⨆ k : ℕ, |u (n+k)-a|
    (∀ n, 0 ≤ D n ∧ |u n-a| ≤ D n ∧ D n ≤ 2*b) ∧ Antitone D ∧
      Tendsto D atTop (𝓝 0) := by
  have ha : |a| ≤ b := le_of_tendsto' hl.abs hb
  have herror (k : ℕ) : |u k-a| ≤ 2*b :=
    (abs_sub _ _).trans (by linarith [hb k])
  have hbb (n : ℕ) : BddAbove (Set.range fun k : ℕ => |u (n+k)-a|) :=
    ⟨2*b,by rintro _ ⟨k,rfl⟩; exact herror _⟩
  have hle (n k : ℕ) : |u (n+k)-a| ≤ ⨆ k : ℕ, |u (n+k)-a| := le_ciSup (hbb n) k
  have hnonneg (n : ℕ) : 0 ≤ ⨆ k : ℕ, |u (n+k)-a| := (abs_nonneg _).trans (hle n 0)
  have hbound (n : ℕ) : (⨆ k : ℕ, |u (n+k)-a|) ≤ 2*b := ciSup_le (fun k => herror _)
  have hanti : Antitone (fun n => ⨆ k : ℕ, |u (n+k)-a|) := by
    intro n m hnm
    apply ciSup_le
    intro k
    have he : n+((m-n)+k)=m+k := by omega
    simpa only [he] using hle n ((m-n)+k)
  refine ⟨fun n => ⟨hnonneg n,by simpa only [Nat.add_zero] using hle n 0,hbound n⟩,hanti,?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hdist := (Metric.tendsto_nhds.mp hl) (ε/2) (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hdist
  apply eventually_atTop.mpr
  refine ⟨N,fun n hn => ?_⟩
  have hh : (⨆ k : ℕ, |u (n+k)-a|) ≤ ε/2 := by
    apply ciSup_le
    intro k
    have hk := hN (n+k) (by omega)
    exact (show |u (n+k)-a| < ε/2 from by simpa only [Real.dist_eq] using hk).le
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (hnonneg n)]
  linarith

theorem sourceConditional_dominated_limit_integrable
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (Z Y : Ω → ℝ) (hX : ∀ n, Integrable (X n) μ)
    (hY : Integrable Y μ) (hb : ∀ᵐ ω ∂μ, ∀ n, |X n ω| ≤ Y ω)
    (hl : ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (Z ω))) : Integrable Z μ := by
  apply hY.mono' (aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hX n).aestronglyMeasurable) hl)
  filter_upwards [hb,hl] with ω hb hl
  simpa only [Real.norm_eq_abs] using le_of_tendsto' hl.abs hb

theorem sourceConditionalTailError_source_properties
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (Z Y : Ω → ℝ) (hX : ∀ n, Integrable (X n) μ)
    (hY : Integrable Y μ) (hb : ∀ᵐ ω ∂μ, ∀ n, |X n ω| ≤ Y ω)
    (hl : ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (Z ω))) :
    (∀ n, Integrable (sourceConditionalTailError X Z n) μ) ∧
    (∀ᵐ ω ∂μ, (∀ n, 0 ≤ sourceConditionalTailError X Z n ω ∧
      |X n ω-Z ω| ≤ sourceConditionalTailError X Z n ω ∧ sourceConditionalTailError X Z n ω ≤ 2*Y ω) ∧
      Antitone (fun n => sourceConditionalTailError X Z n ω) ∧
      Tendsto (fun n => sourceConditionalTailError X Z n ω) atTop (𝓝 0)) := by
  have hZ := sourceConditional_dominated_limit_integrable μ X Z Y hX hY hb hl
  have hprop : ∀ᵐ ω ∂μ, (∀ n, 0 ≤ sourceConditionalTailError X Z n ω ∧
      |X n ω-Z ω| ≤ sourceConditionalTailError X Z n ω ∧ sourceConditionalTailError X Z n ω ≤ 2*Y ω) ∧
      Antitone (fun n => sourceConditionalTailError X Z n ω) ∧
      Tendsto (fun n => sourceConditionalTailError X Z n ω) atTop (𝓝 0) := by
    filter_upwards [hb,hl] with ω hb hl
    exact sourceConditionalTailError_pointwise (fun n => X n ω) (Z ω) (Y ω) hb hl
  refine ⟨fun n => ?_,hprop⟩
  have hm : AEStronglyMeasurable (sourceConditionalTailError X Z n) μ :=
    (AEMeasurable.iSup (fun k => ((hX (n+k)).aemeasurable.sub hZ.aemeasurable).abs)).aestronglyMeasurable
  apply (hY.const_mul 2).mono' hm
  filter_upwards [hprop] with ω hp
  rw [Real.norm_eq_abs,abs_of_nonneg (hp.1 n).1]
  exact (hp.1 n).2.2

/-- The final printed DCT reason D_n→0 in L1, for the actual tail errors. -/
theorem sourceConditionalTailError_L1_tendsto_zero
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (Z Y : Ω → ℝ) (hX : ∀ n, Integrable (X n) μ)
    (hY : Integrable Y μ) (hb : ∀ᵐ ω ∂μ, ∀ n, |X n ω| ≤ Y ω)
    (hl : ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (Z ω))) :
    Tendsto (fun n => ∫ ω, |sourceConditionalTailError X Z n ω| ∂μ) atTop (𝓝 0) := by
  have hD := sourceConditionalTailError_source_properties μ X Z Y hX hY hb hl
  have ht := tendsto_integral_of_dominated_convergence
    (F := fun n ω => |sourceConditionalTailError X Z n ω|) (f := fun _ => (0:ℝ)) (fun ω => 2*Y ω)
    (fun n => (hD.1 n).abs.aestronglyMeasurable) (hY.const_mul 2)
    (fun n => hD.2.mono (fun ω h => by
      rw [Real.norm_eq_abs,abs_of_nonneg (abs_nonneg _),abs_of_nonneg (h.1 n).1]
      exact (h.1 n).2.2))
    (hD.2.mono (fun ω h => by simpa only [abs_zero] using h.2.2.abs))
  simpa only [integral_zero] using ht

end ProSto.Conditioning
