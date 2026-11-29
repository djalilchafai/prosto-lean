import ProSto.Brownian.ItoSourceSquareL1Continuity
import ProSto.Brownian.ItoSourceFiberIntegralL1
import ProSto.Brownian.ItoSourceExpectedEnergy

/-! Restriction and time integration of actual L2 product classes produce
L1 random energies continuously. The relation to ordinary path integrals
is proved by actual AE fiber identities and Fubini. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

lemma itoSourceTimeProbability_mono {S T : ℝ≥0} (hST : S ≤ T) :
    itoSourceTimeProbability P S ≤ itoSourceTimeProbability P T :=
  Measure.prod_mono (Measure.restrict_mono_set volume (Ioc_subset_Ioc_right (show (S : ℝ) ≤ T from hST))) le_rfl

def sourceItoTimeRestrictLp (p : ℝ≥0∞) [Fact (1 ≤ p)] {S T : ℝ≥0} (hST : S ≤ T) :
    Lp ℝ p (itoSourceTimeProbability P T) →L[ℝ] Lp ℝ p (itoSourceTimeProbability P S) :=
  Lp.LpToLpOfMeasureLeSMul (c := (1 : ℝ≥0∞)) (by simp)
    (by simpa only [one_smul] using itoSourceTimeProbability_mono P hST)

lemma sourceItoTimeRestrictLp_ae (p : ℝ≥0∞) [Fact (1 ≤ p)] {S T : ℝ≥0} (hST : S ≤ T)
    (X : Lp ℝ p (itoSourceTimeProbability P T)) :
    (sourceItoTimeRestrictLp P p hST X : ℝ × Ω → ℝ) =ᵐ[itoSourceTimeProbability P S] X :=
  Lp.coeFn_LpToLpOfMeasureLeSMul _ _ X

def sourceItoTimeEnergyLp {S T : ℝ≥0} (hST : S ≤ T) (X : Lp ℝ 2 (itoSourceTimeProbability P T)) :
    Lp ℝ 1 P :=
  sourceItoFiberIntegralLp ((volume : Measure ℝ).restrict (Ioc 0 (S : ℝ))) P
    (sourceItoSquareLp (itoSourceTimeProbability P S) (sourceItoTimeRestrictLp P 2 hST X))

lemma sourceItoTimeEnergyLp_tendsto {S T : ℝ≥0} (hST : S ≤ T)
    (X : ℕ → Lp ℝ 2 (itoSourceTimeProbability P T)) (L : Lp ℝ 2 (itoSourceTimeProbability P T))
    (hX : Tendsto X atTop (𝓝 L)) :
    Tendsto (fun n => sourceItoTimeEnergyLp P hST (X n)) atTop (𝓝 (sourceItoTimeEnergyLp P hST L)) := by
  have hr := (sourceItoTimeRestrictLp P 2 hST).continuous.tendsto L |>.comp hX
  have hs := sourceItoSquareLp_tendsto (itoSourceTimeProbability P S) _ _ hr
  exact sourceItoFiberIntegralLp_tendsto _ P _ _ hs

lemma sourceItoTimeEnergyLp_ae {S T : ℝ≥0} (hST : S ≤ T)
    (X : Lp ℝ 2 (itoSourceTimeProbability P T)) (f : ℝ × Ω → ℝ)
    (hX : (X : ℝ × Ω → ℝ) =ᵐ[itoSourceTimeProbability P T] f) :
    (sourceItoTimeEnergyLp P hST X : Ω → ℝ) =ᵐ[P]
      (fun ω => ∫ r in Ioc 0 (S : ℝ), (f (r,ω))^2) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 (S : ℝ))
  let Y := sourceItoSquareLp (itoSourceTimeProbability P S) (sourceItoTimeRestrictLp P 2 hST X)
  have hRaw : (Y : ℝ × Ω → ℝ) =ᵐ[μ.prod P] (fun p => (f p)^2) := by
    have hac : itoSourceTimeProbability P S ≪ itoSourceTimeProbability P T :=
      Measure.absolutelyContinuous_of_le (itoSourceTimeProbability_mono P hST)
    have hx := hac.ae_le hX
    filter_upwards [sourceItoSquareLp_ae _ (sourceItoTimeRestrictLp P 2 hST X),
      sourceItoTimeRestrictLp_ae P 2 hST X,hx] with p hp hq hf
    rw [hp,hq,hf]
  have hswap : (fun p : Ω × ℝ => Y (p.2,p.1)) =ᵐ[P.prod μ] (fun p => (f (p.2,p.1))^2) :=
    (Measure.measurePreserving_swap (μ := P) (ν := μ)).quasiMeasurePreserving.ae hRaw
  have hfiber := Measure.ae_ae_of_ae_prod hswap
  have hJ := sourceItoFiberIntegralLp_ae μ P Y
  change (sourceItoTimeEnergyLp P hST X : Ω → ℝ) =ᵐ[P] (fun ω => ∫ r, Y (r,ω) ∂μ) at hJ
  filter_upwards [hJ,hfiber] with ω hj hf
  exact hj.trans (integral_congr_ae hf)

end
end ProSto.Brownian
