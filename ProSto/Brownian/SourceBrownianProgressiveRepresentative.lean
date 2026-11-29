import ProSto.Brownian.MBSLLNDyadicFloorApproximation
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.Floor

/-! A progressively measurable representative of an adapted almost-surely
continuous process. Left dyadic approximations use only past information;
the pointwise limUnder is progressive even where the original paths are
exceptional. This gives AE stopping-field measurability without completing
or enlarging the original filtration. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

def brownianDyadicLower (n : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  (Nat.floor ((t : ℝ)*(2 : ℝ)^n) : ℝ≥0) / 2^n

theorem brownianDyadicLower_le (n : ℕ) (t : ℝ≥0) : brownianDyadicLower n t ≤ t := by
  change (↑(brownianDyadicLower n t) : ℝ) ≤ (t : ℝ)
  simp only [brownianDyadicLower, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2^n)).mpr
    (Nat.floor_le (by positivity : (0 : ℝ) ≤ (t : ℝ)*2^n))

theorem brownianDyadicLower_tendsto (t : ℝ≥0) :
    Tendsto (fun n => brownianDyadicLower n t) atTop (𝓝 t) := by
  apply NNReal.tendsto_coe.mp
  have hh := tendsto_dyadicFloorApproximation (t : ℝ) t.prop
  change Tendsto (fun n => dyadicFloorApproximation (t : ℝ) n) atTop (𝓝 (t : ℝ)) at hh
  simpa only [brownianDyadicLower, dyadicFloorApproximation, NNReal.coe_div,
    NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat] using
    hh

variable {Ω V : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup V]
  [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]

theorem sourceBrownian_dyadicLower_progressive
    (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → V)
    (hadapt : ∀ t, Measurable[F t] (B t)) (n : ℕ) :
    IsStronglyProgressive F (fun t ω => B (brownianDyadicLower n t) ω) := by
  intro t
  letI : MeasurableSpace Ω := F t
  have heval : Measurable (fun p : ℕ × Ω => B (min ((p.1 : ℝ≥0)/2^n) t) p.2) :=
    measurable_from_prod_countable_right fun k => by
      simpa only using (hadapt (min ((k : ℝ≥0)/2^n) t)).mono
        (F.mono (min_le_right _ _)) le_rfl
  have hi : Measurable (fun p : Iic t × Ω => Nat.floor (((p.1.val : ℝ≥0) : ℝ)*(2 : ℝ)^n)) :=
    (measurable_fst.subtype_val.coe_nnreal_real.mul_const _).nat_floor
  have hh := heval.comp (hi.prodMk measurable_snd)
  have hm : Measurable (fun p : Iic t × Ω => B (brownianDyadicLower n p.1.val) p.2) := by
    convert hh using 1
    funext p
    have hle : brownianDyadicLower n p.1.val ≤ t :=
      (brownianDyadicLower_le n p.1.val).trans p.1.prop
    change B (brownianDyadicLower n p.1.val) p.2 =
      B (min (brownianDyadicLower n p.1.val) t) p.2
    rw [min_eq_left hle]
  exact hm.stronglyMeasurable

variable [CompleteSpace V]

def sourceBrownianProgressiveRepresentative (B : ℝ≥0 → Ω → V) (t : ℝ≥0) (ω : Ω) : V :=
  limUnder atTop (fun n => B (brownianDyadicLower n t) ω)

theorem sourceBrownianProgressiveRepresentative_progressive
    (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → V)
    (hadapt : ∀ t, Measurable[F t] (B t)) :
    IsStronglyProgressive F (sourceBrownianProgressiveRepresentative B) := by
  intro t
  letI : MeasurableSpace Ω := F t
  exact StronglyMeasurable.limUnder (fun n => sourceBrownian_dyadicLower_progressive (mΩ := mΩ) F B hadapt n t)

theorem sourceBrownianProgressiveRepresentative_eq_of_continuous
    (B : ℝ≥0 → Ω → V) (ω : Ω) (hc : Continuous (fun t => B t ω)) :
    ∀ t, sourceBrownianProgressiveRepresentative B t ω = B t ω := by
  intro t
  exact (hc.continuousAt.tendsto.comp (brownianDyadicLower_tendsto t)).limUnder_eq

end ProSto.Brownian
