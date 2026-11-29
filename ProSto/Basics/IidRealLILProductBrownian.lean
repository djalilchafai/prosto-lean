import ProSto.Basics.IidRealLILProductFiltration
import ProSto.Basics.IidRealLILProductIndependence
import ProSto.Brownian.BrownianScalarExponentialMartingale

/-! Actual Brownian motion after adjoining independent random interval data.
The entire auxiliary coordinate is visible at time zero in the explicit
product filtration. Gaussian increments and independence of that enlarged
past are derived from product laws, with no coupling contract supplied.
-/

open MeasureTheory ProbabilityTheory Set Filter ProSto.Brownian
open scoped NNReal ENNReal Topology

noncomputable section
namespace ProSto.Basics

theorem iidRealLIL_product_isBrownian {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    (P : Measure Ω) (R : Measure A) [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) :
    IsBrownianReal (fun t (z : Ω × A) => B t z.1) (P.prod R) where
  hasLaw I := (hB.hasLaw I).comp (measurePreserving_fst (μ := P) (ν := R)).hasLaw
  cont := (measurePreserving_fst (μ := P) (ν := R)).quasiMeasurePreserving.ae hB.cont

theorem iidRealLIL_product_filtered_Brownian {Ω A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A]
    (P : Measure Ω) (R : Measure A) [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t)) :
    IsSourceFilteredBrownian 1 (P.prod R) (iidRealLILProductFiltration (A := A) B hm)
      (fun t z (_ : Fin 1) => B t z.1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t
    have hh := iidRealLILProductFiltration_adapted (A := A) B hm t
    letI : MeasurableSpace (Ω × A) := iidRealLILProductFiltration (A := A) B hm t
    exact Measurable.of_eval fun _ => hh
  · filter_upwards [(iidRealLIL_product_isBrownian P R B hB).cont] with z hz
    exact continuous_pi fun _ => hz
  · filter_upwards [(measurePreserving_fst (μ := P) (ν := R)).quasiMeasurePreserving.ae
      hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with z hz
    exact funext fun _ => hz
  · intro s t hst
    exact ((scalarBrownian_finOne_filtered hB hm).increment_law s t hst).comp
      (measurePreserving_fst (μ := P) (ν := R)).hasLaw
  · intro s t hst
    let X : Ω → Fin 1 → ℝ := fun ω _ => B t ω - B s ω
    let Y : Ω → Iic s → ℝ := fun ω u => B u ω
    have hX : Measurable X := Measurable.of_eval fun _ => (hm t).sub (hm s)
    have hY : Measurable Y := Measurable.of_eval fun u => hm u
    have hXY : IndepFun X Y P := by
      have hh := (hB.toIsPreBrownianReal.indepFun_shift s).comp
        (show Measurable (fun f : ℝ≥0 → ℝ => fun _ : Fin 1 => f (t-s)) from
          Measurable.of_eval fun _ => measurable_pi_apply _) measurable_id
      simpa only [X, Y, Function.comp_def, id_eq, add_tsub_cancel_of_le hst.le] using hh
    have hh := iidRealLIL_product_independence P R X Y hX hY hXY
    exact (IndepFun_iff_Indep _ _ _).mp hh

end ProSto.Basics
