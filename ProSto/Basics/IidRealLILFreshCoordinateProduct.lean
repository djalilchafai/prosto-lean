import ProSto.Basics.IidRealLILAuxiliaryPrefixes
import ProSto.Basics.IidRealLILIndependenceTransport
import ProSto.Basics.IidRealLILProductIndependence

/-! A fresh interval coordinate is independent of the entire Brownian
sample and preceding interval history, by genuine product-array laws.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

noncomputable section
namespace ProSto.Basics

theorem iidRealLIL_fresh_coordinate_independent_product_prefix {Ω A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] (Q : Measure Ω) (G : Measure A)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure G] (n : ℕ) :
    IndepFun (fun z : Ω × (ℕ → A) => z.2 n)
      (fun z : Ω × (ℕ → A) => (z.1, iidRealLILAuxiliaryPrefix n z.2))
      (Q.prod (Measure.infinitePi (fun _ : ℕ => G))) := by
  let R := Measure.infinitePi (fun _ : ℕ => G)
  have hi := iidRealLIL_product_independence R Q (fun x : ℕ → A => x n)
    (iidRealLILAuxiliaryPrefix n) (measurable_pi_apply n) (iidRealLILAuxiliaryPrefix_measurable n)
    (iidRealLIL_fresh_coordinate_independent_prefix G n)
  have hh := iidRealLIL_indepFun_pullback (Q.prod R) (R.prod Q) Prod.swap
    (Measure.measurePreserving_swap (μ := Q) (ν := R))
    (fun z : (ℕ → A) × Ω => z.1 n)
    (fun z : (ℕ → A) × Ω => (iidRealLILAuxiliaryPrefix n z.1, z.2))
    ((measurable_pi_apply n).comp measurable_fst)
    (((iidRealLILAuxiliaryPrefix_measurable n).comp measurable_fst).prodMk measurable_snd) hi
  exact hh.comp measurable_id measurable_swap

end ProSto.Basics
