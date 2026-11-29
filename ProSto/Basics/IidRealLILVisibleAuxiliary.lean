import ProSto.Basics.IidRealLILProductBrownian

/-! Filtrations revealing only a measurable portion of the independent
auxiliary coordinate. This will expose exactly the already used intervals
at each embedding step, so a fresh endpoint coordinate stays independent of
the past. Brownian increments retain independence of these smaller fields.
-/

open MeasureTheory ProbabilityTheory Set ProSto.Brownian
open scoped NNReal ENNReal Topology

noncomputable section
namespace ProSto.Basics

def iidRealLILPullbackFiltration {Ω A : Type*} [mΩ : MeasurableSpace Ω] [mA : MeasurableSpace A]
    (F : Filtration ℝ≥0 mA) (f : Ω → A) (hf : Measurable f) : Filtration ℝ≥0 mΩ where
  seq t := MeasurableSpace.comap f (F t)
  mono' _ _ h := MeasurableSpace.comap_mono (F.mono h)
  le' t := (MeasurableSpace.comap_mono (F.le t)).trans hf.comap_le

def iidRealLILVisibleAuxiliaryFiltration {Ω A V : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace V]
    (B : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (B t)) (L : A → V) (hL : Measurable L) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (Ω × A)) :=
  iidRealLILPullbackFiltration (iidRealLILProductFiltration (A := V) B hm)
    (Prod.map id L) (measurable_id.prodMap hL)

theorem iidRealLILVisibleAuxiliaryFiltration_past {Ω A V : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace V]
    (B : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (B t)) (L : A → V) (hL : Measurable L) (t : ℝ≥0) :
    iidRealLILVisibleAuxiliaryFiltration B hm L hL t =
      MeasurableSpace.comap (fun z : Ω × A => ((fun u : Iic t => B u z.1), L z.2)) inferInstance := by
  change MeasurableSpace.comap _ (MeasurableSpace.comap _ _) = _
  rw [MeasurableSpace.comap_comp]
  rfl

theorem iidRealLILVisibleAuxiliaryFiltration_le {Ω A V : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace V]
    (B : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (B t)) (L : A → V) (hL : Measurable L) (t : ℝ≥0) :
    iidRealLILVisibleAuxiliaryFiltration B hm L hL t ≤ iidRealLILProductFiltration (A := A) B hm t := by
  rw [iidRealLILVisibleAuxiliaryFiltration_past]
  have hp : Measurable[iidRealLILProductFiltration (A := A) B hm t]
      (iidRealLILProductPast (A := A) B t) := measurable_iff_comap_le.mpr le_rfl
  have hf : Measurable (Prod.map (id : (Iic t → ℝ) → (Iic t → ℝ)) L) := measurable_id.prodMap hL
  exact measurable_iff_comap_le.mp (hf.comp hp)

theorem iidRealLILVisibleAuxiliaryFiltration_adapted {Ω A V : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace V]
    (B : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (B t)) (L : A → V) (hL : Measurable L) (t : ℝ≥0) :
    Measurable[iidRealLILVisibleAuxiliaryFiltration B hm L hL t] (fun z : Ω × A => B t z.1) := by
  have hh := iidRealLILProductFiltration_adapted (A := V) B hm t
  have hp : @Measurable (Ω × A) (Ω × V)
      (iidRealLILVisibleAuxiliaryFiltration B hm L hL t)
      (iidRealLILProductFiltration (A := V) B hm t) (Prod.map id L) :=
    measurable_iff_comap_le.mpr le_rfl
  exact hh.comp hp

theorem iidRealLILVisibleAuxiliary_filtered_Brownian {Ω A V : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace V]
    (P : Measure Ω) (R : Measure A) [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (L : A → V) (hL : Measurable L) :
    IsSourceFilteredBrownian 1 (P.prod R) (iidRealLILVisibleAuxiliaryFiltration B hm L hL)
      (fun t z (_ : Fin 1) => B t z.1) := by
  have hh := iidRealLIL_product_filtered_Brownian P R B hB hm
  refine ⟨?_, hh.continuous_ae, hh.zero_ae, hh.increment_law, ?_⟩
  · intro t
    have ha := iidRealLILVisibleAuxiliaryFiltration_adapted B hm L hL t
    letI : MeasurableSpace (Ω × A) := iidRealLILVisibleAuxiliaryFiltration B hm L hL t
    exact Measurable.of_eval fun _ => ha
  · intro s t hst
    exact indep_of_indep_of_le_right (hh.increment_indep s t hst)
      (iidRealLILVisibleAuxiliaryFiltration_le B hm L hL s)

theorem iidRealLILVisibleAuxiliaryFiltration_auxiliary {Ω A V : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace V]
    (B : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (B t)) (L : A → V) (hL : Measurable L) (t : ℝ≥0) :
    Measurable[iidRealLILVisibleAuxiliaryFiltration B hm L hL t] (fun z : Ω × A => L z.2) := by
  have hp : Measurable[iidRealLILVisibleAuxiliaryFiltration B hm L hL t]
      (fun z : Ω × A => ((fun u : Iic t => B u z.1), L z.2)) := by
    apply measurable_iff_comap_le.mpr
    rw [iidRealLILVisibleAuxiliaryFiltration_past]
  exact measurable_snd.comp hp

theorem iidRealLILVisibleAuxiliaryFiltration_mono {Ω A V W : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace V] [MeasurableSpace W]
    (B : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (B t))
    (L : A → V) (hL : Measurable L) (M : A → W) (hM : Measurable M)
    (f : W → V) (hf : Measurable f) (he : ∀ a, L a = f (M a)) (t : ℝ≥0) :
    iidRealLILVisibleAuxiliaryFiltration B hm L hL t ≤
      iidRealLILVisibleAuxiliaryFiltration B hm M hM t := by
  rw [iidRealLILVisibleAuxiliaryFiltration_past]
  have hp : Measurable[iidRealLILVisibleAuxiliaryFiltration B hm M hM t]
      (fun z : Ω × A => ((fun u : Iic t => B u z.1), M z.2)) := by
    apply measurable_iff_comap_le.mpr
    rw [iidRealLILVisibleAuxiliaryFiltration_past]
  have hmap := (measurable_id.prodMap hf).comp hp
  apply measurable_iff_comap_le.mp
  convert hmap using 1
  funext z
  exact Prod.ext rfl (he z.2)

end ProSto.Basics
