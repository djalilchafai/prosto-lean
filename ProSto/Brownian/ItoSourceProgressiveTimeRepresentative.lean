import ProSto.Brownian.ItoSourceCadlagPastApproximation

/-! An actual progressively measurable representative of an adapted
AE-càdlàg integrand in its time × probability equivalence class. This is
not claimed to be a fixed-time modification at every jump time. No energy
or integrability premise is needed for this local-domain prerequisite. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

abbrev sourceItoProgressiveRepresentative (H : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  sourceBrownianProgressiveRepresentative H

theorem sourceItoProgressiveRepresentative_progressive
    (F : Filtration ℝ≥0 mΩ) (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H) :
    IsStronglyProgressive F (sourceItoProgressiveRepresentative H) :=
  sourceBrownianProgressiveRepresentative_progressive F H hH

lemma sourceItoPastDyadic_joint_measurable (H : ℝ≥0 → Ω → ℝ)
    (hH : ∀ t, Measurable (H t)) (n : ℕ) :
    Measurable (fun p : ℝ≥0 × Ω => H (brownianDyadicLower n p.1) p.2) := by
  have hi : Measurable (fun p : ℝ≥0 × Ω => Nat.floor ((p.1 : ℝ)*(2 : ℝ)^n)) :=
    (measurable_fst.coe_nnreal_real.mul_const _).nat_floor
  have he : Measurable (fun p : ℕ × Ω => H ((p.1 : ℝ≥0)/2^n) p.2) :=
    measurable_from_prod_countable_right (fun k => by
      change Measurable (H ((k : ℝ≥0)/2^n))
      exact hH _)
  exact he.comp (hi.prodMk measurable_snd)

lemma sourceItoProgressiveRepresentative_joint_measurable (H : ℝ≥0 → Ω → ℝ)
    (hH : ∀ t, Measurable (H t)) :
    Measurable (fun p : ℝ≥0 × Ω => sourceItoProgressiveRepresentative H p.1 p.2) := by
  exact (StronglyMeasurable.limUnder
    (fun n => (sourceItoPastDyadic_joint_measurable H hH n).stronglyMeasurable)).measurable

lemma sourceItoProgressiveRepresentative_path_time_ae
    (H : ℝ≥0 → Ω → ℝ) (ω : Ω) (hc : IsCadlag (fun t => H t ω)) (T : ℝ≥0) :
    ∀ᵐ r ∂((volume : Measure ℝ).restrict (Ioc 0 (T : ℝ))),
      sourceItoProgressiveRepresentative H (Real.toNNReal r) ω=H (Real.toNNReal r) ω := by
  filter_upwards [itoSource_cadlag_global_past_dyadic_time_ae (fun t => H t ω) hc T] with r hr
  exact hr.limUnder_eq

lemma itoSource_product_ae_of_fibers
    (μ : Measure ℝ) [SFinite μ] (P : Measure Ω) [SFinite P]
    (f g : ℝ × Ω → ℝ) (hf : Measurable f) (hg : AEMeasurable g (μ.prod P))
    (heq : ∀ᵐ ω ∂P, ∀ᵐ r ∂μ, f (r,ω)=g (r,ω)) : f =ᵐ[μ.prod P] g := by
  let J := hg.mk g
  have hJ : g =ᵐ[μ.prod P] J := hg.ae_eq_mk
  have hswap : (fun p : Ω × ℝ => g (p.2,p.1)) =ᵐ[P.prod μ] (fun p => J (p.2,p.1)) :=
    (Measure.measurePreserving_swap (μ := P) (ν := μ)).quasiMeasurePreserving.ae hJ
  have hJs : ∀ᵐ ω ∂P, ∀ᵐ r ∂μ, g (r,ω)=J (r,ω) := Measure.ae_ae_of_ae_prod hswap
  have hset : MeasurableSet {p : ℝ × Ω | f p=J p} := measurableSet_eq_fun hf hg.measurable_mk
  have hright : ∀ᵐ ω ∂P, ∀ᵐ r ∂μ, f (r,ω)=J (r,ω) := by
    filter_upwards [heq,hJs] with ω hω hj
    filter_upwards [hω,hj] with r hr hJr
    exact hr.trans hJr
  have hleft : f =ᵐ[μ.prod P] J :=
    (Measure.ae_prod_iff_ae_ae hset).mpr ((Measure.ae_ae_comm hset).mpr hright)
  exact hleft.trans hJ.symm

/-- Equality in the actual finite time × original-probability class is
 derived from source paths, not supplied as a modification contract. -/
theorem sourceItoProgressiveRepresentative_product_ae
    (P : Measure Ω) [IsProbabilityMeasure P]
    (H : ℝ≥0 → Ω → ℝ) (hH : ∀ t, Measurable (H t))
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) (T : ℝ≥0) :
    (fun p : ℝ × Ω => sourceItoProgressiveRepresentative H (Real.toNNReal p.1) p.2)
      =ᵐ[itoSourceTimeProbability P T] (fun p => H (Real.toNNReal p.1) p.2) := by
  have hclock : Measurable (fun p : ℝ × Ω => (Real.toNNReal p.1,p.2)) :=
    (measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd
  have hp := (sourceItoProgressiveRepresentative_joint_measurable H hH).comp hclock
  apply itoSource_product_ae_of_fibers ((volume : Measure ℝ).restrict (Ioc 0 (T : ℝ))) P _ _ hp
    (itoSourceTimeProbability_aemeasurable P H hH hc T)
  filter_upwards [hc] with ω hω
  exact sourceItoProgressiveRepresentative_path_time_ae H ω hω T

end
end ProSto.Brownian
