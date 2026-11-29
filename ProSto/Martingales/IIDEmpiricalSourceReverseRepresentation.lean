import ProSto.Martingales.IIDEmpiricalSourceFiltration

/-! The actual source empirical reverse martingale, from iid integrable
increments. The (*) enlargement and (**) exchangeability identities are
proved in the preceding independent stages, not assumed here. -/
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace ProSto.Martingales
noncomputable section

theorem iidSource_simple_condExp_summand
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Z : ℕ→Ω→ℝ) (hm : ∀ k, Measurable (Z k)) (hint : ∀ k, Integrable (Z k) μ)
    (hi : iIndepFun Z μ) (heq : ∀ i j, IdentDistrib (Z i) (Z j) μ μ)
    (n k : ℕ) (hk : k<n+1) :
    μ[Z k | MeasurableSpace.comap (iidSourceBlockSum Z n) inferInstance] =ᵐ[μ]
      μ[Z 0 | MeasurableSpace.comap (iidSourceBlockSum Z n) inferInstance] := by
  have h := iidSource_condExp_summand_sum (fun i : Fin (n+1)=>Z i.val)
    (fun i=>hm i) (fun i=>hint i) (hi.precomp Fin.val_injective)
    (fun i j=>heq i j) ⟨k,hk⟩ 0
  have hs : (fun ω=>∑ i : Fin (n+1), Z i ω)=iidSourceBlockSum Z n := by
    funext ω
    exact Fin.sum_univ_eq_sum_range (fun k=>Z k ω) (n+1)
  simpa only [hs, Fin.val_zero] using h

theorem iidSource_simple_condExp_mean
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Z : ℕ→Ω→ℝ) (hm : ∀ k, Measurable (Z k)) (hint : ∀ k, Integrable (Z k) μ)
    (hi : iIndepFun Z μ) (heq : ∀ i j, IdentDistrib (Z i) (Z j) μ μ) (n : ℕ) :
    μ[Z 0 | MeasurableSpace.comap (iidSourceBlockSum Z n) inferInstance] =ᵐ[μ]
      iidSourceMean Z n := by
  let G := MeasurableSpace.comap (iidSourceBlockSum Z n) inferInstance
  let : MeasurableSpace Ω := mΩ
  have hG : G≤ mΩ := (Finset.measurable_sum _ fun k _=>hm k).comap_le
  have hsumInt : Integrable (iidSourceBlockSum Z n) μ :=
    integrable_finsetSum _ fun k _=>hint k
  have hsumMeas : StronglyMeasurable[G] (iidSourceBlockSum Z n) :=
    (Measurable.of_comap_le le_rfl).stronglyMeasurable
  have hself : μ[iidSourceBlockSum Z n|G]=iidSourceBlockSum Z n :=
    condExp_of_stronglyMeasurable hG hsumMeas hsumInt
  have hsum := condExp_finsetSum (μ:=μ) (s:=Finset.range (n+1)) (fun k _=>hint k) G
  have hsumEq : (fun ω=>∑ k∈Finset.range (n+1), Z k ω)=∑ k∈Finset.range (n+1),Z k := by
    ext ω; simp
  rw [← hsumEq] at hsum
  change μ[iidSourceBlockSum Z n|G]=ᵐ[μ] _ at hsum
  rw [hself] at hsum
  have hterms' : ∀ᵐ ω ∂μ, ∀ k, k<n+1 → μ[Z k|G] ω=μ[Z 0|G] ω := by
    apply ae_all_iff.mpr
    intro k
    by_cases hk : k<n+1
    · exact (iidSource_simple_condExp_summand Z hm hint hi heq n k hk).mono fun ω h _=>h
    · exact ae_of_all μ fun _ h=>(hk h).elim
  filter_upwards [hsum,hterms'] with ω hω hωterms
  have he : iidSourceBlockSum Z n ω=(n+1 : ℕ)*μ[Z 0|G] ω := by
    calc
      _ = (∑ k∈Finset.range (n+1),μ[Z k|G]) ω := hω
      _ = ∑ k∈Finset.range (n+1),μ[Z 0|G] ω := by
        simp only [Finset.sum_apply]
        exact Finset.sum_congr rfl fun k hk=>hωterms k (Finset.mem_range.mp hk)
      _ = _ := by simp
  change μ[Z 0|G] ω=iidSourceBlockSum Z n ω/(n+1 : ℕ)
  rw [he]
  field_simp

theorem iidSource_past_future_independent
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (Z : ℕ→Ω→ℝ) (hm : ∀ k, Measurable (Z k)) (hi : iIndepFun Z μ) (n : ℕ) :
    Indep (iidSourcePastSigma Z n) (iidSourceFutureSigma Z n) μ := by
  apply indep_iSup_of_disjoint (fun k=>(hm k).comap_le) hi
  apply Set.disjoint_left.mpr
  intro k hlt hge
  exact (not_lt_of_ge (show n+1≤k from hge)) (show k<n+1 from hlt)

theorem iidSource_empirical_condExp_representation
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Z : ℕ→Ω→ℝ) (hm : ∀ k, Measurable (Z k)) (hint : ∀ k, Integrable (Z k) μ)
    (hi : iIndepFun Z μ) (heq : ∀ i j, IdentDistrib (Z i) (Z j) μ μ) (n : ℕ) :
    μ[Z 0|iidSourceEmpiricalSigma Z n]=ᵐ[μ] iidSourceMean Z n := by
  have hD : iidSourcePastSigma Z n ≤ mΩ := iSup_le fun k=>iSup_le fun _=>(hm k).comap_le
  have hH : iidSourceFutureSigma Z n ≤ mΩ := iSup_le fun k=>iSup_le fun _=>(hm k).comap_le
  have hG := (iidSourceBlockSum_past_measurable Z n).comap_le
  have hU := (iidSourcePastSigma_coordinate Z n 0 (by omega)).stronglyMeasurable
  exact (iidSource_condExp_enlargement (iidSourcePastSigma Z n)
    (MeasurableSpace.comap (iidSourceBlockSum Z n) inferInstance)
    (iidSourceFutureSigma Z n) hD hG hH (iidSource_past_future_independent Z hm hi n)
    (Z 0) (hint 0) hU).trans (iidSource_simple_condExp_mean Z hm hint hi heq n)

theorem iidSource_empirical_reverseMartingale
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Z : ℕ→Ω→ℝ) (hm : ∀ k, Measurable (Z k)) (hint : ∀ k, Integrable (Z k) μ)
    (hi : iIndepFun Z μ) (heq : ∀ i j, IdentDistrib (Z i) (Z j) μ μ) :
    SourceReverseMartingale (iidSourceEmpiricalSigma Z) (iidSourceMean Z) μ := by
  refine ⟨iidSourceEmpiricalSigma_decreasing Z, iidSourceEmpiricalSigma_le Z hm,
    fun n=>(iidSourceMean_measurable Z n).stronglyMeasurable,
    iidSourceMean_integrable Z hint, ?_⟩
  intro n
  have h₁ := condExp_congr_ae (m:=iidSourceEmpiricalSigma Z (n+1)) (iidSource_empirical_condExp_representation Z hm hint hi heq n).symm
  have ht := condExp_condExp_of_le (iidSourceEmpiricalSigma_decreasing Z (Nat.le_succ n))
    (iidSourceEmpiricalSigma_le Z hm n) (μ:=μ) (f:=Z 0)
  exact h₁.trans (ht.trans (iidSource_empirical_condExp_representation Z hm hint hi heq (n+1)))

end
end ProSto.Martingales
