import ProSto.Basics.StableUniversalityAffineClusterTransport
import ProSto.Basics.StableUniversalityTwoSeparatedConcentrations

/-! Universal normalization obstruction for the actual primitive iid walk.
All cluster and remainder estimates are derived; every deterministic centering
and positive-all-indices normalizer is allowed, with NO asymptotic scale premise.
The conclusion excludes every atomless scalar weak limit, hence supplies the
needed scalar obstruction for stable trajectory-universality readings. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Basics

set_option backward.isDefEq.respectTransparency.types false in
theorem stableUniversality_no_atomless_full_sequence_limit
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hl : ∀ i, HasLaw (X i) stableUniversalityLacunaryLaw P)
    (a b : ℕ → ℝ) (ha : ∀ n, 0<a n)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    ¬ TendstoInDistribution (stableUniversalityNormalizedSum X a b) atTop id (fun _ => P) ν := by
  intro hconv
  let nseq : ℕ → ℕ := fun k => stableUniversalitySampleSize (k+1)
  have hnseq : Tendsto nseq atTop atTop := stableUniversalitySampleSize_tendsto.comp (tendsto_add_atTop_nat 1)
  let M : ℕ → ProbabilityMeasure ℝ := fun k =>
    ⟨P.map (stableUniversalityNormalizedSum X a b (nseq k)),
      (Measure.isProbabilityMeasure_map_iff (stableUniversalityNormalizedSum_measurable X hm a b (nseq k)).aemeasurable).mpr inferInstance⟩
  let N : ProbabilityMeasure ℝ := ⟨ν,inferInstance⟩
  let : NullSingletonClass (N : Measure ℝ) := by change NullSingletonClass ν;infer_instance
  have hweak : Tendsto M atTop (𝓝 N) := by
    have hN : N = (ν.map id).toProbabilityMeasure := Subtype.ext Measure.map_id.symm
    rw [hN]
    exact hconv.tendsto.comp hnseq
  let c : ℕ → ℝ := fun k => -b (nseq k)/a (nseq k)
  let s : ℕ → ℝ := fun k => stableUniversalityAtom (k+1)/a (nseq k)
  let e : ℕ → ℝ := fun k => 1/((k : ℝ)+1)
  have hs (k : ℕ) : 0<s k := div_pos (stableUniversalityAtom_pos _) (ha _)
  have he0 (k : ℕ) : 0≤e k := by dsimp [e];positivity
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hclusters := stableUniversalityOriginalSum_cluster_bounds X P hm hi hl
  have hS (n : ℕ) : Measurable (stableUniversalityOriginalSum X n) :=
    Finset.measurable_sum _ (fun i _ => hm i)
  have hfun (n : ℕ) : stableUniversalityNormalizedSum X a b n=
      (fun ω => (stableUniversalityOriginalSum X n ω-b n)/a n) := by funext ω;rfl
  have h0 : ∀ᶠ k in atTop, ENNReal.ofReal stableUniversalityClusterMass≤(M k : Measure ℝ)
      (Icc (c k-s k*e k) (c k+s k*e k)) := by
    filter_upwards [hclusters.1] with k hk
    have hh : stableUniversalityClusterMass≤P.real {ω |
        |stableUniversalityOriginalSum X (nseq k) ω-0|≤stableUniversalityAtom (k+1)*e k} := by
      simpa only [nseq,e,sub_zero,mul_one_div] using hk
    have ht := stableUniversality_affine_cluster_measure P (stableUniversalityOriginalSum X (nseq k)) (hS _)
      0 (stableUniversalityAtom (k+1)) (e k) (a (nseq k)) (b (nseq k)) stableUniversalityClusterMass (ha _) hh
    rw [←hfun (nseq k)] at ht
    simpa only [M,ProbabilityMeasure.coe_mk,c,s,zero_sub] using ht
  have h1 : ∀ᶠ k in atTop, ENNReal.ofReal stableUniversalityClusterMass≤(M k : Measure ℝ)
      (Icc (c k+s k-s k*e k) (c k+s k+s k*e k)) := by
    filter_upwards [hclusters.2] with k hk
    have hh : stableUniversalityClusterMass≤P.real {ω |
        |stableUniversalityOriginalSum X (nseq k) ω-stableUniversalityAtom (k+1)|≤
          stableUniversalityAtom (k+1)*e k} := by
      simpa only [nseq,e,mul_one_div] using hk
    have ht := stableUniversality_affine_cluster_measure P (stableUniversalityOriginalSum X (nseq k)) (hS _)
      (stableUniversalityAtom (k+1)) (stableUniversalityAtom (k+1)) (e k) (a (nseq k)) (b (nseq k))
      stableUniversalityClusterMass (ha _) hh
    have hcentre : (stableUniversalityAtom (k+1)-b (nseq k))/a (nseq k)=c k+s k := by
      dsimp [c,s]
      ring
    rw [hcentre] at ht
    rw [←hfun (nseq k)] at ht
    simpa only [M,ProbabilityMeasure.coe_mk,s] using ht
  exact stableUniversality_two_clusters_no_atomless_limit M N hweak c s e hs he0 he
    stableUniversalityClusterMass_pos h0 h1

end ProSto.Basics
