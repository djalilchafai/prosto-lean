import ProSto.Brownian.SourceKolmogorovDenseExtension
import ProSto.Brownian.SourceKolmogorovDyadicConstants

/-! The source process restricted to the countable dyadics, its extension on
the common event, and the zero fallback and measurable sections. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal Classical
noncomputable section
namespace ProSto.Brownian

abbrev KolmogorovDyadicDomain := {s : unitInterval // KolmogorovDyadicPoint s}

private theorem original_dyadic_holder {Ω E : Type*} [NormedAddCommGroup E]
    (X : ℝ≥0 → Ω → E) (ω : Ω) (C : ℝ≥0) (γ : ℝ) (hγ : 0 < γ)
    (he : ∀ n i, kolmogorovEdgeNorm X n i ω ≤ C * (2:ℝ)^(-γ*n)) :
    ∃ K : ℝ≥0, HolderWith K γ.toNNReal (fun s : KolmogorovDyadicDomain => X (kolconUnitTime s) ω) := by
  let q := (1/2:ℝ)^γ
  let K := 2^γ * ((3+2*q/(1-q))*(C:ℝ))
  have hq : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq' : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hγ
  have hK : 0 ≤ K := by dsimp only [K]; positivity [sub_pos.mpr hq']
  let f (u : ℝ) := X u.toNNReal ω
  have eg (n i : ℕ) : (kolmogorovGridPoint n i).toNNReal = kolconDyadicTime n i := by
    apply NNReal.eq
    simp [kolmogorovGridPoint,kolconDyadicTime,show (0:ℝ) ≤ i/(2:ℝ)^n by positivity]
  have eqn (n : ℕ) : (2:ℝ)^(-γ*n) = q^n := by
    rw [show -γ*(n:ℝ) = -(γ*n) by ring, Real.rpow_neg (by norm_num), Real.rpow_mul (by norm_num),Real.rpow_natCast]
    dsimp only [q]
    rw [Real.div_rpow (by norm_num) (by norm_num),Real.one_rpow,one_div,inv_pow]
  have hEdge (n i : ℕ) (hi : i < 2^n) :
      dist (f (kolmogorovGridPoint n i)) (f (kolmogorovGridPoint n (i+1))) ≤ C*q^n := by
    rw [← eqn,dist_comm,dist_eq_norm]
    simpa only [f,eg,kolmogorovEdgeNorm] using he n ⟨i,hi⟩
  have htime (s : KolmogorovDyadicDomain) : f (s.val : ℝ) = X (kolconUnitTime s) ω := by
    have h : (s.val : ℝ).toNNReal = kolconUnitTime s := NNReal.eq (Real.coe_toNNReal _ s.val.2.1)
    simp only [f,h]
  have hordered (s t : KolmogorovDyadicDomain) (hst : s < t) :
      dist (X (kolconUnitTime s) ω) (X (kolconUnitTime t) ω) ≤ K*dist s t^γ := by
    obtain ⟨⟨n,hlo,hhi⟩,_⟩ := kolmogorov_dyadic_floor_ceiling_brackets s t hst
    obtain ⟨h₁,h₂,h₃⟩ := kolmogorov_dyadic_geometric_modulus f C γ C.property hγ hEdge s t hst s.property t.property n hlo hhi
    have h := h₁.trans (h₂.trans_le h₃)
    rw [htime s,htime t,dist_comm] at h
    have hd : dist s t = (t.val:ℝ) - (s.val:ℝ) := by
      rw [Subtype.dist_eq,Subtype.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (show (s.val:ℝ)≤t.val from hst.le))]
      ring
    simpa only [hd,K,q] using h
  refine ⟨⟨K,hK⟩,fun s t => ?_⟩
  have h : dist (X (kolconUnitTime s) ω) (X (kolconUnitTime t) ω) ≤ K*dist s t^γ := by
    rcases lt_trichotomy s t with hs | rfl | ht
    · exact hordered s t hs
    · simp [Real.zero_rpow hγ.ne']
    · simpa only [dist_comm] using hordered t s ht
  rw [Real.coe_toNNReal _ hγ.le]
  rw [edist_dist,edist_dist]
  let Knn : ℝ≥0 := ⟨K,hK⟩
  change ENNReal.ofReal _ ≤ (Knn : ℝ≥0∞) * (ENNReal.ofReal (dist s t))^γ
  have hK' : (Knn:ℝ≥0∞) = ENNReal.ofReal K := (ENNReal.ofReal_coe_nnreal (p := Knn)).symm
  rw [hK', ENNReal.ofReal_rpow_of_nonneg dist_nonneg hγ.le, ← ENNReal.ofReal_mul hK]
  exact ENNReal.ofReal_le_ofReal h

/-- The probability-one event is constructed from the original increment
moments. The raw dyadic path has every subcritical Hölder exponent on that
single event. Its unique continuous extension is selected there and zero is
selected off the event. Every section is a pointwise measurable limit. -/
theorem kolmogorov_source_dyadic_extension {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → E) (p ε c : ℝ)
    (hp : 0 < p) (hε : 0 < ε) (hX : ∀ t, Measurable (X t))
    (hM : ∀ s t : ℝ≥0, Integrable (fun ω => ‖X s ω-X t ω‖^p) P ∧
      (∫ ω, ‖X s ω-X t ω‖^p ∂P) ≤ c * |(s:ℝ)-(t:ℝ)|^(1+ε)) :
    let raw := fun ω (t : KolmogorovDyadicDomain) => X (kolconUnitTime t) ω
    ∃ (A : Set Ω) (Y : unitInterval → Ω → E), MeasurableSet A ∧ P A = 1 ∧
      (∀ ω ∈ A, UniformContinuous (raw ω) ∧
        (∀ t : KolmogorovDyadicDomain, Y t ω = raw ω t) ∧
        (∀ g : unitInterval → E, Continuous g → (∀ t : KolmogorovDyadicDomain, g t = raw ω t) →
          g = fun t => Y t ω)) ∧
      (∀ ω ∉ A, ∀ t, Y t ω = 0) ∧ (∀ ω, Continuous (fun t => Y t ω)) ∧
      (∀ ω ∈ A, ∀ γ, 0<γ → γ<ε/p → ∃ K : ℝ≥0, HolderWith K γ.toNNReal (raw ω) ∧
        HolderWith K γ.toNNReal (fun t => Y t ω)) ∧
      (∀ t, Measurable (Y t)) ∧
      (∀ t, ∃ u : ℕ → KolmogorovDyadicDomain, Tendsto (fun n => (u n).val) atTop (𝓝 t) ∧
        ∀ ω, Tendsto (fun n => if ω ∈ A then raw ω (u n) else 0) atTop (𝓝 (Y t ω))) := by
  classical
  obtain ⟨_,A,_,_,_,_,_,hA,hP,hcommon⟩ := kolmogorov_dyadic_common_event P X p ε c hp hε hM
  let G := ⋂ r, A r
  let raw := fun ω (t : KolmogorovDyadicDomain) => X (kolconUnitTime t) ω
  have hH (ω) (hω : ω ∈ G) (γ : ℝ) (hγ : 0<γ) (hg : γ<ε/p) :
      ∃ K : ℝ≥0, HolderWith K γ.toNNReal (raw ω) := by
    obtain ⟨r,_,hr⟩ := hcommon γ hγ hg
    exact original_dyadic_holder X ω _ γ hγ (hr ω hω)
  have hu (ω) (hω : ω ∈ G) : UniformContinuous (raw ω) := by
    have h : 0 < ε/p := div_pos hε hp
    obtain ⟨_,hK⟩ := hH ω hω (ε/p/2) (by positivity) (by linarith)
    exact hK.uniformContinuous (Real.toNNReal_pos.mpr (by positivity))
  let d := kolmogorov_dyadics_dense
  let Y (t : unitInterval) (ω : Ω) := if ω ∈ G then d.extend (raw ω) t else 0
  have hc (ω) : Continuous (fun t => Y t ω) := by
    by_cases hω : ω ∈ G
    · simpa only [Y,ite_eq_left hω] using (d.uniformContinuous_extend (hu ω hω)).continuous
    · simp only [Y,ite_eq_right hω]; exact continuous_const
  have heq (ω) (hω : ω∈G) (t : KolmogorovDyadicDomain) : Y t ω = raw ω t := by
    simpa only [Y,ite_eq_left hω] using d.extend_of_ind (hu ω hω) t
  have hlim (t : unitInterval) : ∃ u : ℕ → KolmogorovDyadicDomain,
      Tendsto (fun n => (u n).val) atTop (𝓝 t) ∧
      ∀ ω, Tendsto (fun n => if ω ∈ G then raw ω (u n) else 0) atTop (𝓝 (Y t ω)) := by
    obtain ⟨u,hd,ht⟩ := mem_closure_iff_seq_limit.mp (d t)
    refine ⟨fun n => ⟨u n,hd n⟩,ht,fun ω => ?_⟩
    have hfn (n) : Y (u n) ω = if ω ∈ G then raw ω ⟨u n,hd n⟩ else 0 := by
      by_cases hω : ω ∈ G
      · simpa only [ite_eq_left hω] using heq ω hω ⟨u n,hd n⟩
      · simp [Y,hω]
    simpa only [Function.comp_def,hfn] using ((hc ω).tendsto t).comp ht
  refine ⟨G,Y,hA,hP,fun ω hω => ⟨hu ω hω,heq ω hω,fun g hg he => ?_⟩,
    fun ω hω t => by simp [Y,hω],hc,fun ω hω γ hγ hg => ?_,fun t => ?_,hlim⟩
  · exact d.denseRange_subtypeVal.equalizer hg (hc ω) (funext fun t => (he t).trans (heq ω hω t).symm)
  · obtain ⟨K,hK⟩ := hH ω hω γ hγ hg
    refine ⟨K,hK,?_⟩
    simpa only [Y,ite_eq_left hω] using
      (kolmogorov_holder_dense_extension d (raw ω) K γ.toNNReal (Real.toNNReal_pos.mpr hγ) hK).2.2.1
  · obtain ⟨u,_,ht⟩ := hlim t
    exact measurable_of_tendsto_metrizable (f := fun n ω => if ω∈G then raw ω (u n) else 0)
      (fun n => (hX _).ite hA measurable_const) (tendsto_pi_nhds.mpr ht)

end ProSto.Brownian
