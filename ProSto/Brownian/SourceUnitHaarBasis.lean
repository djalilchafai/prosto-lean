import ProSto.Brownian.LevyHaarTimeCoordinates
import ProSto.Brownian.SourcePrembHilbertConstruction
import ProSto.Brownian.WienerIntegralStepDensity

/-! Completeness of the normalized constant and dyadic Haar wavelets in
Lebesgue L² on the actual source interval [0,1]. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace ProSto.Brownian

private abbrev intervalSet := Icc (0 : ℝ) 1
private abbrev intervalMeasure := (volume : Measure ℝ).restrict intervalSet

private def restrictToUnit (g : ActualBrownianHilbert) : SourcePreBrownianHilbert :=
  ((Lp.memLp g).mono_measure Measure.restrict_le_self).toLp g

private def extendFromUnit (f : SourcePreBrownianHilbert) : ActualBrownianHilbert :=
  ((memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr (Lp.memLp f)).toLp
    (intervalSet.indicator (f : ℝ → ℝ))

private theorem extendFromUnit_ae (f : SourcePreBrownianHilbert) :
    (extendFromUnit f : ℝ → ℝ) =ᵐ[volume] intervalSet.indicator (f : ℝ → ℝ) :=
  MemLp.coeFn_toLp _

private theorem restrictToUnit_ae (g : ActualBrownianHilbert) :
    (restrictToUnit g : ℝ → ℝ) =ᵐ[intervalMeasure] (g : ℝ → ℝ) := MemLp.coeFn_toLp _

private theorem unit_inner (f : SourcePreBrownianHilbert) (g : ActualBrownianHilbert) :
    inner ℝ (restrictToUnit g) f = inner ℝ g (extendFromUnit f) := by
  rw [L2.inner_def, L2.inner_def]
  calc
    _ = ∫ x in intervalSet, g x * f x := integral_congr_ae <|
      (restrictToUnit_ae g).mono (fun x hx => by simp [hx, mul_comm])
    _ = ∫ x, intervalSet.indicator (fun x => g x * f x) x := (integral_indicator measurableSet_Icc).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [extendFromUnit_ae f] with x hx
      by_cases h : x ∈ intervalSet <;> simp [hx, h, mul_comm]

private theorem cell_zero_outside (j k : ℕ) (hk : k < 2^j) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ∉ intervalSet → levyDyadicCell j k x = 0 := by
  have ht : levyDyadicPoint j (k+1) ≤ 1 := by
    rw [levyDyadicPoint, div_le_one (by positivity)]
    exact_mod_cast hk
  have hc : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ Ioc (levyDyadicPoint j k) (levyDyadicPoint j (k+1)) →
      levyDyadicCell j k x = 0 := indicatorConstLp_coeFn_notMem
        (hs := measurableSet_Ioc) (hμs := brownian_volume_Ioc_finite _ _)
  apply hc.mono
  intro x hx hxout
  apply hx
  exact fun h => hxout ⟨(levyDyadicPoint_nonneg j k).trans h.1.le, h.2.trans ht⟩

private theorem haar_zero_outside (n : ℕ) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ∉ intervalSet → levyHaarSequence n x = 0 := by
  by_cases hn : n = 0
  · subst n
    simpa [levyHaarSequence, levyDyadicCell, levyDyadicPoint] using
      cell_zero_outside 0 0 (by norm_num)
  · let j := Nat.log 2 n
    let k := n - 2^j
    have hk : k < 2^j := by
      have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
      change n < 2^(j+1) at h
      rw [pow_succ] at h
      dsimp [k]
      omega
    change ∀ᵐ x ∂(volume : Measure ℝ), x ∉ intervalSet → (levyHaarSequence n) x = 0
    have heq : levyHaarSequence n = (Real.sqrt 2)^j •
        (levyDyadicCell (j+1) (2*k) - levyDyadicCell (j+1) (2*k+1)) := by
      simp [levyHaarSequence, hn, j, k, levyHaarWavelet_cells]
    rw [heq]
    filter_upwards [cell_zero_outside (j+1) (2*k) (by rw [pow_succ]; omega),
      cell_zero_outside (j+1) (2*k+1) (by rw [pow_succ]; omega),
      Lp.coeFn_sub (levyDyadicCell (j+1) (2*k)) (levyDyadicCell (j+1) (2*k+1)),
      Lp.coeFn_smul ((Real.sqrt 2)^j) (levyDyadicCell (j+1) (2*k) - levyDyadicCell (j+1) (2*k+1))]
      with x h₁ h₂ h₃ h₄ hx
    rw [h₄, Pi.smul_apply, h₃, Pi.sub_apply, h₁ hx, h₂ hx, sub_self, smul_zero]

/-- The constant function followed by the level-ordered normalized dyadic
wavelets, viewed as members of the source time Hilbert space. -/
def sourceUnitHaar (n : ℕ) : SourcePreBrownianHilbert := restrictToUnit (levyHaarSequence n)

private theorem extend_sourceUnitHaar (n : ℕ) : extendFromUnit (sourceUnitHaar n) = levyHaarSequence n := by
  apply Lp.ext
  have h := (ae_restrict_iff' measurableSet_Icc).mp (restrictToUnit_ae (levyHaarSequence n))
  filter_upwards [extendFromUnit_ae (sourceUnitHaar n), h, haar_zero_outside n] with x he hr hz
  by_cases hx : x ∈ intervalSet
  · rw [he, indicator_of_mem hx]
    exact hr hx
  · simp [he, hx, hz hx]

theorem sourceUnitHaar_orthonormal : Orthonormal ℝ sourceUnitHaar := by
  rw [orthonormal_iff_ite] at *
  intro i j
  rw [show inner ℝ (sourceUnitHaar i) (sourceUnitHaar j) = inner ℝ (levyHaarSequence i)
    (extendFromUnit (sourceUnitHaar j)) from unit_inner _ _, extend_sourceUnitHaar]
  exact (orthonormal_iff_ite.mp levyHaarSequence_orthonormal) i j


private theorem unit_haar_complete :
    (Submodule.span ℝ (range sourceUnitHaar))ᗮ = ⊥ := by
  apply le_antisymm _ bot_le
  intro f hf
  let F := extendFromUnit f
  have horth (n : ℕ) : inner ℝ F (levyHaarSequence n) = 0 := by
    rw [real_inner_comm, ← unit_inner]
    exact (Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span (mem_range_self n))
  have primitive (t : unitInterval) : (∫ x in (0 : ℝ)..(t : ℝ), F x) = 0 := by
    let v := levyHaarTimeCoordinates t
    have hs := levyHaarSequence_orthonormal.orthogonalFamily.hasSum_linearIsometry v
    change HasSum (fun n => v n • levyHaarSequence n) (levyHaarSynthesis v) at hs
    have hi := (innerSL ℝ F).hasSum hs
    change HasSum (fun n => inner ℝ F (v n • levyHaarSequence n)) (inner ℝ F (levyHaarSynthesis v)) at hi
    simp only [real_inner_smul_right, horth, mul_zero] at hi
    have hzero := hi.unique (hasSum_zero (β := ℕ) (α := ℝ))
    rw [show levyHaarSynthesis v = brownianIntervalVector 0 t from levyHaarTimeCoordinates_synthesis t,
      real_inner_comm, brownianIntervalVector, L2.inner_indicatorConstLp_one] at hzero
    rw [intervalIntegral.integral_of_le t.2.1]
    exact hzero
  have hInt : IntervalIntegrable (fun x => F x) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (integrableOn_Lp_of_measure_ne_top F (by norm_num) (brownian_volume_Ioc_finite 0 1))
  have hd := hInt.ae_hasDerivAt_integral
  have hmem : ∀ᵐ x ∂intervalMeasure, x ∈ Ioo (0 : ℝ) 1 := by
    change ∀ᵐ x ∂(volume : Measure ℝ).restrict (Icc 0 1), x ∈ Ioo (0 : ℝ) 1
    rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := (volume : Measure ℝ)))]
    exact ae_restrict_mem measurableSet_Ioo
  have hzero : (f : ℝ → ℝ) =ᵐ[intervalMeasure] 0 := by
    filter_upwards [hmem, hd.filter_mono Measure.restrict_le_self.absolutelyContinuous.ae_le,
      (extendFromUnit_ae f).filter_mono Measure.restrict_le_self.absolutelyContinuous.ae_le]
      with x hx hdx he
    have hD := hdx (by simpa [uIcc_of_le zero_le_one] using Ioo_subset_Icc_self hx)
      0 (by simp)
    have hg : (fun y => ∫ z in (0 : ℝ)..y, F z) =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact primitive ⟨y, Ioo_subset_Icc_self hy⟩
    have hz : F x = 0 := hD.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hg)
    change extendFromUnit f x = _ at hz
    rw [he, indicator_of_mem (Ioo_subset_Icc_self hx)] at hz
    exact hz
  exact Lp.ext (hzero.trans (Lp.coeFn_zero ℝ 2 intervalMeasure).symm)

/-- The normalized Haar wavelets and constant form a Hilbert basis on [0,1]. -/
theorem source_unit_haar_hilbert_basis :
    ∃ e : HilbertBasis ℕ ℝ SourcePreBrownianHilbert, (e : ℕ → SourcePreBrownianHilbert) =
      sourceUnitHaar :=
  ⟨HilbertBasis.mkOfOrthogonalEqBot sourceUnitHaar_orthonormal unit_haar_complete,
    HilbertBasis.coe_mkOfOrthogonalEqBot _ _⟩

end ProSto.Brownian
