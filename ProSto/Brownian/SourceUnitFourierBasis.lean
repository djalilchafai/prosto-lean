import Mathlib.Analysis.Fourier.AddCircle
import ProSto.Brownian.UnitTrigGram
import ProSto.Brownian.SourcePrembHilbertConstruction

/-! Completeness of the real trigonometric Fourier basis on the original
Lebesgue unit interval, deduced from interval Parseval. -/
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace ProSto.Brownian

private abbrev unitFourierMeasure := (volume : Measure ℝ).restrict (Icc 0 1)

private theorem cosMem (n : ℤ) : MemLp (unitTrigCos n) 2 unitFourierMeasure :=
  MemLp.of_bound (unitTrigCos_continuous n).aestronglyMeasurable 1
    (Eventually.of_forall fun _ => by simpa [unitTrigCos, Real.norm_eq_abs] using abs_cos_le_one _)

private theorem sinMem (n : ℤ) : MemLp (unitTrigSin n) 2 unitFourierMeasure :=
  MemLp.of_bound (unitTrigSin_continuous n).aestronglyMeasurable 1
    (Eventually.of_forall fun _ => by simpa [unitTrigSin, Real.norm_eq_abs] using abs_sin_le_one _)

private def cosLp (n : ℤ) : SourcePreBrownianHilbert := (cosMem n).toLp (unitTrigCos n)
private def sinLp (n : ℤ) : SourcePreBrownianHilbert := (sinMem n).toLp (unitTrigSin n)

private theorem cosLp_ae (n : ℤ) : (cosLp n : ℝ → ℝ) =ᵐ[unitFourierMeasure] unitTrigCos n :=
  MemLp.coeFn_toLp _
private theorem sinLp_ae (n : ℤ) : (sinLp n : ℝ → ℝ) =ᵐ[unitFourierMeasure] unitTrigSin n :=
  MemLp.coeFn_toLp _

private theorem inner_interval {u v : SourcePreBrownianHilbert} {f g : ℝ → ℝ}
    (hu : (u : ℝ → ℝ) =ᵐ[unitFourierMeasure] f) (hv : (v : ℝ → ℝ) =ᵐ[unitFourierMeasure] g) :
    inner ℝ u v = ∫ x in (0:ℝ)..1, f x*g x := by
  rw [L2.inner_def,intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  exact integral_congr_ae ((hu.and hv).mono (fun x hx => by simp [hx.1,hx.2,mul_comm]))

/-- Frequency zero is the constant one. Positive integer n indexes
√2 cos(2πnx) and negative −n indexes √2 sin(2πnx). -/
def sourceUnitFourier : ℤ → SourcePreBrownianHilbert
  | .ofNat 0 => cosLp 0
  | .ofNat (n+1) => sqrt 2 • cosLp (n+1)
  | .negSucc n => sqrt 2 • sinLp (n+1)

private theorem cos_cos_nonneg (i j : ℕ) : inner ℝ (cosLp i) (cosLp j) =
    ((if i+j=0 then (1:ℝ) else 0) + (if i=j then 1 else 0))/2 := by
  rw [inner_interval (cosLp_ae i) (cosLp_ae j), unitTrig_cos_cos]
  simp only [show ((i:ℤ)+(j:ℤ)=0) ↔ i+j=0 by omega, show ((i:ℤ)-(j:ℤ)=0) ↔ i=j by omega]

private theorem zero_zero : inner ℝ (cosLp 0) (cosLp 0) = 1 := by
  simpa using cos_cos_nonneg 0 0

private theorem zero_succ (j : ℕ) : inner ℝ (cosLp 0) (cosLp (j.succ:ℕ)) = 0 := by
  simpa using cos_cos_nonneg 0 j.succ

private theorem succ_zero (i : ℕ) : inner ℝ (cosLp (i.succ:ℕ)) (cosLp 0) = 0 := by
  rw [real_inner_comm, zero_succ]

private theorem sin_sin_pos (i j : ℕ) : inner ℝ (sinLp (i.succ : ℕ)) (sinLp (j.succ : ℕ)) =
    (if i=j then (1:ℝ) else 0)/2 := by
  rw [inner_interval (sinLp_ae _) (sinLp_ae _), unitTrig_sin_sin]
  simp only [show (i.succ:ℤ)-(j.succ:ℤ)=0 ↔ i=j by omega,
    show (i.succ:ℤ)+(j.succ:ℤ) ≠ 0 by omega, ite_false, sub_zero]

private theorem sin_cos_zero (i j : ℤ) : inner ℝ (sinLp i) (cosLp j) = 0 :=
  (inner_interval (sinLp_ae _) (cosLp_ae _)).trans (unitTrig_sin_cos _ _)

private theorem cos_sin_zero (i j : ℤ) : inner ℝ (cosLp i) (sinLp j) = 0 := by
  rw [real_inner_comm, sin_cos_zero]

theorem sourceUnitFourier_orthonormal : Orthonormal ℝ sourceUnitFourier := by
  rw [orthonormal_iff_ite]
  intro i j
  rcases i with (_|i)|i <;> rcases j with (_|j)|j <;>
    simp only [sourceUnitFourier, real_inner_smul_left, real_inner_smul_right,
      ← Nat.cast_succ, sin_cos_zero, cos_sin_zero, sin_sin_pos, zero_zero, zero_succ, succ_zero, cos_cos_nonneg] <;>
    (try simp only [Int.ofNat_eq_natCast, Nat.cast_inj, Int.negSucc.injEq]) <;>
    split_ifs <;> first | (exfalso; omega) | (norm_num; try nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)])

private theorem orthogonal_trig_integrals {f : SourcePreBrownianHilbert}
    (hf : ∀ i, inner ℝ (sourceUnitFourier i) f = 0) (k : ℤ) :
    (∫ x in (0:ℝ)..1, unitTrigCos k x * f x) = 0 ∧
    (∫ x in (0:ℝ)..1, unitTrigSin k x * f x) = 0 := by
  have hpos (i : ℕ) :
      (∫ x in (0:ℝ)..1, unitTrigCos (i+1) x * f x) = 0 ∧
      (∫ x in (0:ℝ)..1, unitTrigSin (i+1) x * f x) = 0 := by
    have h₁ := hf (.ofNat (i+1))
    have h₂ := hf (.negSucc i)
    simp only [sourceUnitFourier, real_inner_smul_left, mul_eq_zero,
      (sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).ne', false_or] at h₁ h₂
    rw [← inner_interval (cosLp_ae _) (EventuallyEq.rfl (f := (f : ℝ → ℝ))),
      ← inner_interval (sinLp_ae _) (EventuallyEq.rfl (f := (f : ℝ → ℝ)))]
    exact ⟨h₁,h₂⟩
  rcases k with (_|i)|i
  · constructor
    · rw [← inner_interval (cosLp_ae _) (EventuallyEq.rfl (f := (f : ℝ → ℝ)))]
      exact hf 0
    · simp [unitTrigSin,unitTrigAngle]
  · exact_mod_cast hpos i
  · have negAngle (x : ℝ) : unitTrigAngle (.negSucc i) x = -unitTrigAngle (i+1) x := by
      simp [unitTrigAngle, Int.cast_negSucc]; ring
    simpa only [unitTrigCos, unitTrigSin, negAngle, Real.cos_neg, Real.sin_neg, neg_mul,
      intervalIntegral.integral_neg, neg_eq_zero] using hpos i

private theorem wave_product (k : ℤ) (x y : ℝ) :
    AddCircle.fourier k (x : AddCircle ((1:ℝ)-0)) • (y:ℂ) =
      ((unitTrigCos k x * y : ℝ) : ℂ) + ((unitTrigSin k x * y : ℝ) : ℂ) * Complex.I := by
  rw [AddCircle.fourier_coe_apply, smul_eq_mul]
  have he : 2 * (π:ℂ) * Complex.I * k * (x:ℂ) / (((1:ℝ)-0:ℝ):ℂ) =
      (unitTrigAngle k x : ℂ) * Complex.I := by
    simp [unitTrigAngle]; ring
  rw [he, Complex.exp_mul_I]
  simp only [unitTrigCos, unitTrigSin, Complex.ofReal_mul, Complex.ofReal_cos, Complex.ofReal_sin]
  ring

private theorem coeff_zero_of_orthogonal {f : SourcePreBrownianHilbert}
    (hf : ∀ i, inner ℝ (sourceUnitFourier i) f = 0) (n : ℤ) :
    AddCircle.fourierCoeffOn zero_lt_one (fun x => (f x : ℂ)) n = 0 := by
  have hi {g : ℝ → ℂ} (h : Integrable g unitFourierMeasure) : IntervalIntegrable g volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (by change Integrable g (volume.restrict (Ioc 0 1))
          rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]; exact h)
  have hc : Integrable (fun x => ((unitTrigCos (-n) x * f x : ℝ):ℂ)) unitFourierMeasure :=
    ((cosMem (-n)).integrable_mul (Lp.memLp f)).ofReal
  have hs : Integrable (fun x => ((unitTrigSin (-n) x * f x : ℝ):ℂ)) unitFourierMeasure :=
    ((sinMem (-n)).integrable_mul (Lp.memLp f)).ofReal
  rw [AddCircle.fourierCoeffOn_eq_integral]
  simp_rw [wave_product]
  rw [intervalIntegral.integral_add (hi hc) (hi (hs.mul_const Complex.I)),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, (orthogonal_trig_integrals hf (-n)).1,
    (orthogonal_trig_integrals hf (-n)).2]
  simp

/-- The real Fourier system, enumerated by the natural numbers, is a Hilbert
basis of the real space L²([0,1],dt). -/
theorem source_unit_fourier_hilbert_basis :
    ∃ e : HilbertBasis ℕ ℝ SourcePreBrownianHilbert, (e : ℕ → SourcePreBrownianHilbert) =
      sourceUnitFourier ∘ Equiv.intEquivNat.symm := by
  have ho := sourceUnitFourier_orthonormal.comp Equiv.intEquivNat.symm
    Equiv.intEquivNat.symm.injective
  have hK : (Submodule.span ℝ (Set.range (sourceUnitFourier ∘ Equiv.intEquivNat.symm)))ᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro f hf
    have hinner (i : ℤ) : inner ℝ (sourceUnitFourier i) f = 0 := by
      apply (Submodule.mem_orthogonal _ f).mp hf
      exact Submodule.subset_span ⟨Equiv.intEquivNat i, by simp⟩
    have hLp : MemLp (fun x => (f x:ℂ)) 2 (volume.restrict (Ioc (0:ℝ) 1)) := by
      rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]; exact (Lp.memLp f).ofReal
    have h := AddCircle.tsum_sq_fourierCoeffOn zero_lt_one hLp
    have hc (i : ℤ) : AddCircle.fourierCoeffOn zero_lt_one (fun x => (f x:ℂ)) i = 0 :=
      coeff_zero_of_orthogonal hinner i
    simp [hc, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
    change f = 0
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [inner_interval (u := f) (v := f) EventuallyEq.rfl EventuallyEq.rfl]
    simpa only [← pow_two] using h.symm
  exact ⟨HilbertBasis.mkOfOrthogonalEqBot ho hK, HilbertBasis.coe_mkOfOrthogonalEqBot _ _⟩

end ProSto.Brownian
