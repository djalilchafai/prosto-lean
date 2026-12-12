import ProSto.Markov.SourceLatticeWalkMultinomial
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Simple random walk on `ℤ^d`, `ch-markov.tex` lines 4062–4099: Fourier inversion on `ℤ^d`
over the unit cube `[0,1)^d`, the computation `G(0,0) = lim_{ρ↑1} ∑ ρⁿ P(ε₁+⋯+εₙ=0)
= lim_{ρ↑1} ∫ d/∑ₖ(1-ρcos 2πxₖ) dx = ∫ d/∑ₖ(1-cos 2πxₖ) dx`, the exchange of limit and
integral (monotone/dominated convergence), the localization of the singularity at the origin
of the torus, and the dimension criterion (finite iff `r^{d-3}` integrable at `0` iff `d ≥ 3`).
The last equivalence is obtained from the Green identity proved here together with the
accepted recurrence/transience classification of the walk (not by spherical coordinates). -/

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

/-- The unit cube `[0,1)^d`. -/
def unitCube (d : ℕ) : Set (Fin d → ℝ) := Set.pi Set.univ fun _ => Set.Ico (0 : ℝ) 1

/-- `⟨z, x⟩ = ∑ zₖ xₖ` for `z ∈ ℤ^d`, `x ∈ ℝ^d`. -/
def latticePairing {d : ℕ} (z : Fin d → ℤ) (x : Fin d → ℝ) : ℝ := ∑ k, (z k : ℝ) * x k

theorem integral_Ico_exp_int (m : ℤ) :
    ∫ t in Set.Ico (0 : ℝ) 1, Complex.exp (2 * Real.pi * Complex.I * m * t) =
      if m = 0 then 1 else 0 := by
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  split_ifs with hm
  · subst hm; simp
  · have hc : (2 * Real.pi * Complex.I * m : ℂ) ≠ 0 := by
      have : (m : ℂ) ≠ 0 := by exact_mod_cast hm
      simp [Real.pi_ne_zero, Complex.I_ne_zero, this]
    rw [integral_exp_mul_complex hc]
    have : Complex.exp (2 * Real.pi * Complex.I * m * (1 : ℝ)) = 1 := by
      rw [Complex.ofReal_one, mul_one, show (2 * Real.pi * Complex.I * m : ℂ) = m * (2 * Real.pi * Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I m
    rw [this]; simp

theorem integral_unitCube_exp_pairing {d : ℕ} (m : Fin d → ℤ) :
    ∫ x in unitCube d, Complex.exp (2 * Real.pi * Complex.I * latticePairing m x) =
      if m = 0 then 1 else 0 := by
  have hvol : (volume : Measure (Fin d → ℝ)).restrict (unitCube d) =
      Measure.pi fun _ => volume.restrict (Set.Ico (0 : ℝ) 1) := by
    rw [unitCube, volume_pi, Measure.restrict_pi_pi]
  have hprod (x : Fin d → ℝ) : Complex.exp (2 * Real.pi * Complex.I * latticePairing m x) =
      ∏ k, Complex.exp (2 * Real.pi * Complex.I * (m k) * (x k)) := by
    rw [← Complex.exp_sum, latticePairing]; push_cast; rw [Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun k _ => by ring
  simp_rw [hprod, hvol]
  rw [integral_fintype_prod_eq_prod (f := fun k (t : ℝ) => Complex.exp (2 * Real.pi * Complex.I * (m k) * t))]
  simp_rw [integral_Ico_exp_int]
  by_cases h : m = 0
  · subst h; simp
  · simp only [h, ite_false]
    obtain ⟨k, hk⟩ : ∃ k, m k ≠ 0 := by by_contra! h'; exact h (funext h')
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

theorem volume_unitCube (d : ℕ) : volume (unitCube d) = 1 := by
  rw [unitCube, volume_pi_pi]; simp

theorem latticePairing_sub {d : ℕ} (z w : Fin d → ℤ) (x : Fin d → ℝ) :
    latticePairing (z - w) x = latticePairing z x - latticePairing w x := by
  simp only [latticePairing, Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]

/-- Characteristic function of a `ℤ^d`-valued random variable as the series
`φ_Z(x) = ∑_z e^{-2πi⟨z,x⟩} P(Z=z)`. -/
def latticeCharSeries {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (Z : Ω → Fin d → ℤ) (x : Fin d → ℝ) : ℂ :=
  ∑' z, Complex.exp (-(2 * Real.pi * Complex.I * latticePairing z x)) *
    ((P {ω | Z ω = z}).toReal : ℂ)

theorem summable_atoms_toReal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} (Z : Ω → Fin d → ℤ) (hZ : Measurable Z) :
    Summable fun z => (P {ω | Z ω = z}).toReal := by
  apply ENNReal.summable_toReal
  have h := probabilityMeasure_atom_sum (P.map Z) inferInstance
  simp only [Measure.map_apply hZ (measurableSet_singleton _)] at h
  change ∑' z, P {ω | Z ω = z} ≠ ⊤
  rw [show (fun z => P {ω | Z ω = z}) = fun z => P (Z ⁻¹' {z}) from rfl, h]
  exact ENNReal.one_ne_top

/-- Lines 4066–4070: Fourier inversion on `ℤ^d`, with both expressions of `φ_Z`. -/
theorem lattice_fourier_inversion {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} (Z : Ω → Fin d → ℤ) (hZ : Measurable Z) (z : Fin d → ℤ) :
    ((P {ω | Z ω = z}).toReal : ℂ) =
      ∫ x in unitCube d, Complex.exp (2 * Real.pi * Complex.I * latticePairing z x) *
        latticeCharSeries P Z x := by
  have hs := summable_atoms_toReal P Z hZ
  let F : (Fin d → ℤ) → (Fin d → ℝ) → ℂ := fun w x =>
    ((P {ω | Z ω = w}).toReal : ℂ) * Complex.exp (2 * Real.pi * Complex.I * latticePairing (z - w) x)
  have hF (x : Fin d → ℝ) : Complex.exp (2 * Real.pi * Complex.I * latticePairing z x) *
      latticeCharSeries P Z x = ∑' w, F w x := by
    rw [latticeCharSeries, ← tsum_mul_left]
    refine tsum_congr fun w => ?_
    simp only [F, latticePairing_sub]
    rw [mul_left_comm, ← mul_assoc, ← Complex.exp_add]
    push_cast; ring_nf
  have hcont (w : Fin d → ℤ) : Continuous (F w) := by
    unfold F latticePairing; fun_prop
  have hnorm (w : Fin d → ℤ) (x : Fin d → ℝ) : ‖F w x‖ = (P {ω | Z ω = w}).toReal := by
    simp only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    rw [show (2 * Real.pi * Complex.I * (latticePairing (z - w) x : ℂ)) =
      ((2 * Real.pi * latticePairing (z - w) x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hfin : volume (unitCube d) < ⊤ := by rw [volume_unitCube]; exact ENNReal.one_lt_top
  have hint (w : Fin d → ℤ) : Integrable (F w) (volume.restrict (unitCube d)) := by
    have : IsFiniteMeasure (volume.restrict (unitCube d)) := ⟨by simpa using hfin⟩
    exact Integrable.mono' (integrable_const ((P {ω | Z ω = w}).toReal))
      (hcont w).aestronglyMeasurable (ae_of_all _ fun x => (hnorm w x).le)
  have hcube : (volume.restrict (unitCube d)).real Set.univ = 1 := by
    simp [Measure.real, volume_unitCube]
  simp_rw [hF]
  rw [← integral_tsum_of_summable_integral_norm hint]
  · have hterm (w : Fin d → ℤ) : ∫ x in unitCube d, F w x =
        if w = z then ((P {ω | Z ω = z}).toReal : ℂ) else 0 := by
      simp only [F]
      rw [integral_const_mul, integral_unitCube_exp_pairing]
      by_cases h : w = z
      · subst h; simp
      · have : z - w ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
        simp [h, this]
    simp_rw [hterm]
    rw [tsum_ite_eq]
  · simp_rw [hnorm, integral_const, hcube, one_smul]
    exact hs

/-- `φ_Z(x) = E(e^{-2πi⟨x,Z⟩}) = ∑_z e^{-2πi⟨z,x⟩} P(Z=z)`. -/
theorem latticeCharSeries_eq_expectation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} (Z : Ω → Fin d → ℤ) (hZ : Measurable Z) (x : Fin d → ℝ) :
    ∫ ω, Complex.exp (-(2 * Real.pi * Complex.I * latticePairing (Z ω) x)) ∂P =
      latticeCharSeries P Z x := by
  let f : (Fin d → ℤ) → ℂ := fun z => Complex.exp (-(2 * Real.pi * Complex.I * latticePairing z x))
  have hnorm (z : Fin d → ℤ) : ‖f z‖ = 1 := by
    simp only [f]
    rw [show -(2 * Real.pi * Complex.I * (latticePairing z x : ℂ)) =
      ((-(2 * Real.pi * latticePairing z x)) : ℝ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hint : Integrable f (P.map Z) :=
    Integrable.mono' (integrable_const (1 : ℝ)) (measurable_of_countable f).aestronglyMeasurable
      (ae_of_all _ fun z => (hnorm z).le)
  change ∫ ω, f (Z ω) ∂P = _
  rw [← integral_map hZ.aemeasurable (measurable_of_countable f).aestronglyMeasurable,
    integral_countable hint, latticeCharSeries]
  refine tsum_congr fun z => ?_
  rw [Measure.real, Measure.map_apply hZ (measurableSet_singleton z), Complex.real_smul, mul_comm]
  rfl

/-! ### The walk -/

theorem latticePairing_add {d : ℕ} (u v : Fin d → ℤ) (x : Fin d → ℝ) :
    latticePairing (u + v) x = latticePairing u x + latticePairing v x := by
  simp only [latticePairing, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]

/-- `e_x(z) = e^{-2πi⟨z,x⟩}`. -/
def latticeExp {d : ℕ} (x : Fin d → ℝ) (z : Fin d → ℤ) : ℂ :=
  Complex.exp (-(2 * Real.pi * Complex.I * latticePairing z x))

theorem latticeExp_add {d : ℕ} (x : Fin d → ℝ) (u v : Fin d → ℤ) :
    latticeExp x (u + v) = latticeExp x u * latticeExp x v := by
  simp only [latticeExp, latticePairing_add, ← Complex.exp_add]; congr 1; push_cast; ring

theorem latticeWalk_power_ne_top (d : ℕ) (hd : 0 < d) (n : ℕ) (z : Fin d → ℤ) :
    countableKernelPower (fun a b : Fin d → ℤ => latticeWalkStepKernel d hd a {b}) n 0 z ≠ ⊤ := by
  induction n generalizing z with
  | zero => simp only [countableKernelPower]; split_ifs <;> simp
  | succ n ih =>
    rw [latticeWalk_power_recursion]
    exact ENNReal.sum_ne_top.mpr fun v _ => ENNReal.mul_ne_top (ih _) (by simp; positivity)

theorem latticeWalk_power_finite_support (d : ℕ) (hd : 0 < d) (n : ℕ) :
    (Function.support fun z =>
      countableKernelPower (fun a b : Fin d → ℤ => latticeWalkStepKernel d hd a {b}) n 0 z).Finite := by
  simp_rw [latticeWalk_power_eq_coeff]
  exact ((latticeStepAlg ℝ≥0∞ d (2 * (d : ℝ≥0∞))⁻¹) ^ n).coeff.hasFiniteSupport

/-- Real transition probabilities `pₙ(z) = Pⁿ(0,z)`. -/
def latticeWalkReal (d : ℕ) (hd : 0 < d) (n : ℕ) (z : Fin d → ℤ) : ℝ :=
  (countableKernelPower (fun a b : Fin d → ℤ => latticeWalkStepKernel d hd a {b}) n 0 z).toReal

theorem latticeWalkReal_succ (d : ℕ) (hd : 0 < d) (n : ℕ) (y : Fin d → ℤ) :
    latticeWalkReal d hd (n+1) y =
      ∑ v ∈ latticeStepDirections d, latticeWalkReal d hd n (y - v) * (2 * d : ℝ)⁻¹ := by
  rw [latticeWalkReal, latticeWalk_power_recursion, ENNReal.toReal_sum
    (fun v _ => ENNReal.mul_ne_top (latticeWalk_power_ne_top d hd n _) (by simp; positivity))]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [ENNReal.toReal_mul, latticeWalkReal]
  simp

/-- The series `∑_z e^{-2πi⟨z,x⟩} p(z)`. -/
def latticeCharOf {d : ℕ} (p : (Fin d → ℤ) → ℝ) (x : Fin d → ℝ) : ℂ :=
  ∑' z, latticeExp x z * (p z : ℂ)

theorem latticeWalk_char_power (d : ℕ) (hd : 0 < d) (n : ℕ) (x : Fin d → ℝ) :
    latticeCharOf (latticeWalkReal d hd n) x =
      (∑ v ∈ latticeStepDirections d, ((2 * d : ℝ)⁻¹ : ℂ) * latticeExp x v) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, latticeCharOf]
    have : (fun z => latticeExp x z * (latticeWalkReal d hd 0 z : ℂ)) =
        fun z => if z = 0 then 1 else 0 := by
      funext z
      by_cases h : z = 0
      · subst h; simp [latticeWalkReal, countableKernelPower, latticeExp, latticePairing]
      · simp [latticeWalkReal, countableKernelPower, h, Ne.symm h]
    rw [this, tsum_ite_eq]
  | succ n ih =>
    have hsum (v : Fin d → ℤ) : Summable fun y =>
        latticeExp x y * (latticeWalkReal d hd n (y - v) : ℂ) := by
      apply summable_of_hasFiniteSupport
      refine ((latticeWalk_power_finite_support d hd n).image (· + v)).subset ?_
      intro y hy
      refine ⟨y - v, ?_, by simp⟩
      intro h0
      apply hy
      simp only [latticeWalkReal] at h0 ⊢
      simp [h0]
    rw [pow_succ, ← ih, latticeCharOf, latticeCharOf]
    simp_rw [latticeWalkReal_succ]
    push_cast
    simp_rw [Finset.mul_sum]
    rw [Summable.tsum_finsetSum (fun v _ => by
      simpa [mul_assoc, mul_comm, mul_left_comm] using (hsum v).mul_left ((2 * d : ℝ)⁻¹ : ℂ))]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← (Equiv.addRight v).tsum_eq]
    simp only [Equiv.coe_addRight, add_sub_cancel_right, latticeExp_add]
    rw [← tsum_mul_right]
    refine tsum_congr fun u => ?_
    ring

/-- `φ_{ε₁}(x) = (1/d) ∑ₖ cos(2π xₖ)`. -/
def latticeStepCharReal (d : ℕ) (x : Fin d → ℝ) : ℝ := (∑ k, Real.cos (2 * Real.pi * x k)) / d

theorem latticeStep_char (d : ℕ) (hd : 0 < d) (x : Fin d → ℝ) :
    (∑ v ∈ latticeStepDirections d, ((2 * d : ℝ)⁻¹ : ℂ) * latticeExp x v) =
      (latticeStepCharReal d x : ℂ) := by
  rw [← sum_sourcePairDifference_basis d (fun v => ((2 * d : ℝ)⁻¹ : ℂ) * latticeExp x v),
    ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, sourcePairDifference_basis]
  have hpair (i : Fin d) (b : Bool) : latticePairing (signedCoordinateStep (i, b)) x =
      if b then x i else - x i := by
    simp only [latticePairing, signedCoordinateStep]
    cases b <;> simp
  have hcos (i : Fin d) : latticeExp x (signedCoordinateStep (i, true)) +
      latticeExp x (signedCoordinateStep (i, false)) = 2 * Real.cos (2 * Real.pi * x i) := by
    simp only [latticeExp, hpair, ite_true, Bool.false_eq_true, ite_false]
    rw [Complex.ofReal_cos, Complex.cos]
    push_cast
    rw [show -(2 * Real.pi * Complex.I * (x i : ℂ)) = -(2 * Real.pi * x i) * Complex.I by ring,
      show -(2 * Real.pi * Complex.I * -(x i : ℂ)) = (2 * Real.pi * x i) * Complex.I by ring]
    ring_nf
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [decide_true, show decide ((1 : Fin 2) = 0) = false from rfl, ← mul_add, hcos,
    latticeStepCharReal]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp

/-! ### The limit `ρ ↑ 1` under the integral sign -/

/-- The integrand `d / ∑ₖ (1 - ρ cos(2π xₖ))` in `[0,∞]` (value `∞` where the denominator
vanishes). -/
def greenIntegrand (d : ℕ) (ρ : ℝ) (x : Fin d → ℝ) : ℝ≥0∞ :=
  (d : ℝ≥0∞) / ENNReal.ofReal (∑ k, (1 - ρ * Real.cos (2 * Real.pi * x k)))

theorem greenIntegrand_den (d : ℕ) (ρ : ℝ) (x : Fin d → ℝ) :
    ∑ k, (1 - ρ * Real.cos (2 * Real.pi * x k)) = d - ρ * ∑ k, Real.cos (2 * Real.pi * x k) := by
  rw [Finset.sum_sub_distrib, Finset.mul_sum]; simp

theorem measurableSet_unitCube (d : ℕ) : MeasurableSet (unitCube d) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem measurable_greenIntegrand (d : ℕ) (ρ : ℝ) : Measurable (greenIntegrand d ρ) := by
  unfold greenIntegrand
  exact measurable_const.div (ENNReal.measurable_ofReal.comp (by fun_prop))

theorem tendsto_greenIntegrand (d : ℕ) (x : Fin d → ℝ) :
    Tendsto (fun ρ => greenIntegrand d ρ x) (𝓝 1) (𝓝 (greenIntegrand d 1 x)) := by
  unfold greenIntegrand
  simp_rw [div_eq_mul_inv]
  refine ENNReal.Tendsto.const_mul ?_ (Or.inr (ENNReal.natCast_ne_top d))
  refine Tendsto.inv ((ENNReal.continuous_ofReal.tendsto _).comp ?_)
  exact (continuous_finsetSum _ fun k _ => by fun_prop).tendsto 1

theorem tendsto_lintegral_greenIntegrand (d : ℕ) :
    Tendsto (fun ρ => ∫⁻ x in unitCube d, greenIntegrand d ρ x) (𝓝[<] 1)
      (𝓝 (∫⁻ x in unitCube d, greenIntegrand d 1 x)) := by
  let s : (Fin d → ℝ) → ℝ := fun x => ∑ k, Real.cos (2 * Real.pi * x k)
  let A : Set (Fin d → ℝ) := {x | 0 ≤ s x}
  have hA : MeasurableSet A := measurableSet_le measurable_const (by fun_prop)
  simp_rw [← lintegral_inter_add_sdiff _ (unitCube d) hA]
  -- monotone part
  have hmono (x : Fin d → ℝ) (hx : x ∈ A) : Monotone fun ρ => greenIntegrand d ρ x := by
    intro ρ ρ' hρ
    unfold greenIntegrand
    refine ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal ?_) _
    rw [greenIntegrand_den, greenIntegrand_den]
    have : 0 ≤ s x := hx
    nlinarith
  have hFmono : Monotone fun ρ => ∫⁻ x in unitCube d ∩ A, greenIntegrand d ρ x := by
    intro ρ ρ' hρ
    refine setLIntegral_mono (measurable_greenIntegrand d ρ') fun x hx => hmono x hx.2 hρ
  have h1 : Tendsto (fun ρ => ∫⁻ x in unitCube d ∩ A, greenIntegrand d ρ x) (𝓝[<] 1)
      (𝓝 (∫⁻ x in unitCube d ∩ A, greenIntegrand d 1 x)) := by
    have hlim := hFmono.tendsto_nhdsLT 1
    convert hlim using 2
    apply le_antisymm
    · -- along the sequence `1 - 1/(k+2)`
      let ρs : ℕ → ℝ := fun k => 1 - 1 / ((k : ℝ) + 2)
      have hρs_lt (k : ℕ) : ρs k < 1 := by
        simp only [ρs]; have : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
        linarith
      have hρs_mono : Monotone ρs := by
        intro k l hkl
        simp only [ρs]
        have : (1 : ℝ) / ((l : ℝ) + 2) ≤ 1 / ((k : ℝ) + 2) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : k + 2 ≤ l + 2))
        linarith
      have hρs_tend : Tendsto ρs atTop (𝓝 1) := by
        have : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1) |>.congr
            (fun k => by simp; ring_nf)
        simpa [ρs] using (tendsto_const_nhds (x := (1 : ℝ))).sub this
      have hseq := lintegral_tendsto_of_tendsto_of_monotone
        (μ := volume.restrict (unitCube d ∩ A))
        (f := fun k => greenIntegrand d (ρs k)) (F := greenIntegrand d 1)
        (fun k => (measurable_greenIntegrand d _).aemeasurable)
        (by
          filter_upwards [ae_restrict_mem ((measurableSet_unitCube d).inter hA)] with x hx
          exact fun k l hkl => hmono x hx.2 (hρs_mono hkl))
        (ae_of_all _ fun x => (tendsto_greenIntegrand d x).comp hρs_tend)
      refine le_of_tendsto' hseq fun k => ?_
      exact le_csSup (hFmono.map_bddAbove bddAbove_Iio) ⟨ρs k, hρs_lt k, rfl⟩
    · refine csSup_le (Set.Nonempty.image _ ⟨0, by norm_num⟩) ?_
      rintro _ ⟨ρ, hρ, rfl⟩
      exact hFmono (le_of_lt hρ)
  -- dominated part
  have hbound (ρ : ℝ) (hρ : 0 ≤ ρ) (x : Fin d → ℝ) (hx : x ∉ A) : greenIntegrand d ρ x ≤ 1 := by
    have hs : s x < 0 := lt_of_not_ge hx
    unfold greenIntegrand
    refine ENNReal.div_le_of_le_mul ?_
    rw [one_mul, greenIntegrand_den, ← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    have : ρ * s x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hρ hs.le
    linarith
  have hvol : ∫⁻ _ in unitCube d \ A, (1 : ℝ≥0∞) ≠ ⊤ := by
    rw [lintegral_const, one_mul, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact ne_top_of_le_ne_top (by rw [volume_unitCube]; exact ENNReal.one_ne_top)
      (measure_mono Set.sdiff_subset)
  have h2 : Tendsto (fun ρ => ∫⁻ x in unitCube d \ A, greenIntegrand d ρ x) (𝓝[<] 1)
      (𝓝 (∫⁻ x in unitCube d \ A, greenIntegrand d 1 x)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => 1)
      (Eventually.of_forall fun ρ => measurable_greenIntegrand d ρ) ?_ hvol
      (ae_of_all _ fun x => (tendsto_greenIntegrand d x).mono_left nhdsWithin_le_nhds)
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with ρ hρ
    filter_upwards [ae_restrict_mem ((measurableSet_unitCube d).diff hA)] with x hx
    exact hbound ρ hρ.1.le x hx.2
  exact h1.add h2

/-- Abel's theorem for nonnegative series: `∑ₙ qₙ = lim_{ρ↑1} ∑ₙ ρⁿ qₙ`. -/
theorem tendsto_abel_ennreal (q : ℕ → ℝ≥0∞) (hq : ∀ n, q n ≤ 1) :
    Tendsto (fun ρ : ℝ => ENNReal.ofReal (∑' n, ρ ^ n * (q n).toReal)) (𝓝[<] 1) (𝓝 (∑' n, q n)) := by
  let f : ℝ → ℝ≥0∞ := fun ρ => ∑' n, ENNReal.ofReal ρ ^ n * q n
  have hqt (n : ℕ) : q n ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hq n)
  have heq : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), ENNReal.ofReal (∑' n, ρ ^ n * (q n).toReal) = f ρ := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with ρ hρ
    have hsum : Summable fun n => ρ ^ n * (q n).toReal := by
      refine Summable.of_nonneg_of_le (fun n => by have := hρ.1; positivity) (fun n => ?_)
        (summable_geometric_of_lt_one hρ.1.le hρ.2)
      have : (q n).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hq n)
      have h0 : 0 ≤ ρ ^ n := by have := hρ.1; positivity
      nlinarith
    rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by have := hρ.1; positivity) hsum]
    refine tsum_congr fun n => ?_
    rw [ENNReal.ofReal_mul (by have := hρ.1; positivity), ENNReal.ofReal_pow hρ.1.le,
      ENNReal.ofReal_toReal (hqt n)]
  refine Tendsto.congr' (EventuallyEq.symm heq) ?_
  have hmono : Monotone f := fun a b hab =>
    tsum_le_tsum fun n => by gcongr
  have hlim := hmono.tendsto_nhdsLT 1
  convert hlim using 2
  apply le_antisymm
  · rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun N => ?_
    have ht : Tendsto (fun ρ : ℝ => ∑ n ∈ range N, ENNReal.ofReal ρ ^ n * q n) (𝓝[<] 1)
        (𝓝 (∑ n ∈ range N, q n)) := by
      refine (tendsto_finsetSum _ fun n _ => ?_).mono_left nhdsWithin_le_nhds
      have := ENNReal.Tendsto.mul_const
        (((ENNReal.continuous_pow n).tendsto _).comp (ENNReal.continuous_ofReal.tendsto 1))
        (b := q n) (Or.inr (hqt n))
      simpa using this
    refine le_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    exact (sum_le_tsum _).trans
      (le_csSup (hmono.map_bddAbove bddAbove_Iio) ⟨ρ, hρ, rfl⟩)
  · refine csSup_le (Set.Nonempty.image _ ⟨0, by norm_num⟩) ?_
    rintro _ ⟨ρ, hρ, rfl⟩
    refine tsum_le_tsum fun n => ?_
    calc ENNReal.ofReal ρ ^ n * q n ≤ 1 * q n := by
          gcongr; exact pow_le_one₀ (zero_le) (ENNReal.ofReal_le_one.mpr hρ.le)
      _ = q n := one_mul _

/-! ### The Fourier computation for iid uniform increments -/

section Model
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ}
  (hd : 0 < d) (D : ℕ → Ω → (Fin d → ℤ)) (hm : ∀ n, Measurable (D n)) (hi : iIndepFun D P)
  (hU : ∀ n, HasLaw (D n) (latticeStepUniformLaw d hd).toMeasure P)
include hm hi hU

/-- `P(ε₁+⋯+εₙ = z) = Pⁿ(0,z)`. -/
theorem partialSum_law (n : ℕ) (z : Fin d → ℤ) :
    P {ω | ∑ m ∈ range n, D m ω = z} =
      countableKernelPower (fun a b : Fin d → ℤ => latticeWalkStepKernel d hd a {b}) n 0 z := by
  have hX (k : ℕ) : Measurable fun ω => ∑ m ∈ range k, D m ω :=
    Finset.measurable_sum _ fun m _ => hm m
  have h0 : IndepFun (fun ω => ∑ m ∈ range 0, D m ω) (fun ω k => D k ω) P := by
    simp only [Finset.range_zero, Finset.sum_empty]
    exact indepFun_const_left _ _
  have h := latticeWalk_displacement_law P hd (fun k ω => ∑ m ∈ range k, D m ω) D hX hm h0 hi hU
    (fun k => ae_of_all _ fun ω => Finset.sum_range_succ _ _) n z
  simpa using h

theorem partialSum_char (n : ℕ) (x : Fin d → ℝ) :
    latticeCharSeries P (fun ω => ∑ m ∈ range n, D m ω) x = (latticeStepCharReal d x : ℂ) ^ n := by
  rw [← latticeStep_char d hd, ← latticeWalk_char_power d hd n, latticeCharSeries, latticeCharOf]
  refine tsum_congr fun z => ?_
  rw [partialSum_law P hd D hm hi hU]
  rfl

theorem step_char (x : Fin d → ℝ) :
    latticeCharSeries P (D 0) x = (latticeStepCharReal d x : ℂ) := by
  have h := partialSum_char P hd D hm hi hU 1 x
  simp only [Finset.range_one, Finset.sum_singleton, pow_one] at h
  exact h

end Model

theorem abs_latticeStepCharReal_le (d : ℕ) (hd : 0 < d) (x : Fin d → ℝ) :
    |latticeStepCharReal d x| ≤ 1 := by
  unfold latticeStepCharReal
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [abs_div, abs_of_pos hd', div_le_one hd']
  calc |∑ k, Real.cos (2 * Real.pi * x k)| ≤ ∑ k, |Real.cos (2 * Real.pi * x k)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin d, (1 : ℝ) := Finset.sum_le_sum fun k _ => Real.abs_cos_le_one _
    _ = d := by simp

theorem continuous_latticeStepCharReal (d : ℕ) : Continuous (latticeStepCharReal d) := by
  unfold latticeStepCharReal; fun_prop

theorem greenDen_pos (d : ℕ) (hd : 0 < d) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (x : Fin d → ℝ) :
    0 < ∑ k, (1 - ρ * Real.cos (2 * Real.pi * x k)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h := abs_latticeStepCharReal_le d hd x
  unfold latticeStepCharReal at h
  rw [abs_div, abs_of_pos hd', div_le_one hd'] at h
  rw [greenIntegrand_den]
  have h2 : ρ * ∑ k, Real.cos (2 * Real.pi * x k) ≤ ρ * d :=
    (le_abs_self _).trans (by rw [abs_mul, abs_of_nonneg hρ0]; exact mul_le_mul_of_nonneg_left h hρ0)
  nlinarith

section Chain
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ}
  (hd : 0 < d) (D : ℕ → Ω → (Fin d → ℤ)) (hm : ∀ n, Measurable (D n)) (hi : iIndepFun D P)
  (hU : ∀ n, HasLaw (D n) (latticeStepUniformLaw d hd).toMeasure P)
include hm hi hU

/-- The chain of equalities of lines 4076–4091 for a fixed `ρ ∈ [0,1)`. -/
theorem fourier_green_chain (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (((∑' n, ρ ^ n * (P {ω | ∑ m ∈ range n, D m ω = 0}).toReal : ℝ)) : ℂ) =
        ∑' n, ∫ x in unitCube d, (ρ : ℂ) ^ n *
          Complex.exp (2 * Real.pi * Complex.I * latticePairing 0 x) *
          latticeCharSeries P (fun ω => ∑ m ∈ range n, D m ω) x ∧
    ∑' n, ∫ x in unitCube d, (ρ : ℂ) ^ n *
          Complex.exp (2 * Real.pi * Complex.I * latticePairing 0 x) *
          latticeCharSeries P (fun ω => ∑ m ∈ range n, D m ω) x =
        ∑' n, ∫ x in unitCube d, (ρ : ℂ) ^ n * (latticeCharSeries P (D 0) x) ^ n ∧
    ∑' n, ∫ x in unitCube d, (ρ : ℂ) ^ n * (latticeCharSeries P (D 0) x) ^ n =
        ∫ x in unitCube d, ∑' n, (ρ : ℂ) ^ n * (latticeCharSeries P (D 0) x) ^ n ∧
    ∫ x in unitCube d, ∑' n, (ρ : ℂ) ^ n * (latticeCharSeries P (D 0) x) ^ n =
        ∫ x in unitCube d, 1 / (1 - ρ * latticeCharSeries P (D 0) x) ∧
    ∫ x in unitCube d, 1 / (1 - ρ * latticeCharSeries P (D 0) x) =
        ∫ x in unitCube d, (((d : ℝ) / ∑ k, (1 - ρ * Real.cos (2 * Real.pi * x k)) : ℝ) : ℂ) := by
  have hφ := step_char P hd D hm hi hU
  have hS := partialSum_char P hd D hm hi hU
  have hmeasS (n : ℕ) : Measurable fun ω => ∑ m ∈ range n, D m ω :=
    Finset.measurable_sum _ fun m _ => hm m
  have hfin : IsFiniteMeasure (volume.restrict (unitCube d)) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, volume_unitCube];
        exact ENNReal.one_lt_top⟩
  have hcube : (volume.restrict (unitCube d)).real Set.univ = 1 := by
    simp [Measure.real, volume_unitCube]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    simp_rw [mul_assoc ((ρ : ℂ) ^ n)]
    rw [integral_const_mul, ← lattice_fourier_inversion P _ (hmeasS n) 0]
    push_cast; rfl
  · refine tsum_congr fun n => integral_congr_ae (ae_of_all _ fun x => ?_)
    simp [latticePairing, hS, hφ]
  · simp_rw [hφ]
    refine integral_tsum_of_summable_integral_norm (fun n => ?_) ?_
    · refine Integrable.mono' (integrable_const (ρ ^ n))
        (by
          have := continuous_latticeStepCharReal d
          exact (show Continuous fun x => (ρ : ℂ) ^ n * (latticeStepCharReal d x : ℂ) ^ n by
            fun_prop).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
      rw [norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg hρ0]
      exact mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (abs_nonneg _) (abs_latticeStepCharReal_le d hd x))
    · refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun x => norm_nonneg _)
        (fun n => ?_) (summable_geometric_of_lt_one hρ0 hρ1)
      calc ∫ x in unitCube d, ‖(ρ : ℂ) ^ n * (latticeStepCharReal d x : ℂ) ^ n‖
          ≤ ∫ _x in unitCube d, ρ ^ n := by
            refine integral_mono_of_nonneg (ae_of_all _ fun x => norm_nonneg _)
              (integrable_const _) (ae_of_all _ fun x => ?_)
            simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ0]
            exact mul_le_of_le_one_right (by positivity)
              (pow_le_one₀ (abs_nonneg _) (abs_latticeStepCharReal_le d hd x))
        _ = ρ ^ n := by rw [integral_const, hcube, one_smul]
  · refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hφ, ← mul_pow]
    rw [tsum_geometric_of_norm_lt_one, one_div]
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hρ0]
    calc ρ * |latticeStepCharReal d x| ≤ ρ * 1 :=
          mul_le_mul_of_nonneg_left (abs_latticeStepCharReal_le d hd x) hρ0
      _ < 1 := by linarith
  · refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have hpos := greenDen_pos d hd ρ hρ0 hρ1 x
    rw [greenIntegrand_den] at hpos
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    simp only [hφ, latticeStepCharReal]
    rw [greenIntegrand_den]
    have hne : ((d : ℝ) - ρ * ∑ k, Real.cos (2 * Real.pi * x k) : ℂ) ≠ 0 := by
      exact_mod_cast hpos.ne'
    push_cast
    push_cast at hne
    have hd'' : (d : ℂ) ≠ 0 := by exact_mod_cast hd'
    rw [mul_div_assoc', one_sub_div hd'', one_div_div]

theorem ofReal_series_eq_lintegral (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ENNReal.ofReal (∑' n, ρ ^ n * (P {ω | ∑ m ∈ range n, D m ω = 0}).toReal) =
      ∫⁻ x in unitCube d, greenIntegrand d ρ x := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := fourier_green_chain P hd D hm hi hU ρ hρ0 hρ1
  let h : (Fin d → ℝ) → ℝ := fun x => (d : ℝ) / ∑ k, (1 - ρ * Real.cos (2 * Real.pi * x k))
  have hreal : (∑' n, ρ ^ n * (P {ω | ∑ m ∈ range n, D m ω = 0}).toReal) =
      ∫ x in unitCube d, h x := by
    have := e1.trans (e2.trans (e3.trans (e4.trans e5)))
    rw [integral_complex_ofReal] at this
    exact_mod_cast this
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hcont : Continuous h := by
    refine continuous_const.div (continuous_finsetSum (f := fun k (x : Fin d → ℝ) => 1 - ρ * Real.cos (2 * Real.pi * x k))
      Finset.univ fun k _ => by fun_prop) fun x => ?_
    exact (greenDen_pos d hd ρ hρ0 hρ1 x).ne'
  have hbound (x : Fin d → ℝ) : ‖h x‖ ≤ 1 / (1 - ρ) := by
    have hpos := greenDen_pos d hd ρ hρ0 hρ1 x
    have hge : (d : ℝ) * (1 - ρ) ≤ ∑ k, (1 - ρ * Real.cos (2 * Real.pi * x k)) := by
      rw [greenIntegrand_den]
      have h1 := abs_latticeStepCharReal_le d hd x
      unfold latticeStepCharReal at h1
      rw [abs_div, abs_of_pos hd', div_le_one hd'] at h1
      have : ρ * ∑ k, Real.cos (2 * Real.pi * x k) ≤ ρ * d :=
        (le_abs_self _).trans (by rw [abs_mul, abs_of_nonneg hρ0]; exact mul_le_mul_of_nonneg_left h1 hρ0)
      nlinarith
    rw [Real.norm_eq_abs, abs_of_pos (div_pos hd' hpos)]
    calc (d : ℝ) / ∑ k, (1 - ρ * Real.cos (2 * Real.pi * x k)) ≤ d / (d * (1 - ρ)) :=
          div_le_div_of_nonneg_left hd'.le (by nlinarith) hge
      _ = 1 / (1 - ρ) := by field_simp
  have hfin : IsFiniteMeasure (volume.restrict (unitCube d)) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, volume_unitCube];
        exact ENNReal.one_lt_top⟩
  have hint : Integrable h (volume.restrict (unitCube d)) :=
    Integrable.mono' (integrable_const _) hcont.aestronglyMeasurable (ae_of_all _ hbound)
  rw [hreal, ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun x => (div_pos hd' (greenDen_pos d hd ρ hρ0 hρ1 x)).le)]
  refine lintegral_congr fun x => ?_
  simp only [h, greenIntegrand]
  rw [ENNReal.ofReal_div_of_pos (greenDen_pos d hd ρ hρ0 hρ1 x), ENNReal.ofReal_natCast]

/-- The Green function at the origin equals the singular torus integral
`∫_{[0,1)^d} d / ∑ₖ (1 - cos(2π xₖ)) dx`, as the limit of the Abel means. -/
theorem green_tendsto_and_eq_integral :
    Tendsto (fun ρ : ℝ => ENNReal.ofReal (∑' n, ρ ^ n * (P {ω | ∑ m ∈ range n, D m ω = 0}).toReal))
      (𝓝[<] 1) (𝓝 (kernelGreenPotential
        (fun a b : Fin d → ℤ => latticeWalkStepKernel d hd a {b}) 0 0)) ∧
    kernelGreenPotential (fun a b : Fin d → ℤ => latticeWalkStepKernel d hd a {b}) 0 0 =
      ∫⁻ x in unitCube d, greenIntegrand d 1 x := by
  have hlaw (n : ℕ) := partialSum_law P hd D hm hi hU n 0
  have habel := tendsto_abel_ennreal
    (fun n => countableKernelPower (fun a b : Fin d → ℤ => latticeWalkStepKernel d hd a {b}) n 0 0)
    (fun n => by rw [← hlaw]; exact prob_le_one)
  have e : (fun ρ : ℝ => ENNReal.ofReal (∑' n, ρ ^ n * (P {ω | ∑ m ∈ range n, D m ω = 0}).toReal)) =
      fun ρ : ℝ => ENNReal.ofReal (∑' n, ρ ^ n * (countableKernelPower
        (fun a b : Fin d → ℤ => latticeWalkStepKernel d hd a {b}) n 0 0).toReal) := by
    funext ρ; simp_rw [hlaw]
  rw [e]
  refine ⟨habel, tendsto_nhds_unique habel ?_⟩
  refine (tendsto_lintegral_greenIntegrand d).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with ρ hρ
  rw [← ofReal_series_eq_lintegral P hd D hm hi hU ρ hρ.1.le hρ.2]
  simp_rw [hlaw]

end Chain

/-- Model-free form: `G(0,0) = ∫_{[0,1)^d} d / ∑ₖ (1 - cos(2π xₖ)) dx` (realized on the
product space of the iid uniform increments). -/
theorem lattice_green_eq_torus_integral (d : ℕ) (hd : 0 < d) :
    kernelGreenPotential (fun a b : Fin d → ℤ => latticeWalkStepKernel d hd a {b}) 0 0 =
      ∫⁻ x in unitCube d, greenIntegrand d 1 x := by
  obtain ⟨-, -, -, hi, hU⟩ := latticeWalk_initial_iid_steps d hd (Measure.dirac 0)
  exact (green_tendsto_and_eq_integral _ hd
    (fun n (ω : (Fin d → ℤ) × (ℕ → Fin d → ℤ)) => ω.2 n)
    (fun n => (measurable_pi_apply n).comp measurable_snd) hi hU).2

theorem lattice_torus_integral_finite_iff (d : ℕ) (hd : 0 < d) :
    ∫⁻ x in unitCube d, greenIntegrand d 1 x < ⊤ ↔ 3 ≤ d := by
  rw [← lattice_green_eq_torus_integral d hd]
  have h := polya_lattice_walk_classification d hd
  constructor
  · intro hlt
    by_contra hlow
    have := (h.2.1 (by omega) 0).1
    rw [this] at hlt
    exact lt_irrefl _ hlt
  · intro hhigh
    exact (h.2.2 hhigh 0).1

/-! ### Localization at the origin of the torus -/

/-- The neighbourhood `{x ∈ ℝ^d : ∀ k, xₖ < δ ∨ 1-δ < xₖ}` of the corners of `[0,1)^d`
(i.e. of `0` on the torus `ℝ^d/ℤ^d`). -/
def torusOriginNbhd (d : ℕ) (δ : ℝ) : Set (Fin d → ℝ) := {x | ∀ k, x k < δ ∨ 1 - δ < x k}

theorem measurableSet_torusOriginNbhd (d : ℕ) (δ : ℝ) : MeasurableSet (torusOriginNbhd d δ) := by
  have : torusOriginNbhd d δ = ⋂ k, ({x : Fin d → ℝ | x k < δ} ∪ {x | 1 - δ < x k}) := by
    ext x; simp [torusOriginNbhd]
  rw [this]
  exact MeasurableSet.iInter fun k =>
    (measurableSet_lt (measurable_pi_apply k) measurable_const).union
      (measurableSet_lt measurable_const (measurable_pi_apply k))

theorem cos_two_pi_le_of_mem (δ t : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (ht : δ ≤ t) (ht' : t ≤ 1 - δ) :
    Real.cos (2 * Real.pi * t) ≤ Real.cos (2 * Real.pi * δ) := by
  have hpi := Real.pi_pos
  rcases le_total t (1/2) with h | h
  · exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)
  · have : Real.cos (2 * Real.pi * t) = Real.cos (2 * Real.pi * (1 - t)) := by
      rw [show 2 * Real.pi * (1 - t) = 2 * Real.pi - 2 * Real.pi * t by ring, Real.cos_two_pi_sub]
    rw [this]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)

/-- Away from the origin of the torus the integrand is bounded. -/
theorem greenIntegrand_bounded_off_origin (d : ℕ) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (x : Fin d → ℝ) (hx : x ∈ unitCube d \ torusOriginNbhd d δ) :
    greenIntegrand d 1 x ≤ (d : ℝ≥0∞) / ENNReal.ofReal (1 - Real.cos (2 * Real.pi * δ)) := by
  obtain ⟨-, hx⟩ := hx
  simp only [torusOriginNbhd, Set.mem_ofPred_eq, not_forall, not_or, not_lt] at hx
  obtain ⟨k, hk1, hk2⟩ := hx
  unfold greenIntegrand
  refine ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal ?_) _
  simp only [one_mul]
  calc 1 - Real.cos (2 * Real.pi * δ) ≤ 1 - Real.cos (2 * Real.pi * x k) := by
        linarith [cos_two_pi_le_of_mem δ (x k) hδ hδ' hk1 hk2]
    _ ≤ ∑ j, (1 - Real.cos (2 * Real.pi * x j)) :=
        Finset.single_le_sum (f := fun j => 1 - Real.cos (2 * Real.pi * x j))
          (fun j _ => by linarith [Real.cos_le_one (2 * Real.pi * x j)]) (Finset.mem_univ k)

/-- Lines 4093–4095: finiteness of the integral depends only on the integrand near the origin
of the torus: for every `δ ∈ (0,1/2]`, the integral over `[0,1)^d` is finite iff the integral
over the `δ`-neighbourhood of the corners is finite. -/
theorem greenIntegral_finite_iff_near_origin (d : ℕ) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/2) :
    ∫⁻ x in unitCube d, greenIntegrand d 1 x < ⊤ ↔
      ∫⁻ x in unitCube d ∩ torusOriginNbhd d δ, greenIntegrand d 1 x < ⊤ := by
  have hpi := Real.pi_pos
  have hc : Real.cos (2 * Real.pi * δ) < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by nlinarith) (by positivity)
  have hoff : ∫⁻ x in unitCube d \ torusOriginNbhd d δ, greenIntegrand d 1 x < ⊤ := by
    calc ∫⁻ x in unitCube d \ torusOriginNbhd d δ, greenIntegrand d 1 x
        ≤ ∫⁻ _x in unitCube d \ torusOriginNbhd d δ,
            (d : ℝ≥0∞) / ENNReal.ofReal (1 - Real.cos (2 * Real.pi * δ)) :=
          setLIntegral_mono measurable_const fun x hx =>
            greenIntegrand_bounded_off_origin d δ hδ hδ' x hx
      _ < ⊤ := by
        rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
        refine ENNReal.mul_lt_top (ENNReal.div_lt_top (ENNReal.natCast_ne_top d) ?_) ?_
        · simpa using hc
        · exact lt_of_le_of_lt (measure_mono Set.sdiff_subset)
            (by rw [volume_unitCube]; exact ENNReal.one_lt_top)
  rw [← lintegral_inter_add_sdiff _ (unitCube d) (measurableSet_torusOriginNbhd d δ),
    ENNReal.add_lt_top]
  exact ⟨fun h => h.1, fun h => ⟨h, hoff⟩⟩

theorem rpow_integrable_iff_dim (d : ℕ) :
    (IntegrableOn (fun r : ℝ => r ^ ((d : ℝ) - 3)) (Set.Ioo 0 1) ↔ (2 : ℝ) < d) ∧
      ((2 : ℝ) < d ↔ 3 ≤ d) := by
  refine ⟨?_, ?_⟩
  · rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
    constructor <;> intro h <;> linarith
  · constructor
    · intro h
      have : (2 : ℕ) < d := by exact_mod_cast h
      omega
    · intro h
      have : (3 : ℝ) ≤ d := by exact_mod_cast h
      linarith

theorem summable_latticeCharSeries {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} (Z : Ω → Fin d → ℤ) (hZ : Measurable Z) (x : Fin d → ℝ) :
    Summable fun z => Complex.exp (-(2 * Real.pi * Complex.I * latticePairing z x)) *
      ((P {ω | Z ω = z}).toReal : ℂ) := by
  refine Summable.of_norm ?_
  refine (summable_atoms_toReal P Z hZ).congr fun z => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
    show -(2 * Real.pi * Complex.I * (latticePairing z x : ℂ)) =
      ((-(2 * Real.pi * latticePairing z x)) : ℝ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

/-! ## Source endpoints (ch-markov.tex lines 4062–4099) -/

/-- Lines 4066–4070: for every random variable `Z` on `ℤ^d`,
`P(Z=z) = ∫_{[0,1)^d} e^{2πi⟨z,x⟩} φ_Z(x) dx`, where
`φ_Z(x) = E(e^{-2πi⟨x,Z⟩}) = ∑_z e^{-2πi⟨z,x⟩} P(Z=z)` (an absolutely convergent series). -/
theorem source_lattice_fourier_inversion {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} (Z : Ω → Fin d → ℤ) (hZ : Measurable Z) :
    (∀ z, ((P {ω | Z ω = z}).toReal : ℂ) =
      ∫ x in unitCube d, Complex.exp (2 * Real.pi * Complex.I * latticePairing z x) *
        latticeCharSeries P Z x) ∧
    (∀ x, ∫ ω, Complex.exp (-(2 * Real.pi * Complex.I * latticePairing (Z ω) x)) ∂P =
      latticeCharSeries P Z x) ∧
    (∀ x, Summable fun z => Complex.exp (-(2 * Real.pi * Complex.I * latticePairing z x)) *
      ((P {ω | Z ω = z}).toReal : ℂ)) :=
  ⟨lattice_fourier_inversion P Z hZ, latticeCharSeries_eq_expectation P Z hZ,
    summable_latticeCharSeries P Z hZ⟩

/-- Lines 4071–4091: for iid increments `εₙ` uniform on `{±e₁,…,±e_d}` (example `xp:mas`),
`P(ε₁+⋯+εₙ=0) = Pⁿ(0,0)`; `G(0,0) = ∑ₙ Pⁿ(0,0) = lim_{ρ↑1} ∑ₙ ρⁿ P(ε₁+⋯+εₙ=0)`; for every
`ρ ∈ [0,1)` the displayed chain of equalities holds (complex integrals over `[0,1)^d`, all
integrands integrable, `φ_{ε₁}(x) = (1/d)∑ₖ cos(2πxₖ)`), and its last member equals, in
`[0,∞]`, `∫ d/∑ₖ(1-ρcos(2πxₖ))`; finally `lim_{ρ↑1} ∫ d/∑ₖ(1-ρcos(2πxₖ)) dx
= ∫ d/∑ₖ(1-cos(2πxₖ)) dx = G(0,0)` (integrand valued in `[0,∞]`). -/
theorem source_lattice_fourier_green_chain {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} (hd : 0 < d) (D : ℕ → Ω → (Fin d → ℤ))
    (hm : ∀ n, Measurable (D n)) (hi : iIndepFun D P)
    (hU : ∀ n, HasLaw (D n) (latticeStepUniformLaw d hd).toMeasure P) :
    (∀ n, P {ω | ∑ m ∈ range n, D m ω = 0} =
      countableKernelPower (fun a b : Fin d → ℤ => latticeWalkStepKernel d hd a {b}) n 0 0) ∧
    (∀ x, latticeCharSeries P (D 0) x = (latticeStepCharReal d x : ℂ)) ∧
    Tendsto (fun ρ : ℝ => ENNReal.ofReal (∑' n, ρ ^ n * (P {ω | ∑ m ∈ range n, D m ω = 0}).toReal))
      (𝓝[<] 1) (𝓝 (kernelGreenPotential
        (fun a b : Fin d → ℤ => latticeWalkStepKernel d hd a {b}) 0 0)) ∧
    (∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 →
      (((∑' n, ρ ^ n * (P {ω | ∑ m ∈ range n, D m ω = 0}).toReal : ℝ)) : ℂ) =
          ∑' n, ∫ x in unitCube d, (ρ : ℂ) ^ n *
            Complex.exp (2 * Real.pi * Complex.I * latticePairing 0 x) *
            latticeCharSeries P (fun ω => ∑ m ∈ range n, D m ω) x ∧
      ∑' n, ∫ x in unitCube d, (ρ : ℂ) ^ n *
            Complex.exp (2 * Real.pi * Complex.I * latticePairing 0 x) *
            latticeCharSeries P (fun ω => ∑ m ∈ range n, D m ω) x =
          ∑' n, ∫ x in unitCube d, (ρ : ℂ) ^ n * (latticeCharSeries P (D 0) x) ^ n ∧
      ∑' n, ∫ x in unitCube d, (ρ : ℂ) ^ n * (latticeCharSeries P (D 0) x) ^ n =
          ∫ x in unitCube d, ∑' n, (ρ : ℂ) ^ n * (latticeCharSeries P (D 0) x) ^ n ∧
      ∫ x in unitCube d, ∑' n, (ρ : ℂ) ^ n * (latticeCharSeries P (D 0) x) ^ n =
          ∫ x in unitCube d, 1 / (1 - ρ * latticeCharSeries P (D 0) x) ∧
      ∫ x in unitCube d, 1 / (1 - ρ * latticeCharSeries P (D 0) x) =
          ∫ x in unitCube d, (((d : ℝ) / ∑ k, (1 - ρ * Real.cos (2 * Real.pi * x k)) : ℝ) : ℂ) ∧
      ENNReal.ofReal (∑' n, ρ ^ n * (P {ω | ∑ m ∈ range n, D m ω = 0}).toReal) =
          ∫⁻ x in unitCube d, greenIntegrand d ρ x) ∧
    Tendsto (fun ρ => ∫⁻ x in unitCube d, greenIntegrand d ρ x) (𝓝[<] 1)
      (𝓝 (∫⁻ x in unitCube d, greenIntegrand d 1 x)) ∧
    kernelGreenPotential (fun a b : Fin d → ℤ => latticeWalkStepKernel d hd a {b}) 0 0 =
      ∫⁻ x in unitCube d, greenIntegrand d 1 x := by
  refine ⟨fun n => partialSum_law P hd D hm hi hU n 0, step_char P hd D hm hi hU,
    (green_tendsto_and_eq_integral P hd D hm hi hU).1, fun ρ h0 h1 => ?_,
    tendsto_lintegral_greenIntegrand d, (green_tendsto_and_eq_integral P hd D hm hi hU).2⟩
  obtain ⟨e1, e2, e3, e4, e5⟩ := fourier_green_chain P hd D hm hi hU ρ h0 h1
  exact ⟨e1, e2, e3, e4, e5, ofReal_series_eq_lintegral P hd D hm hi hU ρ h0 h1⟩

/-- Lines 4092–4093: the exchange of `lim_{ρ↑1}` and the integral (proved by monotone
convergence on `{∑ₖ cos(2πxₖ) ≥ 0}` and dominated convergence on its complement). -/
theorem source_lattice_green_limit_exchange (d : ℕ) :
    Tendsto (fun ρ => ∫⁻ x in unitCube d, greenIntegrand d ρ x) (𝓝[<] 1)
      (𝓝 (∫⁻ x in unitCube d, greenIntegrand d 1 x)) :=
  tendsto_lintegral_greenIntegrand d

/-- Lines 4093–4095: the integrand is bounded away from the origin of the torus, so the
finiteness of the integral depends only on the integrand near `0`. -/
theorem source_lattice_green_integral_local (d : ℕ) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/2) :
    (∀ x ∈ unitCube d \ torusOriginNbhd d δ,
      greenIntegrand d 1 x ≤ (d : ℝ≥0∞) / ENNReal.ofReal (1 - Real.cos (2 * Real.pi * δ))) ∧
    ENNReal.ofReal (1 - Real.cos (2 * Real.pi * δ)) ≠ 0 ∧
    (∫⁻ x in unitCube d, greenIntegrand d 1 x < ⊤ ↔
      ∫⁻ x in unitCube d ∩ torusOriginNbhd d δ, greenIntegrand d 1 x < ⊤) := by
  refine ⟨greenIntegrand_bounded_off_origin d δ hδ hδ', ?_,
    greenIntegral_finite_iff_near_origin d δ hδ hδ'⟩
  have hpi := Real.pi_pos
  have hc : Real.cos (2 * Real.pi * δ) < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by nlinarith) (by positivity)
  simpa using hc

/-- Lines 4095–4099: the integral is finite iff `r ↦ r^{d-3}` is integrable at `0`, i.e.
iff `d > 2`, i.e. iff `d ≥ 3`; hence all states are null recurrent if `d ≤ 2` and all
transient if `d ≥ 3`. -/
theorem source_lattice_green_integral_dimension (d : ℕ) (hd : 0 < d) :
    let K := fun x y : Fin d → ℤ => latticeWalkStepKernel d hd x {y}
    let hr := fun a => probabilityMeasure_atom_sum (latticeWalkStepKernel d hd a)
      ((latticeWalkStepKernel_markov d hd).isProbabilityMeasure a)
    (∫⁻ x in unitCube d, greenIntegrand d 1 x < ⊤ ↔
      IntegrableOn (fun r : ℝ => r ^ ((d : ℝ) - 3)) (Set.Ioo 0 1)) ∧
    (IntegrableOn (fun r : ℝ => r ^ ((d : ℝ) - 3)) (Set.Ioo 0 1) ↔ (2 : ℝ) < d) ∧
    ((2 : ℝ) < d ↔ 3 ≤ d) ∧
    (d ≤ 2 → ∀ x, chapterNullRecurrent K hr x) ∧ (3 ≤ d → ∀ x, sourceStateTransient K hr x) := by
  intro K hr
  obtain ⟨h1, h2⟩ := rpow_integrable_iff_dim d
  have hc := source_lattice_walk_null_recurrent_or_transient_by_dimension d hd
  refine ⟨(lattice_torus_integral_finite_iff d hd).trans (h2.symm.trans h1.symm), h1, h2, hc.1, hc.2⟩

end ProSto.Markov
