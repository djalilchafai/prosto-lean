import ProSto.Markov.SourceLatticeWalkFourierGreen
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! Repair for stage `markov-zd-walk-fourier-green-q4`, `ch-markov.tex` lines 4095–4099: the
dimension criterion for the torus integral `∫_{[0,1)^d} d/∑ₖ(1-cos 2πxₖ) dx` is proved
analytically: `8t² ≤ 1-cos 2πt` for `|t| ≤ 1/2` and `1-cos 2πt ≤ 2π²t²` (after recentring at
the corners of the cube by periodicity) make the integrand comparable to `‖x-c‖^{-2}`; polar
coordinates (`integrableOn_fun_norm_addHaar`) give integrability of `‖y‖^{-2}` near `0` iff
`r ↦ r^{d-3}` is integrable at `0`. Recurrence/transience is then deduced from the Green
identity of the original stage and the Green criterion, irreducibility being reproved here,
and nullness from the invariance of the counting weight; Pólya's classification is not used. -/

open MeasureTheory ProbabilityTheory Finset Filter Topology Metric
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

/-- `1/‖y‖²` (sup norm on `ℝ^d`) with value `∞` at `0`. -/
def invNormSq {d : ℕ} (y : Fin d → ℝ) : ℝ≥0∞ := (ENNReal.ofReal (‖y‖ ^ 2))⁻¹

theorem measurable_invNormSq (d : ℕ) : Measurable (@invNormSq d) := by
  unfold invNormSq
  exact (ENNReal.measurable_ofReal.comp (by fun_prop)).inv

/-- If `0 ≤ S ≤ C b` with `C > 0`, then `1/b ≤ C · (1/S)` in `[0,∞]`. -/
theorem inv_ofReal_le_of_le (S b C : ℝ) (hS : 0 ≤ S) (hC : 0 < C) (h : S ≤ C * b) :
    (ENNReal.ofReal b)⁻¹ ≤ ENNReal.ofReal C * (ENNReal.ofReal S)⁻¹ := by
  rcases hS.eq_or_lt with h0 | hpos
  · subst h0
    rw [ENNReal.ofReal_zero, ENNReal.inv_zero, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC).ne']
    exact le_top
  · have hb : 0 < b := by
      by_contra hb; push Not at hb; nlinarith
    rw [← ENNReal.ofReal_inv_of_pos hb, ← ENNReal.ofReal_inv_of_pos hpos,
      ← ENNReal.ofReal_mul hC.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← div_eq_mul_inv, le_div_iff₀ hpos, inv_mul_le_iff₀ hb]
    linarith

theorem norm_sq_le_sum_sq {d : ℕ} (y : Fin d → ℝ) : ‖y‖ ^ 2 ≤ ∑ k, y k ^ 2 := by
  have h : ‖y‖ ≤ Real.sqrt (∑ k, y k ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun k => ?_
    rw [Real.norm_eq_abs]
    exact Real.abs_le_sqrt (Finset.single_le_sum (f := fun k => y k ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ k))
  calc ‖y‖ ^ 2 ≤ (Real.sqrt (∑ k, y k ^ 2)) ^ 2 := by gcongr
    _ = _ := Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg _)

theorem sum_sq_le_card_mul_norm_sq {d : ℕ} (y : Fin d → ℝ) : ∑ k, y k ^ 2 ≤ d * ‖y‖ ^ 2 := by
  calc ∑ k, y k ^ 2 ≤ ∑ _k : Fin d, ‖y‖ ^ 2 := Finset.sum_le_sum fun k _ => by
        have := norm_le_pi_norm y k
        rw [Real.norm_eq_abs] at this
        nlinarith [abs_nonneg (y k), sq_abs (y k)]
    _ = d * ‖y‖ ^ 2 := by simp

/-- Corners of the unit cube, indexed by `Fin d → Bool`. -/
def cubeCorner {d : ℕ} (b : Fin d → Bool) : Fin d → ℝ := fun k => if b k then 1 else 0

theorem cos_two_pi_sub_corner {d : ℕ} (b : Fin d → Bool) (x : Fin d → ℝ) (k : Fin d) :
    Real.cos (2 * Real.pi * (x k - cubeCorner b k)) = Real.cos (2 * Real.pi * x k) := by
  unfold cubeCorner
  split_ifs
  · rw [show 2 * Real.pi * (x k - 1) = 2 * Real.pi * x k - 2 * Real.pi by ring, Real.cos_sub_two_pi]
  · simp

/-- Lower comparison: `1/‖x-c‖² ≤ 2π² · d/∑ₖ(1-cos 2πxₖ)` for every corner `c`. -/
theorem invNormSq_le_greenIntegrand {d : ℕ} (hd : 0 < d) (b : Fin d → Bool) (x : Fin d → ℝ) :
    invNormSq (x - cubeCorner b) ≤ ENNReal.ofReal (2 * Real.pi ^ 2) * greenIntegrand d 1 x := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set S := ∑ k, (1 - 1 * Real.cos (2 * Real.pi * x k))
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => by linarith [Real.cos_le_one (2 * Real.pi * x k)]
  have hSle : S ≤ (2 * Real.pi ^ 2 * d) * ‖x - cubeCorner b‖ ^ 2 := by
    calc S ≤ ∑ k, 2 * Real.pi ^ 2 * (x k - cubeCorner b k) ^ 2 := Finset.sum_le_sum fun k _ => by
          have := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * (x k - cubeCorner b k))
          rw [cos_two_pi_sub_corner] at this
          nlinarith
      _ = 2 * Real.pi ^ 2 * ∑ k, (x - cubeCorner b) k ^ 2 := by rw [Finset.mul_sum]; rfl
      _ ≤ 2 * Real.pi ^ 2 * (d * ‖x - cubeCorner b‖ ^ 2) := by
          gcongr; exact sum_sq_le_card_mul_norm_sq _
      _ = _ := by ring
  have h := inv_ofReal_le_of_le S (‖x - cubeCorner b‖ ^ 2) (2 * Real.pi ^ 2 * d) hS0
    (by positivity) hSle
  unfold invNormSq greenIntegrand
  rw [div_eq_mul_inv, ← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  exact h

/-- Upper comparison on the cube with the nearest corner. -/
theorem greenIntegrand_le_invNormSq {d : ℕ} (x : Fin d → ℝ) (hx : x ∈ unitCube d) :
    greenIntegrand d 1 x ≤
      ENNReal.ofReal (d / 8) * invNormSq (x - cubeCorner (fun k => decide (1/2 < x k))) := by
  set c := cubeCorner (fun k => decide (1/2 < x k))
  set S := ∑ k, (1 - 1 * Real.cos (2 * Real.pi * x k))
  have hpi := Real.pi_pos
  have hsmall (k : Fin d) : |x k - c k| ≤ 1/2 := by
    have hk := hx k (Set.mem_univ k)
    simp only [Set.mem_Ico] at hk
    simp only [c, cubeCorner]
    by_cases h : 1/2 < x k
    · have h' : (2 : ℝ)⁻¹ < x k := by linarith
      simp only [one_div, h', decide_true, ite_true, abs_le]; constructor <;> linarith
    · have h' : ¬ (2 : ℝ)⁻¹ < x k := by simpa using h
      simp only [one_div, h', decide_false, Bool.false_eq_true, ite_false, abs_le]
      push Not at h'; constructor <;> linarith
  have h8 : ‖x - c‖ ^ 2 ≤ (1/8) * S := by
    calc ‖x - c‖ ^ 2 ≤ ∑ k, (x - c) k ^ 2 := norm_sq_le_sum_sq _
      _ ≤ ∑ k, (1/8) * (1 - 1 * Real.cos (2 * Real.pi * x k)) := Finset.sum_le_sum fun k _ => by
          have hb := Real.cos_le_one_sub_mul_cos_sq (x := 2 * Real.pi * (x k - c k)) (by
            rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]
            nlinarith [hsmall k])
          rw [cos_two_pi_sub_corner] at hb
          have : 2 / Real.pi ^ 2 * (2 * Real.pi * (x k - c k)) ^ 2 = 8 * (x k - c k) ^ 2 := by
            field_simp; ring
          simp only [Pi.sub_apply]
          nlinarith
      _ = (1/8) * S := by rw [Finset.mul_sum]
  have hn0 : 0 ≤ ‖x - c‖ ^ 2 := sq_nonneg _
  have h := inv_ofReal_le_of_le (‖x - c‖ ^ 2) S (1/8) hn0 (by norm_num) h8
  unfold invNormSq greenIntegrand
  rw [div_eq_mul_inv, ← ENNReal.ofReal_natCast,
    show (d : ℝ) / 8 = d * (1/8) by ring, ENNReal.ofReal_mul (by positivity), mul_assoc]
  exact mul_le_mul_right h _

/-- Polar coordinates: `∫_{‖y‖<R} ‖y‖^{-2} dy < ∞` iff `r ↦ r^{d-3}` is integrable on `(0,R)`. -/
theorem lintegral_ball_invNormSq_lt_top_iff (d : ℕ) (hd : 0 < d) (R : ℝ) :
    ∫⁻ y in ball (0 : Fin d → ℝ) R, invNormSq y < ⊤ ↔
      IntegrableOn (fun r : ℝ => r ^ ((d : ℝ) - 3)) (Set.Ioo 0 R) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hae : (fun y => invNormSq y) =ᵐ[volume.restrict (ball (0 : Fin d → ℝ) R)]
      fun y => ENNReal.ofReal (‖y‖ ^ (-2 : ℝ)) := by
    refine ae_restrict_of_ae ?_
    have h0 : ∀ᵐ y ∂(volume : Measure (Fin d → ℝ)), y ≠ 0 := by
      rw [ae_iff]; simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton]; exact measure_singleton (μ := (volume : Measure (Fin d → ℝ))) 0
    filter_upwards [h0] with y hy
    have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
    unfold invNormSq
    rw [← ENNReal.ofReal_inv_of_pos (by positivity), Real.rpow_neg hn.le,
      show ‖y‖ ^ (2 : ℝ) = ‖y‖ ^ (2 : ℕ) by exact_mod_cast Real.rpow_natCast ‖y‖ 2]
  rw [lintegral_congr_ae hae]
  have hint : IntegrableOn (fun y : Fin d → ℝ => ‖y‖ ^ (-2 : ℝ)) (ball 0 R) ↔
      ∫⁻ y in ball (0 : Fin d → ℝ) R, ENNReal.ofReal (‖y‖ ^ (-2 : ℝ)) < ⊤ := by
    rw [IntegrableOn, Integrable, ← hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun y => Real.rpow_nonneg (norm_nonneg y) _)]
    exact ⟨fun h => h.2, fun h => ⟨(by fun_prop : Measurable fun y : Fin d → ℝ =>
      ‖y‖ ^ (-2 : ℝ)).aestronglyMeasurable, h⟩⟩
  rw [← hint, integrableOn_fun_norm_addHaar volume (f := fun r : ℝ => r ^ (-2 : ℝ)),
    Module.finrank_fin_fun]
  refine integrableOn_congr_fun (fun r hr => ?_) measurableSet_Ioo
  simp only [smul_eq_mul]
  have hr0 : 0 < r := hr.1
  rw [← Real.rpow_natCast, ← Real.rpow_add hr0]
  congr 1
  rw [Nat.cast_sub hd]; push_cast; ring

theorem norm_sub_cubeCorner_le_one {d : ℕ} (b : Fin d → Bool) (x : Fin d → ℝ)
    (hx : x ∈ unitCube d) : ‖x - cubeCorner b‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => ?_
  have hk := hx k (Set.mem_univ k)
  simp only [Set.mem_Ico] at hk
  simp only [Pi.sub_apply, cubeCorner, Real.norm_eq_abs, abs_le]
  split_ifs <;> constructor <;> linarith

theorem setLIntegral_cube_shift (d : ℕ) (b : Fin d → Bool) :
    ∫⁻ y in (fun y => y + cubeCorner b) ⁻¹' unitCube d, invNormSq y =
      ∫⁻ x in unitCube d, invNormSq (x - cubeCorner b) := by
  have h := (measurePreserving_add_right (volume : Measure (Fin d → ℝ))
    (cubeCorner b)).setLIntegral_comp_preimage (measurableSet_unitCube d)
    ((measurable_invNormSq d).comp (measurable_id.sub_const (cubeCorner b)))
  simpa using h

/-- Lines 4095–4097, analytic part: the torus integral is finite iff `r ↦ r^{d-3}` is integrable
at `0` (comparison `8t² ≤ 1-cos 2πt ≤ 2π²t²` near the corners, then polar coordinates). -/
theorem greenIntegral_lt_top_iff_rpow (d : ℕ) (hd : 0 < d) :
    ∫⁻ x in unitCube d, greenIntegrand d 1 x < ⊤ ↔
      IntegrableOn (fun r : ℝ => r ^ ((d : ℝ) - 3)) (Set.Ioo 0 1) := by
  constructor
  · intro hfin
    rw [← lintegral_ball_invNormSq_lt_top_iff d hd 1]
    have hcover : ball (0 : Fin d → ℝ) 1 ⊆
        ⋃ b : Fin d → Bool, (fun y => y + cubeCorner b) ⁻¹' unitCube d := by
      intro y hy
      rw [mem_ball_zero_iff] at hy
      refine Set.mem_iUnion.mpr ⟨fun k => decide (y k < 0), fun k _ => ?_⟩
      have hk : |y k| < 1 := lt_of_le_of_lt (by simpa using norm_le_pi_norm y k) hy
      rw [abs_lt] at hk
      simp only [Pi.add_apply, cubeCorner, Set.mem_Ico]
      by_cases h : y k < 0
      · simp only [h, decide_true, ite_true]; constructor <;> linarith
      · simp only [h, decide_false, Bool.false_eq_true, ite_false]; push Not at h
        constructor <;> linarith
    calc ∫⁻ y in ball (0 : Fin d → ℝ) 1, invNormSq y
        ≤ ∫⁻ y in ⋃ b : Fin d → Bool, (fun y => y + cubeCorner b) ⁻¹' unitCube d, invNormSq y :=
          lintegral_mono_set hcover
      _ ≤ ∑' b : Fin d → Bool, ∫⁻ y in (fun y => y + cubeCorner b) ⁻¹' unitCube d, invNormSq y :=
          lintegral_iUnion_le _ _
      _ = ∑ b : Fin d → Bool, ∫⁻ x in unitCube d, invNormSq (x - cubeCorner b) := by
          rw [tsum_fintype]; simp only [setLIntegral_cube_shift]
      _ ≤ ∑ _b : Fin d → Bool, ∫⁻ x in unitCube d,
            ENNReal.ofReal (2 * Real.pi ^ 2) * greenIntegrand d 1 x :=
          Finset.sum_le_sum fun b _ => lintegral_mono fun x => invNormSq_le_greenIntegrand hd b x
      _ < ⊤ := by
          rw [lintegral_const_mul _ (measurable_greenIntegrand d 1)]
          exact ENNReal.sum_lt_top.mpr fun b _ =>
            ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
  · intro hint
    have hball := (lintegral_ball_invNormSq_lt_top_iff d hd 2).mpr (by
      have := (rpow_integrable_iff_dim d).1.mp hint
      rw [intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0:ℝ) < 2)]; linarith)
    have hmeas (b : Fin d → Bool) : Measurable fun x => invNormSq (x - cubeCorner b) :=
      (measurable_invNormSq d).comp (measurable_id.sub_const _)
    calc ∫⁻ x in unitCube d, greenIntegrand d 1 x
        ≤ ∫⁻ x in unitCube d, ENNReal.ofReal (d / 8) *
            ∑ b : Fin d → Bool, invNormSq (x - cubeCorner b) := by
          refine setLIntegral_mono (Measurable.const_mul (Finset.measurable_sum _ fun b _ => hmeas b) _)
            fun x hx => (greenIntegrand_le_invNormSq x hx).trans ?_
          gcongr
          exact Finset.single_le_sum (f := fun b => invNormSq (x - cubeCorner b))
            (fun _ _ => zero_le) (Finset.mem_univ _)
      _ = ENNReal.ofReal (d / 8) *
            ∑ b : Fin d → Bool, ∫⁻ x in unitCube d, invNormSq (x - cubeCorner b) := by
          rw [lintegral_const_mul _ (Finset.measurable_sum _ fun b _ => hmeas b),
            lintegral_finsetSum _ fun b _ => hmeas b]
      _ < ⊤ := by
          refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.sum_lt_top.mpr fun b _ => ?_)
          refine lt_of_le_of_lt ?_ hball
          have h := (measurePreserving_sub_right (volume : Measure (Fin d → ℝ))
            (cubeCorner b)).setLIntegral_comp_preimage (measurableSet_ball (x := (0 : Fin d → ℝ)) (ε := 2)) (measurable_invNormSq d)
          rw [← h]
          refine lintegral_mono_set fun x hx => ?_
          simp only [Set.mem_preimage, mem_ball_zero_iff]
          linarith [norm_sub_cubeCorner_le_one b x hx]

/-! ### Recurrence/transience from the Green identity (no use of Pólya's classification) -/

private def latK (d : ℕ) (hd : 0 < d) (x y : Fin d → ℤ) : ℝ≥0∞ := latticeWalkStepKernel d hd x {y}
private def mv {d : ℕ} (i : Fin d) (a : ℤ) : Fin d → ℤ := fun j => if j = i then a else 0

private theorem leads_mv {d : ℕ} (hd : 0 < d) (x : Fin d → ℤ) (i : Fin d) (a : ℤ) :
    sourceKernelLeads (latK d hd) x (x + mv i a) := by
  have step (t : ℤ) (b : Bool) :
      sourceKernelLeads (latK d hd) (x + mv i t) (x + mv i (t + if b then 1 else -1)) := by
    let z := x + mv i t
    have eq : x + mv i (t + if b then 1 else -1) = z + signedCoordinateStep (i, b) := by
      funext j
      by_cases h : j = i <;> cases b <;> simp [mv, z, signedCoordinateStep, h, add_assoc]
    rw [eq]
    refine ⟨1, by decide, ?_⟩
    have hm : signedCoordinateStep (i, b) ∈ latticeStepDirections d :=
      Finset.mem_image.mpr ⟨(i, b), Finset.mem_univ _, rfl⟩
    change 0 < countableKernelPower (latK d hd) 1 z (z + signedCoordinateStep (i, b))
    simp [latK, countableKernelPower_one, latticeWalkStepKernel_displacement,
      latticeStepUniformLaw_atom, hm, ENNReal.mul_ne_top]
  have zero : mv i 0 = 0 := by ext j; simp [mv]
  induction a using Int.induction_on with
  | zero =>
    rw [zero, add_zero]
    simpa [zero] using sourceKernelLeads_trans (latK d hd) (step 0 true) (step 1 false)
  | succ n ih => exact sourceKernelLeads_trans _ ih (step n true)
  | pred n ih => exact sourceKernelLeads_trans _ ih (step (-(n : ℤ)) false)

/-- Irreducibility of the simple walk (line 3991), reproved here. -/
theorem latticeWalk_leads_all {d : ℕ} (hd : 0 < d) (x y : Fin d → ℤ) :
    sourceKernelLeads (fun a b : Fin d → ℤ => latticeWalkStepKernel d hd a {b}) x y := by
  let δ (i : Fin d) := mv i (y i - x i)
  have reach (F : Finset (Fin d)) : sourceKernelLeads (latK d hd) x (x + ∑ i ∈ F, δ i) := by
    induction F using Finset.induction_on with
    | empty =>
      have hz : mv (⟨0, hd⟩ : Fin d) 0 = 0 := by ext j; simp [mv]
      simpa [hz] using leads_mv hd x (⟨0, hd⟩ : Fin d) 0
    | @insert j F hj ih =>
      rw [Finset.sum_insert hj]
      convert sourceKernelLeads_trans _ ih (leads_mv hd (x + ∑ i ∈ F, δ i) j (y j - x j)) using 1
      dsimp [δ]
      abel
  have he : x + ∑ i, δ i = y := by
    funext j
    simp [δ, mv, Finset.sum_apply]
  have h := reach Finset.univ
  rw [he] at h
  exact h

theorem latticeWalk_green_translate {d : ℕ} (hd : 0 < d) (x : Fin d → ℤ) :
    kernelGreenPotential (fun a b : Fin d → ℤ => latticeWalkStepKernel d hd a {b}) x x =
      kernelGreenPotential (fun a b : Fin d → ℤ => latticeWalkStepKernel d hd a {b}) 0 0 := by
  refine tsum_congr fun n => ?_
  have := latticeWalk_power_translate d hd n x 0
  rwa [add_zero] at this

/-- No state is positive recurrent (the counting weight is invariant with infinite mass). -/
theorem latticeWalk_not_positive_recurrent {d : ℕ} (hd : 0 < d) (x : Fin d → ℤ) :
    ¬ chapterPositiveRecurrent (fun a b : Fin d → ℤ => latticeWalkStepKernel d hd a {b})
      (fun a => probabilityMeasure_atom_sum (latticeWalkStepKernel d hd a)
        ((latticeWalkStepKernel_markov d hd).isProbabilityMeasure a)) x := by
  set K := fun a b : Fin d → ℤ => latticeWalkStepKernel d hd a {b}
  set hr := fun a => probabilityMeasure_atom_sum (latticeWalkStepKernel d hd a)
    ((latticeWalkStepKernel_markov d hd).isProbabilityMeasure a)
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hsym (a b : Fin d → ℤ) : K a b = K b a := by
    have sym (i : Fin d) : (a i - b i).natAbs = (b i - a i).natAbs := by
      rw [← neg_sub (b i), Int.natAbs_neg]
    simp only [K, latticeWalkStepKernel_atom, sym]
  have inv : InvariantENNWeight K (fun _ => 1) := by
    intro y
    simp only [mul_one]
    have := hr y
    simpa only [hsym _ y] using this
  rintro ⟨hrec, fin⟩
  have h := invariantWeight_total_eq_mass_mul_meanReturnTime K hr (fun _ => 1) inv
    (fun _ => ENNReal.one_ne_top) ⟨0, zero_lt_one⟩ (latticeWalk_leads_all hd) x
    ((sourceStateRecurrent_iff_actual_return _ _ _).mp hrec)
  simp only [ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero, one_mul] at h
  exact fin.ne h.symm

/-- Lines 4095–4099 (repaired): the torus integral is finite iff `r ↦ r^{d-3}` is integrable at
`0` (analytic comparison + polar coordinates), iff `d > 2`, iff `d ≥ 3`. Through the Green
identity `G(0,0) = ∫ d/∑(1-cos 2πxₖ)` and the Green criterion, every state is recurrent iff
`d ≤ 2`; with the absence of positive recurrence, all states are null recurrent if `d ≤ 2` and
all transient (finite Green function) if `d ≥ 3`. Pólya's classification is not used. -/
theorem source_lattice_green_integral_dimension_analytic (d : ℕ) (hd : 0 < d) :
    let K := fun x y : Fin d → ℤ => latticeWalkStepKernel d hd x {y}
    let hr := fun a => probabilityMeasure_atom_sum (latticeWalkStepKernel d hd a)
      ((latticeWalkStepKernel_markov d hd).isProbabilityMeasure a)
    (∫⁻ x in unitCube d, greenIntegrand d 1 x < ⊤ ↔
      IntegrableOn (fun r : ℝ => r ^ ((d : ℝ) - 3)) (Set.Ioo 0 1)) ∧
    (IntegrableOn (fun r : ℝ => r ^ ((d : ℝ) - 3)) (Set.Ioo 0 1) ↔ (2 : ℝ) < d) ∧
    ((2 : ℝ) < d ↔ 3 ≤ d) ∧
    (∀ x, sourceStateRecurrent K hr x ↔ d ≤ 2) ∧
    (d ≤ 2 → ∀ x, chapterNullRecurrent K hr x) ∧
    (3 ≤ d → ∀ x, sourceStateTransient K hr x ∧ kernelGreenPotential K x x < ⊤) := by
  intro K hr
  obtain ⟨h1, h2⟩ := rpow_integrable_iff_dim d
  have hA := greenIntegral_lt_top_iff_rpow d hd
  have hfin : kernelGreenPotential K 0 0 < ⊤ ↔ 3 ≤ d := by
    rw [lattice_green_eq_torus_integral d hd]; exact hA.trans (h1.trans h2)
  have hrec (x : Fin d → ℤ) : sourceStateRecurrent K hr x ↔ d ≤ 2 := by
    rw [sourceStateRecurrent_iff_green, latticeWalk_green_translate hd x, ← not_lt_top_iff, hfin]
    omega
  refine ⟨hA, h1, h2, hrec, fun hlow x => ?_, fun hhigh x => ?_⟩
  · have hx := (hrec x).mpr hlow
    exact ⟨hx, by_contra fun ht =>
      latticeWalk_not_positive_recurrent hd x ⟨hx, lt_top_iff_ne_top.mpr ht⟩⟩
  · refine ⟨(sourceStateTransient_iff_not_recurrent K hr x).mpr fun h => ?_, ?_⟩
    · have := (hrec x).mp h; omega
    · rw [latticeWalk_green_translate hd x]; exact hfin.mpr hhigh

end ProSto.Markov
