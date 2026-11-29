import ProSto.Markov.LatticeCubicProjectionTransience
import ProSto.Markov.SourceIntegerWalkRecurrence

/-! For the planar nearest-neighbor walk, sum and difference coordinates
have the product transition law of two simple symmetric integer walks. -/
open Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
private abbrev Plane := Fin 2 → ℤ
private def planarK (x y : Plane) := latticeWalkStepKernel 2 (by decide) x {y}
private def u (x y : Plane) : ℤ := (y 0-x 0)+(y 1-x 1)
private def v (x y : Plane) : ℤ := (y 0-x 0)-(y 1-x 1)
private abbrev q (n : ℕ) (j : ℤ) := countableKernelPower symmetricIntegerWalkKernel n 0 j

private theorem symmetric_step (n : ℕ) (j : ℤ) :
    q (n+1) j = (q n (j-1)+q n (j+1))* (2:ℝ≥0∞)⁻¹ := by
  have e (z : ℤ) : symmetricIntegerWalkKernel z j =
      (if z = j-1 then (2 : ℝ≥0∞)⁻¹ else 0)+(if z=j+1 then (2:ℝ≥0∞)⁻¹ else 0) := by
    rw [symmetricIntegerWalkKernel,integerWalkStepKernel_diagonals,ENNReal.one_sub_inv_two]
    split_ifs <;> first | omega | simp_all
  change (∑' z, q n z*symmetricIntegerWalkKernel z j) = _
  simp_rw [e,mul_add,mul_ite,mul_zero]
  rw [ENNReal.tsum_add]
  simp [add_mul]

private theorem planar_coordinates (n : ℕ) (x y : Plane) :
    countableKernelPower planarK n x y = q n (u x y)*q n (v x y) := by
  induction n generalizing x with
  | zero =>
    by_cases h : x=y
    · simp [h,u,v,q,countableKernelPower]
    · have hh : u x y ≠ 0 ∨ v x y ≠ 0 := by
        by_contra! hh
        obtain ⟨hu,hv⟩ := hh
        dsimp [u,v] at hu hv
        apply h; ext i; fin_cases i <;> dsimp <;> omega
      rcases hh with hu | hv
      · simp [q,countableKernelPower,h,Ne.symm hu]
      · simp [q,countableKernelPower,h,Ne.symm hv]
  | succ n ih =>
    have left := congrFun (congrFun (greenCountableKernelPower_add planarK 1 n) x) y
    simp only [Nat.one_add,countableKernelComp,show countableKernelPower planarK 1=planarK from
      funext fun a => funext (countableKernelPower_one planarK a)] at left
    rw [left,show (∑' z,planarK x z*countableKernelPower planarK n z y) = _ from
      lattice_kernel_average 2 (by decide) x (fun z => countableKernelPower planarK n z y)]
    rw [Fintype.sum_prod_type,Fin.sum_univ_two]
    simp only [Fintype.sum_bool,ih,symmetric_step]
    have cu (i : Fin 2) (b : Bool) : u (x+signedCoordinateStep (i,b)) y =
        if b then u x y-1 else u x y+1 := by
      fin_cases i <;> cases b <;> simp [u,signedCoordinateStep] <;> ring
    have cv (i : Fin 2) (b : Bool) : v (x+signedCoordinateStep (i,b)) y =
        if i=0 then (if b then v x y-1 else v x y+1)
        else (if b then v x y+1 else v x y-1) := by
      fin_cases i <;> cases b <;> simp [v,signedCoordinateStep] <;> ring
    simp only [cu,cv]
    norm_num
    have hc : (4:ℝ≥0∞)⁻¹ = (2:ℝ≥0∞)⁻¹ ^ 2 := by
      rw [show (4:ℝ≥0∞) = 2*2 by norm_num, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),pow_two]
    rw [hc]
    ring

/-- The squared one-dimensional return probabilities are the exact planar
diagonal. Wallis' bound gives a divergent harmonic lower bound for them. -/
theorem lattice_walk_planar_recurrence (x : Fin 2 → ℤ) :
    let K := fun a b : Fin 2 → ℤ => latticeWalkStepKernel 2 (by decide) a {b}
    let hr := fun a => probabilityMeasure_atom_sum (latticeWalkStepKernel 2 (by decide) a)
      ((latticeWalkStepKernel_markov 2 (by decide)).isProbabilityMeasure a)
    (∀ n, countableKernelPower K n x x = countableKernelPower symmetricIntegerWalkKernel n 0 0 ^ 2) ∧
      kernelGreenPotential K x x = ⊤ ∧ sourceStateRecurrent K hr x := by
  intro K hr
  have diag (n : ℕ) : countableKernelPower K n x x = q n 0 ^ 2 := by
    change countableKernelPower planarK n x x = q n 0 ^ 2
    simpa [u,v,pow_two] using planar_coordinates n x x
  have green : kernelGreenPotential K x x = ⊤ := by
    let r (k : ℕ) := (q (2*k) 0).toReal
    have wallis (k : ℕ) : Real.Wallis.W k * (r k ^ 2 * (2*k+1)) = 1 := by
      simp only [r,q,(symmetric_integer_walk_return_formula k).2,ENNReal.toReal_mul,
        ENNReal.toReal_div,ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_natCast,
        ENNReal.toReal_ofNat,Real.Wallis.W_eq_factorial_ratio]
      rw [show 4*k = (2*k)*2 by omega,pow_mul]
      simp only [inv_pow]
      field_simp
    have Wbound : ∀ᶠ k : ℕ in atTop, Real.Wallis.W k ≤ 2 := by
      have l := Stirling.second_wallis_limit (Real.sqrt Real.pi) (by positivity)
        Stirling.tendsto_stirlingSeq_sqrt_pi
      apply (l.eventually_lt_const ?_).mono (fun _ hk => hk.le)
      rw [Real.sq_sqrt Real.pi_pos.le]
      linarith [Real.pi_lt_four]
    by_contra hf
    have sums := ENNReal.summable_toReal (f:=fun n => countableKernelPower K n x x) hf
    have even : Summable (fun k => r k ^ 2) := by
      simpa only [diag,ENNReal.toReal_pow,r,Function.comp_def] using
        (sums.comp_injective (i:=fun k : ℕ => 2*k) (fun a b h => by dsimp at h; omega))
    apply Real.not_summable_one_div_natCast
    apply (even.mul_left 6).of_norm_bounded_eventually_nat
    filter_upwards [Wbound,eventually_ge_atTop 1] with k hw hk
    have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),div_le_iff₀ (by positivity : (0:ℝ)<k)]
    calc
      1 = Real.Wallis.W k * (r k ^ 2 * (2*k+1)) := (wallis k).symm
      _ ≤ 2 * (r k ^ 2 * (3*k)) := by gcongr; linarith
      _ = _ := by ring
  exact ⟨diag,green,(sourceStateRecurrent_iff_green K hr x).mpr green⟩

end ProSto.Markov
