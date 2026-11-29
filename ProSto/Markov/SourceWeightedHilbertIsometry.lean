import ProSto.Markov.ReversibilityFunctionalFullSourceTheorem

/-! Complex weighted sequences on the original countable state space.
The course inner product is linear in its first variable and hence reverses
Mathlib's two arguments. -/
open Filter MeasureTheory Set
open scoped ENNReal ComplexConjugate
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]

def atomicSquareEnergy (μ : Measure E) (f : E → ℂ) : ℝ≥0∞ :=
  ∑' x, ENNReal.ofReal (‖f x‖^2) * μ {x}

theorem weighted_hilbert_membership_pairing (μ : Measure E) :
    CompleteSpace (Lp ℂ 2 μ) ∧
    (∀ f : E → ℂ, MemLp f 2 μ ↔ atomicSquareEnergy μ f < ⊤) ∧
    ∀ f g : Lp ℂ 2 μ, inner ℂ g f = ∑' x, μ.real {x} • (f x * star (g x)) := by
  refine ⟨inferInstance,?_,?_⟩
  · intro f
    have m := (measurable_of_countable f).aestronglyMeasurable (μ:=μ)
    rw [memLp_two_iff_integrable_sq_norm m]
    change (_ ∧ HasFiniteIntegral _ μ) ↔ _
    rw [and_iff_right ((measurable_of_countable _).aestronglyMeasurable),
      hasFiniteIntegral_iff_ofReal (ae_of_all μ (fun x => sq_nonneg ‖f x‖)), lintegral_countable']
    rfl
  · intro f g
    rw [L2.inner_def,integral_countable (L2.integrable_inner (𝕜:=ℂ) g f)]
    rfl

theorem weighted_hilbert_quotient (μ : Measure E) (f g : E → ℂ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (hf.toLp f = hg.toLp g ↔ f =ᵐ[μ] g) ∧
    (hf.toLp f = hg.toLp g ↔ ∀ x, μ {x}≠0 → f x=g x) :=
  ⟨hf.toLp_eq_toLp_iff hg,(hf.toLp_eq_toLp_iff hg).trans ae_iff_of_countable⟩

def sqrtAtom (μ : Measure E) (x : E) : ℂ := Real.sqrt (μ.real {x})

private lemma sqrtAtom_zero {μ : Measure E} {x : E} (h : μ {x}=0) : sqrtAtom μ x=0 := by
  simp [sqrtAtom,measureReal_def,h]

private lemma sqrtAtom_ne_zero {μ : Measure E} {x : E} (hne : μ {x}≠0) (hf : μ {x}≠⊤) :
    sqrtAtom μ x≠0 := by
  have h := Real.sqrt_pos.mpr (ENNReal.toReal_pos hne hf)
  unfold sqrtAtom
  exact_mod_cast h.ne'

private lemma sqrtAtom_mul_congr (μ : Measure E) {f g : E → ℂ} (h : f =ᵐ[μ] g) (x : E) :
    sqrtAtom μ x * f x = sqrtAtom μ x * g x := by
  by_cases hz : μ {x}=0
  · simp [sqrtAtom_zero hz]
  · rw [ae_iff_of_countable.mp h x hz]

private lemma sqrtAtom_energy (μ : Measure E) (hf : ∀ x,μ {x}≠⊤) (f : E → ℂ) :
    atomicSquareEnergy Measure.count (fun x => sqrtAtom μ x * f x) = atomicSquareEnergy μ f := by
  unfold atomicSquareEnergy
  apply tsum_congr
  intro x
  have val : ‖sqrtAtom μ x‖^2 = μ.real {x} := by
    simp [sqrtAtom,Real.norm_eq_abs,abs_of_nonneg,Real.sq_sqrt]
  rw [Measure.count_singleton,mul_one,norm_mul,mul_pow,val,
    ENNReal.ofReal_mul measureReal_nonneg,measureReal_def,ENNReal.ofReal_toReal (hf x),mul_comm]

private lemma sqrtAtom_memLp_iff (μ : Measure E) (hf : ∀ x,μ {x}≠⊤) (f : E → ℂ) :
    MemLp (fun x => sqrtAtom μ x * f x) 2 Measure.count ↔ MemLp f 2 μ := by
  rw [(weighted_hilbert_membership_pairing _).2.1,
    (weighted_hilbert_membership_pairing _).2.1, sqrtAtom_energy μ hf f]

private def sqrtAtomAction (μ : Measure E) (hf : ∀ x,μ {x}≠⊤) (f : Lp ℂ 2 μ) : Lp ℂ 2 (Measure.count : Measure E) :=
  ((sqrtAtom_memLp_iff μ hf f).mpr (Lp.memLp f)).toLp _

private lemma sqrtAtomAction_apply (μ : Measure E) (hf : ∀ x,μ {x}≠⊤) (f : Lp ℂ 2 μ) (x : E) :
    sqrtAtomAction μ hf f x = sqrtAtom μ x * f x :=
  Measure.ae_count_iff.mp (MemLp.coeFn_toLp _) x

private lemma weighted_norm_energy (μ : Measure E) (f : Lp ℂ 2 μ) :
    ‖f‖^2=(atomicSquareEnergy μ f).toReal := by
  rw [sourceComplexL2_norm_sq]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all μ (fun x => sq_nonneg ‖f x‖))
    (measurable_of_countable _).aestronglyMeasurable,lintegral_countable']
  rfl

def sqrtAtomIsometry (μ : Measure E) (hf : ∀ x,μ {x}≠⊤) :
    Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 (Measure.count : Measure E) where
  toFun := sqrtAtomAction μ hf
  map_add' f g := by
    apply Lp.ext
    apply Measure.ae_count_iff.mpr
    intro x
    rw [sqrtAtomAction_apply,Measure.ae_count_iff.mp (Lp.coeFn_add _ _) x]
    rw [sqrtAtom_mul_congr μ (Lp.coeFn_add f g) x]
    simp [sqrtAtomAction_apply,mul_add]
  map_smul' z f := by
    apply Lp.ext
    apply Measure.ae_count_iff.mpr
    intro x
    rw [sqrtAtomAction_apply,Measure.ae_count_iff.mp (Lp.coeFn_smul _ _) x]
    rw [sqrtAtom_mul_congr μ (Lp.coeFn_smul z f) x]
    simp [sqrtAtomAction_apply,smul_eq_mul,mul_left_comm]
  norm_map' f := by
    have h : ‖sqrtAtomAction μ hf f‖^2=‖f‖^2 := by
      rw [weighted_norm_energy,weighted_norm_energy]
      have eq : (sqrtAtomAction μ hf f : E → ℂ)=fun x => sqrtAtom μ x*f x := funext (sqrtAtomAction_apply μ hf f)
      rw [eq,sqrtAtom_energy μ hf f]
    change ‖sqrtAtomAction μ hf f‖ = ‖f‖
    nlinarith [norm_nonneg f,norm_nonneg (sqrtAtomAction μ hf f)]

theorem square_root_mass_linear_isometry (μ : Measure E) (hf : ∀ x,μ {x}≠⊤) :
    let T := sqrtAtomIsometry μ hf
    (∀ f : Lp ℂ 2 μ, ∀ x,T f x = (Real.sqrt (μ.real {x}) : ℂ) * f x) ∧
    (Function.Bijective T ↔ ∀ x,0<μ {x}) := by
  intro T
  refine ⟨sqrtAtomAction_apply μ hf,?_⟩
  constructor
  · rintro ⟨_,onto⟩ x
    by_contra! h
    have zero := nonpos_iff_eq_zero.mp h
    let u := (sourceComplexAtom_memLp (Measure.count : Measure E) x (by simp)).toLp (sourceComplexAtom x)
    obtain ⟨f,e⟩ := onto u
    have z := congrArg (fun g : Lp ℂ 2 (Measure.count : Measure E) => g x) e
    change sqrtAtomAction μ hf f x=u x at z
    rw [sqrtAtomAction_apply,sqrtAtom_zero zero,zero_mul] at z
    have atx : u x=1 := by
      rw [show u x=sourceComplexAtom x x from Measure.ae_count_iff.mp (MemLp.coeFn_toLp _) x]
      simp [sourceComplexAtom]
    exact zero_ne_one (z.trans atx)
  · intro full
    refine ⟨T.injective,fun g => ?_⟩
    let f := fun x => (sqrtAtom μ x)⁻¹ * g x
    have orig (x : E) : sqrtAtom μ x * f x = g x := by
      simp [f,sqrtAtom_ne_zero (full x).ne' (hf x)]
    have mem : MemLp f 2 μ := (sqrtAtom_memLp_iff μ hf f).mp ((funext orig) ▸ Lp.memLp g)
    refine ⟨mem.toLp f,?_⟩
    apply Lp.ext
    apply Measure.ae_count_iff.mpr
    intro x
    exact (sqrtAtomAction_apply μ hf (mem.toLp f) x).trans ((sqrtAtom_mul_congr μ mem.coeFn_toLp x).trans (orig x))
theorem square_root_mass_diagonal_matrix [DecidableEq E] (μ : Measure E) (hf : ∀ x,μ {x}≠⊤)
    (f : Lp ℂ 2 μ) (x : E) :
    sqrtAtomIsometry μ hf f x = ∑' y, Matrix.diagonal (sqrtAtom μ) x y * f y := by
  rw [tsum_eq_single x]
  · rw [Matrix.diagonal_apply_eq]
    exact (square_root_mass_linear_isometry μ hf).1 f x
  · intro y hy
    simp [Matrix.diagonal_apply,Ne.symm hy]
/-- Algebraic invertibility of the diagonal weight on unrestricted
coordinate sequences. No uniform lower bound on positive atom masses is needed. -/
theorem atom_diagonal_coordinate_inverse (μ : Measure E) (hf : ∀ x,μ {x}≠⊤) :
    Function.Bijective (fun f : E → ℂ => fun x => (μ.real {x} : ℂ)*f x) ↔ ∀ x,0<μ {x} := by
  constructor
  · rintro ⟨_,onto⟩ x
    obtain ⟨f,eq⟩ := onto (fun _ => 1)
    by_contra! h
    have hz := nonpos_iff_eq_zero.mp h
    have e := congrFun eq x
    simp [measureReal_def,hz] at e
  · intro pos
    have nz (x : E) : (μ.real {x} : ℂ)≠0 := by
      exact_mod_cast (ENNReal.toReal_pos (pos x).ne' (hf x)).ne'
    constructor
    · intro f g eq
      funext x
      exact mul_left_cancel₀ (nz x) (congrFun eq x)
    · intro g
      refine ⟨fun x => (μ.real {x} : ℂ)⁻¹ * g x,?_⟩
      funext x
      simp [nz x]
end ProSto.Markov
