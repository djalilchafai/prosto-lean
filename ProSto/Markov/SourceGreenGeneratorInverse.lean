import ProSto.Markov.SourceCommunicationRecurrence
import ProSto.Markov.InvariantTransientDominatedLimit
import ProSto.Markov.SourceLatticeWalkTransition
import ProSto.Markov.NaturalPositivePaths

/-! The countable matrix products in the potential remark of `ch-markov.tex`,
lines 1181–1194, as referenced at lines 710–712. -/

open Filter
open scoped ENNReal Topology

noncomputable section
namespace ProSto.Markov

variable {E : Type*} [DecidableEq E]

/-- The signed entry of the generator P − I. -/
def greenGeneratorEntry (K : E → E → ℝ≥0∞) (x y : E) : ℝ :=
  (K x y).toReal - if x = y then 1 else 0

/-- The partial Green kernel includes the term at time zero. -/
def greenPartialPotential (K : E → E → ℝ≥0∞) (n : ℕ) (x y : E) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (n+1), countableKernelPower K k x y

/-- Entrywise convergence, including entries with infinite Green potential. -/
theorem greenPartialPotential_tendsto [Countable E] (K : E → E → ℝ≥0∞) (x y : E) :
    Tendsto (fun n => greenPartialPotential K n x y) atTop (𝓝 (kernelGreenPotential K x y)) :=
  (ENNReal.summable (f := fun k => countableKernelPower K k x y)).hasSum.tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)

private theorem greenRealHasSum {ι : Type*} {f : ι → ℝ≥0∞} {v : ℝ≥0∞}
    (hs : ∑' i, f i = v) (hv : v ≠ ⊤) : HasSum (fun i => (f i).toReal) v.toReal := by
  have hfin : ∑' i, f i ≠ ⊤ := hs ▸ hv
  rw [← hs, ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hfin)]
  exact (ENNReal.summable_toReal hfin).hasSum

private theorem greenLeftPower (K : E → E → ℝ≥0∞) (n : ℕ) (x y : E) :
    countableKernelComp K (countableKernelPower K n) x y = countableKernelPower K (n+1) x y := by
  have h := congrFun (congrFun (greenCountableKernelPower_add K 1 n) x) y
  simpa only [Nat.one_add, show countableKernelPower K 1 = K from
    funext fun a => funext fun b => countableKernelPower_one K a b] using h.symm

private theorem greenIdentityLeft (g : E → ℝ) (x : E) :
    HasSum (fun z => (if x = z then (1 : ℝ) else 0) * g z) (g x) := by
  apply (hasSum_ite_eq' x (g x)).congr_fun
  intro z
  by_cases h : x = z <;> simp [h]

private theorem greenIdentityRight (g : E → ℝ) (y : E) :
    HasSum (fun z => g z * (if z = y then (1 : ℝ) else 0)) (g y) := by
  apply (hasSum_ite_eq y (g y)).congr_fun
  intro z
  by_cases h : z = y <;> simp [h]

private theorem greenPowerGeneratorProducts (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1)
    (k : ℕ) (x y : E) :
    let p (j : ℕ) (a b : E) := (countableKernelPower K j a b).toReal
    HasSum (fun z => greenGeneratorEntry K x z * p k z y) (p (k+1) x y - p k x y) ∧
    HasSum (fun z => p k x z * greenGeneratorEntry K z y) (p (k+1) x y - p k x y) := by
  have hfin := ne_top_of_le_ne_top ENNReal.one_ne_top (countableKernelPower_le_one K hK (k+1) x y)
  have hl := greenRealHasSum (f := fun z => K x z * countableKernelPower K k z y)
    (greenLeftPower K k x y) hfin
  have hr := greenRealHasSum (f := fun z => countableKernelPower K k x z * K z y)
    (v := countableKernelPower K (k+1) x y) rfl hfin
  simp only [ENNReal.toReal_mul] at hl hr
  exact ⟨by simpa only [greenGeneratorEntry, sub_mul] using
            hl.sub (greenIdentityLeft (fun z => (countableKernelPower K k z y).toReal) x),
         by simpa only [greenGeneratorEntry, mul_sub] using
            hr.sub (greenIdentityRight (fun z => (countableKernelPower K k x z).toReal) y)⟩

/-- Both signed products of the partial Green matrix with L telescope. -/
theorem greenPartialPotential_generator (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1)
    (n : ℕ) (x y : E) :
    let v := (countableKernelPower K (n+1) x y).toReal - if x = y then 1 else 0
    HasSum (fun z => greenGeneratorEntry K x z * (greenPartialPotential K n z y).toReal) v ∧
    HasSum (fun z => (greenPartialPotential K n x z).toReal * greenGeneratorEntry K z y) v := by
  have hp (a b : E) : (greenPartialPotential K n a b).toReal =
      ∑ k ∈ Finset.range (n+1), (countableKernelPower K k a b).toReal :=
    ENNReal.toReal_sum (fun k _ => ne_top_of_le_ne_top ENNReal.one_ne_top (countableKernelPower_le_one K hK k a b))
  have h₀ : (countableKernelPower K 0 x y).toReal = if x = y then 1 else 0 := by
    by_cases h : x = y <;> simp [countableKernelPower, h]
  have hl := hasSum_sum (s := Finset.range (n+1)) (fun k _ => (greenPowerGeneratorProducts K hK k x y).1)
  have hr := hasSum_sum (s := Finset.range (n+1)) (fun k _ => (greenPowerGeneratorProducts K hK k x y).2)
  dsimp only at hl hr ⊢
  simp_rw [hp, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_range_sub (fun k => (countableKernelPower K k x y).toReal), h₀] at hl hr
  exact ⟨hl, hr⟩

variable [Countable E]

/-- The two occupation potentials and the signed generator attached to P. -/
theorem greenGenerator_definitions (K : E → E → ℝ≥0∞) (x y : E) :
    kernelGreenPotential K x y = ∑' n : ℕ, countableKernelPower K n x y ∧
    kernelGreenPotentialStar K x y = ∑' n : ℕ, countableKernelPower K (n+1) x y ∧
    greenGeneratorEntry K x y = (K x y).toReal - (if x = y then 1 else 0) :=
  ⟨rfl, rfl, rfl⟩

/-- Multiplication by one transition on either side gives the positive-time
Green potential, including infinite entries. -/
theorem greenProductsStar (K : E → E → ℝ≥0∞) (x y : E) :
    countableKernelComp K (kernelGreenPotential K) x y = kernelGreenPotentialStar K x y ∧
    countableKernelComp (kernelGreenPotential K) K x y = kernelGreenPotentialStar K x y := by
  constructor
  · unfold countableKernelComp kernelGreenPotential kernelGreenPotentialStar
    simp_rw [← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    exact tsum_congr (fun n => greenLeftPower K n x y)
  · unfold countableKernelComp kernelGreenPotential kernelGreenPotentialStar
    simp_rw [← ENNReal.tsum_mul_right]
    rw [ENNReal.tsum_comm]
    rfl

/-- For a transient chain both PG and GP converge entrywise to G − I.
Both products of the Green kernel with the negative generator converge
entrywise to the identity kernel. -/
theorem transientGreen_generator_inverse [MeasurableSpace E] [MeasurableSingletonClass E]
    (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1) (htrans : ∀ x, sourceStateTransient K hK x)
    (x y : E) :
    let g (a b : E) := (kernelGreenPotential K a b).toReal
    let δ : ℝ := if x = y then 1 else 0
    kernelGreenPotential K x y ≠ ⊤ ∧
    HasSum (fun z => (K x z).toReal * g z y) (g x y - δ) ∧
    HasSum (fun z => g x z * (K z y).toReal) (g x y - δ) ∧
    HasSum (fun z => -greenGeneratorEntry K x z * g z y) δ ∧
    HasSum (fun z => g x z * -greenGeneratorEntry K z y) δ := by
  dsimp only
  have hfin := canonicalGreen_incoming_finite_of_returnProbability_lt_one K hK y (htrans y) x
  have hs : kernelGreenPotential K x y = countableKernelPower K 0 x y + kernelGreenPotentialStar K x y :=
    tsum_eq_zero_add' ENNReal.summable
  have hne := ENNReal.add_ne_top.mp (hs ▸ hfin)
  have hsum := congrArg ENNReal.toReal hs
  rw [ENNReal.toReal_add hne.1 hne.2] at hsum
  have h₀ : (countableKernelPower K 0 x y).toReal = if x = y then 1 else 0 := by
    by_cases h : x = y <;> simp [countableKernelPower, h]
  rw [h₀] at hsum
  have hstar := eq_sub_of_add_eq' hsum.symm
  have hl := greenRealHasSum (f := fun z => K x z * kernelGreenPotential K z y) (greenProductsStar K x y).1 hne.2
  have hr := greenRealHasSum (f := fun z => kernelGreenPotential K x z * K z y) (greenProductsStar K x y).2 hne.2
  simp only [ENNReal.toReal_mul, hstar] at hl hr
  refine ⟨hfin, hl, hr, ?_, ?_⟩
  · simpa only [greenGeneratorEntry, neg_sub, sub_mul, sub_sub_cancel] using
      (greenIdentityLeft (fun z => (kernelGreenPotential K z y).toReal) x).sub hl
  · simpa only [greenGeneratorEntry, neg_sub, mul_sub, sub_sub_cancel] using
      (greenIdentityRight (fun z => (kernelGreenPotential K x z).toReal) y).sub hr

/-- On the simple lattice walk the generator applied to any real function is
the average of its nearest-neighbor differences. -/
theorem latticeWalk_generator_laplacian (d : ℕ) (hd : 0 < d) (x : Fin d → ℤ)
    (f : (Fin d → ℤ) → ℝ) :
    HasSum (fun y => greenGeneratorEntry (fun a b => latticeWalkStepKernel d hd a {b}) x y * f y)
      ((2 * (d : ℝ))⁻¹ * ∑ v ∈ latticeStepDirections d, (f (x + v) - f x)) := by
  let S := latticeStepDirections d
  let N := S.image (fun v => x + v)
  let c := (2 * (d : ℝ))⁻¹
  have hmem (y : Fin d → ℤ) : y ∈ N ↔ y - x ∈ S := by
    constructor
    · intro h
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h
      simpa using hv
    · intro h
      exact Finset.mem_image.mpr ⟨y-x, h, by abel⟩
  have hatom (y : Fin d → ℤ) : (latticeWalkStepKernel d hd x {y}).toReal =
      if y ∈ N then c else 0 := by
    simp only [latticeWalkStepKernel_displacement, latticeStepUniformLaw_atom, hmem, S]
    split <;> simp [c]
  have hP := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional _) (s := N)
    (f := fun y => (latticeWalkStepKernel d hd x {y}).toReal * f y)
    (fun y hy => by simp [hatom, hy])
  have hfinite : ∑ y ∈ N, (latticeWalkStepKernel d hd x {y}).toReal * f y =
      c * ∑ v ∈ S, f (x+v) := by
    calc
      _ = ∑ y ∈ N, c * f y := Finset.sum_congr rfl (fun y hy => by simp [hatom, hy])
      _ = c * ∑ v ∈ S, f (x+v) := by
        rw [← Finset.mul_sum, Finset.sum_image]
        intro a _ b _ h
        exact add_left_cancel h
  rw [hfinite] at hP
  have hid := hP.sub (greenIdentityLeft f x)
  have hnorm : c * (S.card : ℝ) = 1 := by
    simp only [S, c, latticeStepDirections_card, Nat.cast_mul, Nat.cast_ofNat]
    exact inv_mul_cancel₀ (by positivity)
  have hdiff : c * ∑ v ∈ S, (f (x+v) - f x) = c * (∑ v ∈ S, f (x+v)) - f x := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub, ← mul_assoc, hnorm, one_mul]
  rw [hdiff]
  simpa only [greenGeneratorEntry, sub_mul] using hid

end ProSto.Markov
