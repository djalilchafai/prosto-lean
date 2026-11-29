import ProSto.Brownian.KolmogorovDyadicFloorChain
import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Algebra.Order.Archimedean.Basic

/-! Source `kolcon`: the geometric floor-chain modulus gives the claimed
Hölder exponent at arbitrary pairs, with an explicit finite constant. -/
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem kolconUnit_dist_le_one (s t : unitInterval) : dist s t ≤ 1 := by
  rw [Subtype.dist_eq, Real.dist_eq, abs_sub_le_iff]
  constructor <;> linarith [s.2.1, s.2.2, t.2.1, t.2.2]

theorem kolcon_ofReal_inv_pow (n : ℕ) :
    ENNReal.ofReal (1/(2 : ℝ)^n) = (2 : ℝ≥0∞)^(-(n : ℝ)) := by
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, one_div,
    ← ENNReal.rpow_natCast, ENNReal.rpow_neg]

def kolconHolderConstant (C : ℝ≥0∞) (γ : ℝ) : ℝ≥0∞ :=
  let q : ℝ≥0∞ := (2 : ℝ≥0∞)^(-γ)
  (C*q/(1-q)+C+C*q/(1-q))*(2 : ℝ≥0∞)^γ

theorem kolconHolderConstant_finite (C : ℝ≥0∞) (hC : C ≠ ∞) (γ : ℝ) (hγ : 0 < γ) :
    kolconHolderConstant C γ ≠ ∞ := by
  have hq : (2 : ℝ≥0∞)^(-γ) < 1 :=
    ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hγ)
  dsimp [kolconHolderConstant]
  finiteness [(tsub_pos_iff_lt.mpr hq).ne']

/-- Quantitative source Hölder conclusion for the actual constructed limit. -/
theorem kolconFloorLimit_holder
    {E : Type*} [EMetricSpace E] [CompleteSpace E] [Nonempty E]
    (f : ℝ≥0 → E) (C : ℝ≥0∞) (hC : C ≠ ∞) (γ : ℝ) (hγ : 0 < γ)
    (hEdge : ∀ n (i : Fin (2^n)),
      edist (f (kolconDyadicTime n (i.val+1))) (f (kolconDyadicTime n i.val)) ≤
        C*(2 : ℝ≥0∞)^(-γ*n)) :
    HolderWith (kolconHolderConstant C γ).toNNReal γ.toNNReal (kolconFloorLimit f) := by
  let q : ℝ≥0∞ := (2 : ℝ≥0∞)^(-γ)
  have hq : q < 1 := ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hγ)
  have hpow (n : ℕ) : q^n = (2 : ℝ≥0∞)^(-γ*n) := by
    dsimp [q]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  have hEdge' : ∀ n (i : Fin (2^n)),
      edist (f (kolconDyadicTime n (i.val+1))) (f (kolconDyadicTime n i.val)) ≤ C*q^n := by
    intro n i
    simpa only [hpow] using hEdge n i
  intro s t
  rw [ENNReal.coe_toNNReal (kolconHolderConstant_finite C hC γ hγ), Real.coe_toNNReal _ hγ.le]
  by_cases heq : s=t
  · subst t
    simp only [edist_self, ENNReal.zero_rpow_of_pos hγ, mul_zero, le_refl]
  have hdpos : 0 < dist s t := dist_pos.mpr heq
  obtain ⟨n, hlow, hhigh⟩ := exists_nat_pow_near_of_lt_one hdpos (kolconUnit_dist_le_one s t)
    (by norm_num : (0 : ℝ)<1/2) (by norm_num : (1/2 : ℝ)<1)
  have hhigh' : dist s t ≤ 1/(2 : ℝ)^n := by simpa only [one_div, inv_pow] using hhigh
  have hlow' : 1/(2 : ℝ)^n ≤ 2*dist s t := by
    have he : (1/2 : ℝ)^(n+1) = (1/(2 : ℝ)^n)/2 := by
      rw [pow_succ]
      simp only [one_div, inv_pow]
      ring
    rw [he] at hlow
    linarith
  have hscale : (2 : ℝ≥0∞)^(-(n : ℝ)) ≤ (2 : ℝ≥0∞)*edist s t := by
    have hh := ENNReal.ofReal_le_ofReal hlow'
    rwa [kolcon_ofReal_inv_pow, ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat, ← edist_dist] at hh
  have hscalePow := ENNReal.rpow_le_rpow hscale hγ.le
  have hid : ((2 : ℝ≥0∞)^(-(n : ℝ)))^γ = q^n := by
    rw [← ENNReal.rpow_mul, hpow]
    congr 1
    ring
  rw [hid, ENNReal.mul_rpow_of_nonneg _ _ hγ.le] at hscalePow
  have hmod := kolconFloorLimit_modulus f C q hC hq hEdge' n s t hhigh'
  refine hmod.trans ?_
  dsimp [kolconHolderConstant]
  calc
    (C*q/(1-q)+C+C*q/(1-q))*q^n ≤
        (C*q/(1-q)+C+C*q/(1-q))*((2 : ℝ≥0∞)^γ*edist s t^γ) := by gcongr
    _ = _ := by ring

end ProSto.Brownian
