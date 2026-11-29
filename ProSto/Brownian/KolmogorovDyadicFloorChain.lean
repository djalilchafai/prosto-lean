import ProSto.Brownian.KolmogorovDyadicUniformBound
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Topology.UniformSpace.Cauchy

/-! Deterministic floor-chain construction for source `kolcon`.
No path limit or regularity is assumed: neighboring-grid bounds will produce
Cauchy sequences and actual limits by completeness. -/
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
noncomputable section
namespace ProSto.Brownian

def kolconFloorIndex (n : ℕ) (t : unitInterval) : ℕ := Nat.floor ((t : ℝ)*2^n)
def kolconFloorTime (n : ℕ) (t : unitInterval) : ℝ≥0 := kolconDyadicTime n (kolconFloorIndex n t)

theorem kolconFloorIndex_le (n : ℕ) (t : unitInterval) : kolconFloorIndex n t ≤ 2^n := by
  have hh := Nat.floor_le (show 0 ≤ (t : ℝ)*2^n from mul_nonneg t.2.1 (by positivity))
  have hi : (t : ℝ)*2^n ≤ (2 : ℝ)^n := by nlinarith [t.2.2, pow_pos (by norm_num : (0 : ℝ)<2) n]
  have hr : (kolconFloorIndex n t : ℝ) ≤ ((2 : ℕ)^n : ℝ) := by
    simpa only [kolconFloorIndex, Nat.cast_pow, Nat.cast_ofNat] using hh.trans hi
  exact_mod_cast hr

theorem kolconFloorIndex_refine (n : ℕ) (t : unitInterval) :
    kolconFloorIndex (n+1) t = 2*kolconFloorIndex n t ∨
    kolconFloorIndex (n+1) t = 2*kolconFloorIndex n t+1 := by
  let k := kolconFloorIndex n t
  let j := kolconFloorIndex (n+1) t
  have hk0 : (k : ℝ) ≤ (t : ℝ)*2^n := Nat.floor_le (mul_nonneg t.2.1 (by positivity))
  have hk1 : (t : ℝ)*2^n < (k : ℝ)+1 := Nat.lt_floor_add_one _
  have hj0 : (j : ℝ) ≤ (t : ℝ)*2^(n+1) := Nat.floor_le (mul_nonneg t.2.1 (by positivity))
  have hj1 : (t : ℝ)*2^(n+1) < (j : ℝ)+1 := Nat.lt_floor_add_one _
  rw [pow_succ] at hj0 hj1
  have hlow : 2*(k : ℝ) < (j : ℝ)+1 := by nlinarith
  have hhigh : (j : ℝ) < 2*(k : ℝ)+2 := by nlinarith
  have hlowN : 2*k < j+1 := by exact_mod_cast hlow
  have hhighN : j < 2*k+2 := by exact_mod_cast hhigh
  change j=2*k ∨ j=2*k+1
  omega

theorem kolconDyadicTime_double (n k : ℕ) :
    kolconDyadicTime (n+1) (2*k) = kolconDyadicTime n k := by
  simp only [kolconDyadicTime, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
  field_simp

/-- Every refinement moves by at most one neighboring edge at the next level. -/
theorem kolconFloorChain_step {E : Type*} [PseudoEMetricSpace E]
    (f : ℝ≥0 → E) (C q : ℝ≥0∞)
    (hEdge : ∀ n (i : Fin (2^n)),
      edist (f (kolconDyadicTime n (i.val+1))) (f (kolconDyadicTime n i.val)) ≤ C*q^n)
    (n : ℕ) (t : unitInterval) :
    edist (f (kolconFloorTime n t)) (f (kolconFloorTime (n+1) t)) ≤ C*q^(n+1) := by
  rcases kolconFloorIndex_refine n t with he | he
  · simp only [kolconFloorTime, he, kolconDyadicTime_double, edist_self]
    exact zero_le
  · have hk := kolconFloorIndex_le (n+1) t
    rw [he, pow_succ] at hk
    have hi : 2*kolconFloorIndex n t < 2^(n+1) := by rw [pow_succ]; omega
    have hh := hEdge (n+1) ⟨2*kolconFloorIndex n t, hi⟩
    simpa only [kolconFloorTime, he, kolconDyadicTime_double, edist_comm] using hh

/-- The printed telescoping-chain bound implies a genuine Cauchy sequence. -/
theorem kolconFloorChain_cauchy {E : Type*} [PseudoEMetricSpace E]
    (f : ℝ≥0 → E) (C q : ℝ≥0∞) (hC : C ≠ ∞) (hq : q < 1)
    (hEdge : ∀ n (i : Fin (2^n)),
      edist (f (kolconDyadicTime n (i.val+1))) (f (kolconDyadicTime n i.val)) ≤ C*q^n)
    (t : unitInterval) : CauchySeq (fun n => f (kolconFloorTime n t)) := by
  apply cauchySeq_of_edist_le_geometric q (C*q) hq (ENNReal.mul_ne_top hC hq.ne_top)
  intro n
  convert kolconFloorChain_step f C q hEdge n t using 1
  rw [pow_succ]
  ring

/-- The actual dense-grid limit, chosen without a regularity premise. -/
def kolconFloorLimit {E : Type*} [PseudoEMetricSpace E] [Nonempty E]
    (f : ℝ≥0 → E) (t : unitInterval) : E := limUnder atTop (fun n => f (kolconFloorTime n t))

theorem kolconFloorLimit_tendsto {E : Type*} [EMetricSpace E] [CompleteSpace E] [Nonempty E]
    (f : ℝ≥0 → E) (C q : ℝ≥0∞) (hC : C ≠ ∞) (hq : q < 1)
    (hEdge : ∀ n (i : Fin (2^n)),
      edist (f (kolconDyadicTime n (i.val+1))) (f (kolconDyadicTime n i.val)) ≤ C*q^n)
    (t : unitInterval) :
    Tendsto (fun n => f (kolconFloorTime n t)) atTop (𝓝 (kolconFloorLimit f t)) :=
  (kolconFloorChain_cauchy f C q hC hq hEdge t).tendsto_limUnder

theorem kolconFloorLimit_tail {E : Type*} [EMetricSpace E] [CompleteSpace E] [Nonempty E]
    (f : ℝ≥0 → E) (C q : ℝ≥0∞) (hC : C ≠ ∞) (hq : q < 1)
    (hEdge : ∀ n (i : Fin (2^n)),
      edist (f (kolconDyadicTime n (i.val+1))) (f (kolconDyadicTime n i.val)) ≤ C*q^n)
    (t : unitInterval) (n : ℕ) :
    edist (f (kolconFloorTime n t)) (kolconFloorLimit f t) ≤ (C*q)*q^n/(1-q) := by
  apply edist_le_of_edist_le_geometric_of_tendsto q (C*q) _ (kolconFloorLimit_tendsto f C q hC hq hEdge t) n
  intro m
  convert kolconFloorChain_step f C q hEdge m t using 1
  rw [pow_succ]
  ring

/-- Nearby arguments have equal or neighboring lower-grid approximations. -/
theorem kolconFloorChain_coarse {E : Type*} [PseudoEMetricSpace E]
    (f : ℝ≥0 → E) (C q : ℝ≥0∞)
    (hEdge : ∀ n (i : Fin (2^n)),
      edist (f (kolconDyadicTime n (i.val+1))) (f (kolconDyadicTime n i.val)) ≤ C*q^n)
    (n : ℕ) (s t : unitInterval) (hdist : dist s t ≤ 1/(2 : ℝ)^n) :
    edist (f (kolconFloorTime n s)) (f (kolconFloorTime n t)) ≤ C*q^n := by
  wlog hst : s ≤ t generalizing s t
  · rw [edist_comm]
    exact this t s (by simpa only [dist_comm] using hdist) (le_of_not_ge hst)
  have hstR : (s : ℝ) ≤ (t : ℝ) := hst
  have hp : 0 < (2 : ℝ)^n := by positivity
  have hd : (t : ℝ)-(s : ℝ) ≤ 1/(2 : ℝ)^n := by
    have hh : |(t : ℝ)-(s : ℝ)| ≤ 1/(2 : ℝ)^n := by
      simpa only [Subtype.dist_eq, Real.dist_eq, abs_sub_comm] using hdist
    exact (le_abs_self _).trans hh
  have hd' : ((t : ℝ)-(s : ℝ))*(2 : ℝ)^n ≤ 1 := (le_div_iff₀ hp).mp hd
  have hs1 : (s : ℝ)*2^n < (kolconFloorIndex n s : ℝ)+1 := Nat.lt_floor_add_one _
  have ht0 : (kolconFloorIndex n t : ℝ) ≤ (t : ℝ)*2^n :=
    Nat.floor_le (mul_nonneg t.2.1 hp.le)
  have hhighR : (kolconFloorIndex n t : ℝ) < (kolconFloorIndex n s : ℝ)+2 := by nlinarith
  have hhigh : kolconFloorIndex n t < kolconFloorIndex n s+2 := by exact_mod_cast hhighR
  have hlow : kolconFloorIndex n s ≤ kolconFloorIndex n t :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right hstR hp.le)
  have hor : kolconFloorIndex n t = kolconFloorIndex n s ∨
      kolconFloorIndex n t = kolconFloorIndex n s+1 := by omega
  rcases hor with he | he
  · simp only [kolconFloorTime, he, edist_self]
    exact zero_le
  · have hi : kolconFloorIndex n s < 2^n := by
      have hh := kolconFloorIndex_le n t
      omega
    have hh := hEdge n ⟨kolconFloorIndex n s, hi⟩
    simpa only [kolconFloorTime, he, edist_comm] using hh

/-- The two tails plus the single coarse edge give the dyadic modulus of the
constructed limit at arbitrary arguments, without assuming its continuity. -/
theorem kolconFloorLimit_modulus {E : Type*} [EMetricSpace E] [CompleteSpace E] [Nonempty E]
    (f : ℝ≥0 → E) (C q : ℝ≥0∞) (hC : C ≠ ∞) (hq : q < 1)
    (hEdge : ∀ n (i : Fin (2^n)),
      edist (f (kolconDyadicTime n (i.val+1))) (f (kolconDyadicTime n i.val)) ≤ C*q^n)
    (n : ℕ) (s t : unitInterval) (hdist : dist s t ≤ 1/(2 : ℝ)^n) :
    edist (kolconFloorLimit f s) (kolconFloorLimit f t) ≤
      (C*q/(1-q)+C+C*q/(1-q))*q^n := by
  have hs := kolconFloorLimit_tail f C q hC hq hEdge s n
  have ht := kolconFloorLimit_tail f C q hC hq hEdge t n
  have hm := kolconFloorChain_coarse f C q hEdge n s t hdist
  calc
    edist (kolconFloorLimit f s) (kolconFloorLimit f t) ≤
        edist (kolconFloorLimit f s) (f (kolconFloorTime n s)) +
        edist (f (kolconFloorTime n s)) (f (kolconFloorTime n t)) +
        edist (f (kolconFloorTime n t)) (kolconFloorLimit f t) :=
      edist_triangle4 _ _ _ _
    _ ≤ (C*q)*q^n/(1-q)+C*q^n+(C*q)*q^n/(1-q) := by
      rw [edist_comm (kolconFloorLimit f s)]
      gcongr
    _ = _ := by simp only [div_eq_mul_inv]; ring

/-- Continuity of the constructed limit follows from its proved dyadic modulus. -/
theorem kolconFloorLimit_continuous {E : Type*} [EMetricSpace E] [CompleteSpace E] [Nonempty E]
    (f : ℝ≥0 → E) (C q : ℝ≥0∞) (hC : C ≠ ∞) (hq : q < 1)
    (hEdge : ∀ n (i : Fin (2^n)),
      edist (f (kolconDyadicTime n (i.val+1))) (f (kolconDyadicTime n i.val)) ≤ C*q^n) :
    Continuous (kolconFloorLimit f) := by
  let K := C*q/(1-q)+C+C*q/(1-q)
  have hK : K ≠ ∞ := by
    dsimp [K]
    finiteness [(tsub_pos_iff_lt.mpr hq).ne']
  have ht : Tendsto (fun n : ℕ => K*q^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq) (Or.inr hK)
  rw [EMetric.continuous_iff]
  intro t ε hε
  have hev : ∀ᶠ n in atTop, K*q^n < ε := ht (Iio_mem_nhds hε)
  obtain ⟨n, hn⟩ := hev.exists
  refine ⟨ENNReal.ofReal (1/(2 : ℝ)^n), by positivity, fun s hs => ?_⟩
  rw [edist_dist] at hs
  have hd : dist s t < 1/(2 : ℝ)^n := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hs
  exact (kolconFloorLimit_modulus f C q hC hq hEdge n s t hd.le).trans_lt hn

end ProSto.Brownian
