import ProSto.Brownian.KolmogorovUnitModification

/-! Quantitative chaining from fine dyadic levels only, evaluated on the
actual continuous path. No chosen modification or supplied modulus is used.
This form keeps the coarse-level values out of the tightness estimate. -/
open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal
noncomputable section
namespace ProSto.Brownian

theorem donsker_fine_grid_step (f : ℝ≥0 → ℝ) (q : ℝ≥0∞) (J m : ℕ) (hm : J ≤ m)
    (hEdge : ∀ l ≥ J, ∀ i : Fin (2^l),
      edist (f (kolconDyadicTime l (i.val+1))) (f (kolconDyadicTime l i.val)) ≤ q^l)
    (t : unitInterval) :
    edist (f (kolconFloorTime m t)) (f (kolconFloorTime (m+1) t)) ≤ q^(m+1) := by
  rcases kolconFloorIndex_refine m t with he | he
  · simp only [kolconFloorTime, he, kolconDyadicTime_double, edist_self]
    exact zero_le
  · have hk := kolconFloorIndex_le (m+1) t
    rw [he, pow_succ] at hk
    have hi : 2*kolconFloorIndex m t < 2^(m+1) := by rw [pow_succ]; omega
    have hh := hEdge (m+1) (by omega) ⟨2*kolconFloorIndex m t, hi⟩
    simpa only [kolconFloorTime, he, kolconDyadicTime_double, edist_comm] using hh

theorem donsker_fine_grid_tail (f : ℝ≥0 → ℝ) (hf : Continuous f) (q : ℝ≥0∞) (J : ℕ)
    (hEdge : ∀ l ≥ J, ∀ i : Fin (2^l),
      edist (f (kolconDyadicTime l (i.val+1))) (f (kolconDyadicTime l i.val)) ≤ q^l)
    (t : unitInterval) :
    edist (f (kolconFloorTime J t)) (f (kolconUnitTime t)) ≤ q^(J+1)/(1-q) := by
  have hshift : Tendsto (fun m : ℕ => J+m) atTop atTop := by
    simpa only [Nat.add_comm] using tendsto_add_atTop_nat J
  have ht := (hf.continuousAt.tendsto.comp (kolconFloorTime_tendsto t)).comp hshift
  have hstep (m : ℕ) :
      edist (f (kolconFloorTime (J+m) t)) (f (kolconFloorTime (J+(m+1)) t)) ≤ q^(J+1)*q^m := by
    have hh := donsker_fine_grid_step f q J (J+m) (by omega) hEdge t
    have he : q^(J+1)*q^m = q^(J+m+1) := by
      rw [← pow_add]
      congr 1
      omega
    rw [he]
    simpa only [Nat.add_assoc] using hh
  have hh := edist_le_of_edist_le_geometric_of_tendsto q (q^(J+1)) hstep ht 0
  simpa only [Nat.add_zero, pow_zero, mul_one, Function.comp_def] using hh

theorem donsker_grid_coarse_at (f : ℝ≥0 → ℝ) (q : ℝ≥0∞) (n : ℕ)
    (hEdge : ∀ i : Fin (2^n),
      edist (f (kolconDyadicTime n (i.val+1))) (f (kolconDyadicTime n i.val)) ≤ q^n)
    (s t : unitInterval) (hdist : dist s t ≤ 1/(2 : ℝ)^n) :
    edist (f (kolconFloorTime n s)) (f (kolconFloorTime n t)) ≤ q^n := by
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
  have ht0 : (kolconFloorIndex n t : ℝ) ≤ (t : ℝ)*2^n := Nat.floor_le (mul_nonneg t.2.1 hp.le)
  have hhighR : (kolconFloorIndex n t : ℝ) < (kolconFloorIndex n s : ℝ)+2 := by nlinarith
  have hhigh : kolconFloorIndex n t < kolconFloorIndex n s+2 := by exact_mod_cast hhighR
  have hlow : kolconFloorIndex n s ≤ kolconFloorIndex n t :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right hstR hp.le)
  have hor : kolconFloorIndex n t = kolconFloorIndex n s ∨
      kolconFloorIndex n t = kolconFloorIndex n s+1 := by omega
  rcases hor with he | he
  · simp only [kolconFloorTime, he, edist_self]
    exact zero_le
  · have hi : kolconFloorIndex n s < 2^n := by have hh := kolconFloorIndex_le n t; omega
    have hh := hEdge ⟨kolconFloorIndex n s, hi⟩
    simpa only [kolconFloorTime, he, edist_comm] using hh

theorem donsker_fine_dyadic_modulus (f : ℝ≥0 → ℝ) (hf : Continuous f) (q : ℝ≥0∞) (J : ℕ)
    (hEdge : ∀ l ≥ J, ∀ i : Fin (2^l),
      edist (f (kolconDyadicTime l (i.val+1))) (f (kolconDyadicTime l i.val)) ≤ q^l)
    (s t : unitInterval) (hdist : dist s t ≤ 1/(2 : ℝ)^J) :
    edist (f (kolconUnitTime s)) (f (kolconUnitTime t)) ≤
      (q/(1-q)+1+q/(1-q))*q^J := by
  have hs := donsker_fine_grid_tail f hf q J hEdge s
  have ht := donsker_fine_grid_tail f hf q J hEdge t
  have hc := donsker_grid_coarse_at f q J (hEdge J le_rfl) s t hdist
  calc
    _ ≤ edist (f (kolconUnitTime s)) (f (kolconFloorTime J s)) +
        edist (f (kolconFloorTime J s)) (f (kolconFloorTime J t)) +
        edist (f (kolconFloorTime J t)) (f (kolconUnitTime t)) := edist_triangle4 _ _ _ _
    _ ≤ q^(J+1)/(1-q) + q^J + q^(J+1)/(1-q) := by
      rw [edist_comm (f (kolconUnitTime s))]
      gcongr
    _ = _ := by rw [pow_succ]; simp only [div_eq_mul_inv]; ring

end ProSto.Brownian
