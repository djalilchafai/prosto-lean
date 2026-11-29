import Mathlib

/-!
# Deterministic consequence of the insurance critical LIL

Source: examen-prosto-2025-2026.tex:136–137. These analysis lemmas explain
why a genuine nondegenerate iid LIL implies excursions above every initial
capital. They do not establish the iid LIL or the source critical-ruin clause.
No probabilistic source endpoint assumes a LIL or oscillation contract here.
-/
open Filter Set
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Poisson

def insuranceRuinDriftLILScale (variance : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (2*variance*(n:ℝ)*Real.log (Real.log (n:ℝ)))

/-- For the actual positive increment variance, the printed LIL scale grows
without bound. Totalized logarithms/square roots at finite indices do not
alter this limit. -/
theorem insuranceRuinDrift_lil_scale_atTop (v : ℝ) (hv : 0 < v) :
    Tendsto (insuranceRuinDriftLILScale v) atTop atTop := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => Real.log (Real.log (n:ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hn)
  have he : ∀ᶠ (n : ℕ) in atTop, 1 ≤ Real.log (Real.log (n:ℝ)) :=
    hl.eventually (eventually_ge_atTop 1)
  have hp : Tendsto (fun n : ℕ => (n:ℝ)*Real.log (Real.log (n:ℝ))) atTop atTop := by
    apply tendsto_atTop_mono' _ ?_ hn
    filter_upwards [he] with n hn
    exact le_mul_of_one_le_right (Nat.cast_nonneg n) hn
  have hc : Tendsto (fun n : ℕ => 2*v*(n:ℝ)*Real.log (Real.log (n:ℝ))) atTop atTop := by
    simpa only [Function.comp_def,mul_assoc] using hp.const_mul_atTop (by positivity : 0 < 2*v)
  unfold insuranceRuinDriftLILScale
  exact Real.tendsto_sqrt_atTop.comp hc

/-- A normalized positive limsup with a diverging scale gives genuine
unboundedness of the original real sums, not of a totalized real supremum. -/
theorem insuranceRuinDrift_unbounded_of_limsup (S scale : ℕ → ℝ)
    (hg : Tendsto scale atTop atTop)
    (h : limsup (fun n => ((S n/scale n:ℝ):EReal)) atTop = 1) :
    ∀ capital : ℝ, ∃ n : ℕ, capital < S n := by
  have hnot : ¬ BddAbove (range S) := by
    rintro ⟨C,hC⟩
    have hv := hg.const_div_atTop C
    have he : ∀ᶠ n in atTop, C/scale n < (1:ℝ)/2 :=
      hv.eventually (Iio_mem_nhds (by norm_num))
    have hp : ∀ᶠ n in atTop, 0 < scale n := hg.eventually (eventually_gt_atTop 0)
    have hb : ∀ᶠ n in atTop, ((S n/scale n:ℝ):EReal) ≤ (((1:ℝ)/2:ℝ):EReal) := by
      filter_upwards [he,hp] with n he hp
      have hh := div_le_div_of_nonneg_right (hC (mem_range_self n)) hp.le
      exact_mod_cast (hh.trans_lt he).le
    have hh := Filter.limsup_le_limsup hb
    rw [h,Filter.limsup_const] at hh
    have hbad : (1:ℝ) ≤ (1:ℝ)/2 := by exact_mod_cast hh
    linarith
  intro capital
  by_contra! hle
  exact hnot ⟨capital,by rintro _ ⟨n,rfl⟩; exact hle n⟩

/-- The exact deterministic bridge to use after a genuine iid LIL theorem.
It is explicitly a conditional analysis lemma, not source critical closure. -/
theorem insuranceRuinDrift_walk_unbounded_from_LIL (S : ℕ → ℝ) (v : ℝ) (hv : 0 < v)
    (h : limsup (fun n => ((S n/insuranceRuinDriftLILScale v n:ℝ):EReal)) atTop = 1) :
    ∀ capital : ℝ, ∃ n : ℕ, capital < S n :=
  insuranceRuinDrift_unbounded_of_limsup S _ (insuranceRuinDrift_lil_scale_atTop v hv) h

end ProSto.Poisson
