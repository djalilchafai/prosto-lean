import ProSto.Poisson.PoissonStereographicGeometry
import ProSto.Poisson.SourcePoissonFinitePast
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Set.Nat

/-! Counts of the actual images of the original arrival times in circle
arcs. `ncard` totalizes an infinite set to zero; the source iid model will
supply almost-sure positivity/nonexplosion and hence finiteness. -/
open Set
noncomputable section
namespace ProSto.Poisson

def poissonStereographicArcHits (w : ℕ → ℝ) (s t : ℝ) : Set ℕ :=
  {k | poissonStereographicAngle s < poissonStereographicAngle (sourcePoissonArrival w (k+1)) ∧
    poissonStereographicAngle (sourcePoissonArrival w (k+1)) ≤ poissonStereographicAngle t}

def poissonStereographicArcCount (w : ℕ → ℝ) (s t : ℝ) : ℕ :=
  (poissonStereographicArcHits w s t).ncard

theorem poissonStereographic_arrival_le_count (w : ℕ → ℝ)
    (hp : ∀ i, 0 < w i) (hu : ∀ x : ℝ, ∃ n, x < sourcePoissonArrival w n)
    (t : ℝ) (ht : 0 ≤ t) (k : ℕ) :
    sourcePoissonArrival w (k+1) ≤ t ↔ k < sourcePoissonCount w t := by
  have hb := (sourcePoissonCount_eq_iff_bracket w t ht hp hu _).mp rfl
  have hm := sourcePoissonArrival_strictMono w hp
  constructor
  · intro hk
    by_contra hn
    have hi : sourcePoissonCount w t+1 ≤ k+1 := by omega
    have hh := hm.monotone hi
    linarith [hb.2]
  · intro hk
    have hi : k+1 ≤ sourcePoissonCount w t := by omega
    exact (hm.monotone hi).trans hb.1

theorem poissonStereographicArcHits_eq (w : ℕ → ℝ)
    (hp : ∀ i, 0 < w i) (hu : ∀ x : ℝ, ∃ n, x < sourcePoissonArrival w n)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    poissonStereographicArcHits w s t = Ico (sourcePoissonCount w s) (sourcePoissonCount w t) := by
  ext k
  change (poissonStereographicAngle s < poissonStereographicAngle (sourcePoissonArrival w (k+1)) ∧
    poissonStereographicAngle (sourcePoissonArrival w (k+1)) ≤ poissonStereographicAngle t) ↔ _
  rw [poissonStereographicAngle_strictMono.lt_iff_lt,
    poissonStereographicAngle_strictMono.le_iff_le]
  have hs' := poissonStereographic_arrival_le_count w hp hu s hs k
  have ht' := poissonStereographic_arrival_le_count w hp hu t (hs.trans hst) k
  simp only [Set.mem_Ico]
  constructor
  · rintro ⟨hsk,hkt⟩
    exact ⟨by by_contra hh; exact (not_lt_of_ge ((hs').mpr (by omega))) hsk,ht'.mp hkt⟩
  · rintro ⟨hsk,hkt⟩
    refine ⟨?_,ht'.mpr hkt⟩
    by_contra hh
    have hk := hs'.mp (le_of_not_gt hh)
    omega

theorem poissonStereographicArcHits_finite (w : ℕ → ℝ)
    (hp : ∀ i, 0 < w i) (hu : ∀ x : ℝ, ∃ n, x < sourcePoissonArrival w n)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    (poissonStereographicArcHits w s t).Finite := by
  rw [poissonStereographicArcHits_eq w hp hu s t hs hst]
  exact Set.finite_Ico _ _

theorem poissonStereographicArcCount_eq (w : ℕ → ℝ)
    (hp : ∀ i, 0 < w i) (hu : ∀ x : ℝ, ∃ n, x < sourcePoissonArrival w n)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    poissonStereographicArcCount w s t = sourcePoissonCount w t-sourcePoissonCount w s := by
  rw [poissonStereographicArcCount,poissonStereographicArcHits_eq w hp hu s t hs hst,
    Set.ncard_Ico_nat]

end ProSto.Poisson
