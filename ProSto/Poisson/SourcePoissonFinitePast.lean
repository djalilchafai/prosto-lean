import ProSto.Poisson.SourcePoissonResidualPath

/-! Source `pps-markov-faible`: on {N_s=m}, the entire observed path depends
only on the first m completed waits. This derives the finite-prefix history
representation used when integrating the memoryless residual law. -/
open MeasureTheory Set
open scoped NNReal
noncomputable section
namespace ProSto.Poisson

/-- Arrival sum formed from a finite completed waiting prefix. -/
def sourcePoissonFiniteArrival {m : ℕ} (pre : Fin m → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, if hi : i < m then pre ⟨i, hi⟩ else 0

/-- The finite-prefix count, determined by completed arrivals only. -/
def sourcePoissonPrefixCount {m : ℕ} (pre : Fin m → ℝ) (t : ℝ) : ℕ := by
  classical
  exact Nat.findGreatest (fun k => sourcePoissonFiniteArrival pre k ≤ t) m

theorem measurable_sourcePoissonFiniteArrival (m k : ℕ) :
    Measurable (fun pre : Fin m → ℝ => sourcePoissonFiniteArrival pre k) := by
  unfold sourcePoissonFiniteArrival
  apply Finset.measurable_sum
  intro i _
  split_ifs with hi
  · exact measurable_pi_apply _
  · exact measurable_const

theorem measurable_sourcePoissonPrefixCount (m : ℕ) (t : ℝ) :
    Measurable (fun pre : Fin m → ℝ => sourcePoissonPrefixCount pre t) := by
  classical
  unfold sourcePoissonPrefixCount
  exact measurable_findGreatest (fun k _ =>
    measurableSet_le (measurable_sourcePoissonFiniteArrival m k) measurable_const)

theorem sourcePoissonFiniteArrival_prefix (w : ℕ → ℝ) (m k : ℕ) (hk : k ≤ m) :
    sourcePoissonFiniteArrival (fun i : Fin m => w i.val) k = sourcePoissonArrival w k := by
  unfold sourcePoissonFiniteArrival sourcePoissonArrival
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Finset.mem_range] at hi
  simp [show i < m by omega]

theorem sourcePoissonCount_mono (w : ℕ → ℝ) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t)
    (hp : ∀ i, 0 < w i) (hu : ∀ x : ℝ, ∃ n, x < sourcePoissonArrival w n) :
    sourcePoissonCount w s ≤ sourcePoissonCount w t := by
  have ha := (sourcePoissonCount_eq_iff_bracket w s hs hp hu _).mp rfl
  have hb := (sourcePoissonCount_eq_iff_bracket w t (hs.trans hst) hp hu _).mp rfl
  by_contra h
  have hm := (sourcePoissonArrival_strictMono w hp).monotone
    (show sourcePoissonCount w t + 1 ≤ sourcePoissonCount w s by omega)
  linarith

/-- The exact source finite-prefix past identity on a count event. -/
theorem sourcePoissonPrefixCount_eq (w : ℕ → ℝ) (s u : ℝ) (hu0 : 0 ≤ u) (hus : u ≤ s)
    (hp : ∀ i, 0 < w i) (hb : ∀ x : ℝ, ∃ n, x < sourcePoissonArrival w n)
    (m : ℕ) (hm : sourcePoissonCount w s = m) :
    sourcePoissonPrefixCount (fun i : Fin m => w i.val) u = sourcePoissonCount w u := by
  classical
  have hle : sourcePoissonCount w u ≤ m := hm ▸ sourcePoissonCount_mono w u s hu0 hus hp hb
  have hbr := (sourcePoissonCount_eq_iff_bracket w u hu0 hp hb _).mp rfl
  unfold sourcePoissonPrefixCount
  apply Nat.findGreatest_eq_iff.mpr
  refine ⟨hle, fun _ => ?_, ?_⟩
  · rw [sourcePoissonFiniteArrival_prefix w m _ hle]
    exact hbr.1
  · intro k hk hkm hsum
    rw [sourcePoissonFiniteArrival_prefix w m k hkm] at hsum
    have hmono := (sourcePoissonArrival_strictMono w hp).monotone
      (show sourcePoissonCount w u + 1 ≤ k by omega)
    linarith

/-- The actual full natural past, rather than a finite grid supplied as input. -/
def sourcePoissonPast (s : ℝ≥0) (w : ℕ → ℝ) : {u : ℝ≥0 // u ≤ s} → ℕ :=
  fun u => sourcePoissonCount w u.val

/-- Its finite-prefix representation, measurable for every past-path event. -/
def sourcePoissonPrefixPast (s : ℝ≥0) {m : ℕ} (pre : Fin m → ℝ) :
    {u : ℝ≥0 // u ≤ s} → ℕ := fun u => sourcePoissonPrefixCount pre u.val

theorem measurable_sourcePoissonPast (s : ℝ≥0) : Measurable (sourcePoissonPast s) :=
  measurable_pi_iff.mpr (fun _ => measurable_sourcePoissonCount _)

theorem measurable_sourcePoissonPrefixPast (s : ℝ≥0) (m : ℕ) :
    Measurable (sourcePoissonPrefixPast s (m := m)) :=
  measurable_pi_iff.mpr (fun _ => measurable_sourcePoissonPrefixCount _ _)

theorem sourcePoissonPast_eq_prefix (s : ℝ≥0) (w : ℕ → ℝ)
    (hp : ∀ i, 0 < w i) (hb : ∀ x : ℝ, ∃ n, x < sourcePoissonArrival w n)
    (m : ℕ) (hm : sourcePoissonCount w s = m) :
    sourcePoissonPast s w = sourcePoissonPrefixPast s (fun i : Fin m => w i.val) := by
  funext u
  exact (sourcePoissonPrefixCount_eq w s u.val u.val.prop u.prop hp hb m hm).symm

end ProSto.Poisson
