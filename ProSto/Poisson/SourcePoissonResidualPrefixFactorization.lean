import ProSto.Poisson.SourcePoissonCanonicalClock

/-! Source `pps-markov-faible`: integrating memorylessness over the actual
random completed prefix, for every measurable event of the entire natural
past and every finite residual-wait block. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace ProSto.Poisson

/-- The actual count event is the completed-prefix/survival event of the proof. -/
theorem sourcePoisson_count_prefix_survival (s : ℝ≥0) (w : ℕ → ℝ)
    (hp : ∀ i, 0 < w i) (hu : ∀ x : ℝ, ∃ n, x < sourcePoissonArrival w n) (m : ℕ) :
    sourcePoissonCount w s = m ↔
      ppsFixedPrefixTime (fun i : Fin m => w i.val) ≤ s ∧
        w m ∈ Ioi (s - ppsFixedPrefixTime (fun i : Fin m => w i.val)) := by
  rw [sourcePoissonCount_eq_iff_bracket w s s.prop hp hu m]
  have ht : ppsFixedPrefixTime (fun i : Fin m => w i.val) = sourcePoissonArrival w m :=
    Fin.sum_univ_eq_sum_range w m
  rw [ht, sourcePoissonArrival_succ]
  simp only [mem_Ioi]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- Fixed-count factorization, derived for actual full natural-past events. -/
theorem sourcePoisson_count_residual_prefix_factorization
    (rate : ℝ) (hr : 0 < rate) (s : ℝ≥0) (m n : ℕ)
    (B : Set ({u : ℝ≥0 // u ≤ s} → ℕ)) (hB : MeasurableSet B)
    (D : Set (Fin (n+1) → ℝ)) (hD : MeasurableSet D) :
    sourcePoissonWaitLaw rate
      {w | sourcePoissonCount w s = m ∧ sourcePoissonPast s w ∈ B ∧
        (fun j : Fin (n+1) => sourcePoissonResidualAt s w j.val) ∈ D} =
      sourcePoissonWaitLaw rate
        {w | sourcePoissonCount w s = m ∧ sourcePoissonPast s w ∈ B} *
        (Measure.pi (fun _ : Fin (n+1) => expMeasure rate)) D := by
  let A : Set (Fin m → ℝ) := sourcePoissonPrefixPast s ⁻¹' B
  have hA : MeasurableSet A := hB.preimage (measurable_sourcePoissonPrefixPast s m)
  have hfactor := pps_infinite_randomPrefix_borel_factorization rate s hr A hA D hD
  have hnum : {w : ℕ → ℝ | sourcePoissonCount w s = m ∧ sourcePoissonPast s w ∈ B ∧
      (fun j : Fin (n+1) => sourcePoissonResidualAt s w j.val) ∈ D} =ᵐ[sourcePoissonWaitLaw rate]
      {w | (fun i : Fin m => w i.val) ∈ A ∧
        ppsFixedPrefixTime (fun i : Fin m => w i.val) ≤ s ∧
        w m ∈ Ioi (s - ppsFixedPrefixTime (fun i : Fin m => w i.val)) ∧
        ppsShiftResidualVector (n := n)
          (s - ppsFixedPrefixTime (fun i : Fin m => w i.val))
          (fun j : Fin (n+1) => w (m+j.val)) ∈ D} := by
    filter_upwards [sourcePoissonWaitLaw_good_ae rate hr] with w hw
    apply propext
    constructor
    · rintro ⟨hm, hb, hd⟩
      have hsurv := (sourcePoisson_count_prefix_survival s w hw.1 hw.2 m).mp hm
      have hpast := sourcePoissonPast_eq_prefix s w hw.1 hw.2 m hm
      have hres := sourcePoissonResidualAt_prefix s w m n hm
      exact ⟨by simpa only [A, mem_preimage, ← hpast] using hb,
        hsurv.1, hsurv.2, by simpa only [← hres] using hd⟩
    · rintro ⟨ha, ht, hs, hd⟩
      have hm := (sourcePoisson_count_prefix_survival s w hw.1 hw.2 m).mpr ⟨ht, hs⟩
      have hpast := sourcePoissonPast_eq_prefix s w hw.1 hw.2 m hm
      have hres := sourcePoissonResidualAt_prefix s w m n hm
      exact ⟨hm, by simpa only [A, mem_preimage, ← hpast] using ha,
        by simpa only [hres] using hd⟩
  have hden : {w : ℕ → ℝ | sourcePoissonCount w s = m ∧ sourcePoissonPast s w ∈ B} =ᵐ[sourcePoissonWaitLaw rate]
      {w | (fun i : Fin m => w i.val) ∈ A ∧
        ppsFixedPrefixTime (fun i : Fin m => w i.val) ≤ s ∧
        w m ∈ Ioi (s - ppsFixedPrefixTime (fun i : Fin m => w i.val))} := by
    filter_upwards [sourcePoissonWaitLaw_good_ae rate hr] with w hw
    apply propext
    constructor
    · rintro ⟨hm, hb⟩
      have ht := (sourcePoisson_count_prefix_survival s w hw.1 hw.2 m).mp hm
      exact ⟨by simpa only [A, mem_preimage, ← sourcePoissonPast_eq_prefix s w hw.1 hw.2 m hm] using hb,
        ht.1, ht.2⟩
    · rintro ⟨ha, ht, hs⟩
      have hm := (sourcePoisson_count_prefix_survival s w hw.1 hw.2 m).mpr ⟨ht, hs⟩
      exact ⟨hm, by simpa only [A, mem_preimage, ← sourcePoissonPast_eq_prefix s w hw.1 hw.2 m hm] using ha⟩
  rw [measure_congr hnum, measure_congr hden]
  exact hfactor

/-- Countably splitting an event by an actual measurable count variable. -/
theorem sourcePoisson_measure_split_count
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (K : Ω → ℕ) (hK : Measurable K) (A : Set Ω) (hA : MeasurableSet A) :
    P A = ∑' m, P {ω | K ω = m ∧ ω ∈ A} := by
  let S : ℕ → Set Ω := fun m => {ω | K ω = m ∧ ω ∈ A}
  have hu : (⋃ m, S m) = A := by ext ω; simp [S]
  have hd : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro ω ⟨hi, _⟩ ⟨hj, _⟩
    exact hij (hi.symm.trans hj)
  have hm (m : ℕ) : MeasurableSet (S m) :=
    ((measurableSet_singleton m).preimage hK).inter hA
  calc
    P A = P (⋃ m, S m) := congrArg P hu.symm
    _ = ∑' m, P (S m) := measure_iUnion hd hm

/-- After summing out the completed count, every residual finite block is
independent of the entire actual observed past and has its original iid law. -/
theorem sourcePoisson_residual_prefix_factorization
    (rate : ℝ) (hr : 0 < rate) (s : ℝ≥0) (n : ℕ)
    (B : Set ({u : ℝ≥0 // u ≤ s} → ℕ)) (hB : MeasurableSet B)
    (D : Set (Fin (n+1) → ℝ)) (hD : MeasurableSet D) :
    sourcePoissonWaitLaw rate
      {w | sourcePoissonPast s w ∈ B ∧
        (fun j : Fin (n+1) => sourcePoissonResidualAt s w j.val) ∈ D} =
      sourcePoissonWaitLaw rate {w | sourcePoissonPast s w ∈ B} *
        (Measure.pi (fun _ : Fin (n+1) => expMeasure rate)) D := by
  have hpre : Measurable (fun w => fun j : Fin (n+1) => sourcePoissonResidualAt s w j.val) :=
    measurable_pi_iff.mpr (fun _ => (measurable_sourcePoissonResidualAt s).eval)
  have hA := (hB.preimage (measurable_sourcePoissonPast s)).inter (hD.preimage hpre)
  rw [sourcePoisson_measure_split_count (sourcePoissonWaitLaw rate)
    (fun w => sourcePoissonCount w s) (measurable_sourcePoissonCount s)
    {w | sourcePoissonPast s w ∈ B ∧
      (fun j : Fin (n+1) => sourcePoissonResidualAt s w j.val) ∈ D} hA]
  simp only [Set.mem_ofPred_eq]
  simp_rw [sourcePoisson_count_residual_prefix_factorization rate hr s _ n B hB D hD]
  have hsplit := sourcePoisson_measure_split_count (sourcePoissonWaitLaw rate)
      (fun w => sourcePoissonCount w s) (measurable_sourcePoissonCount s)
      {w | sourcePoissonPast s w ∈ B} (hB.preimage (measurable_sourcePoissonPast s))
  simp only [Set.mem_ofPred_eq] at hsplit
  rw [ENNReal.tsum_mul_right, ← hsplit]

end ProSto.Poisson
