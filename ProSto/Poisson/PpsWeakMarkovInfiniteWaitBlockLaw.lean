import ProSto.Poisson.PpsWeakMarkovRandomPrefixBorelLaw
import Mathlib.Probability.Independence.InfinitePi

/-!
# Prefix and finite tail blocks of an infinite iid exponential sequence

Source: `ch-poisson.tex`, proof of `pps-markov-faible`, lines 554–571. This
module puts the already established arbitrary-event residual-vector
factorization on the canonical infinite product space of iid exponential
interarrival times. The first `m` coordinates are the observed prefix; the
next `n+1` coordinates form a finite cylinder of the future sequence.

Consequently every measurable event of this finite future-wait block is
independent of every measurable prefix event, under the count event, in this
infinite iid waiting-time model. This module does not yet construct or
identify a general PPS path law, nor prove measurability of the full counting
process restriction from all its wait coordinates.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ProSto.Poisson

private def ppsPrefixTailIndex (m n : ℕ) : Fin m ⊕ Fin (n + 1) → ℕ := by
  intro i
  exact Sum.elim (fun j => j.val) (fun j => m + j.val) i

private theorem ppsPrefixTailIndex_injective (m n : ℕ) :
    Function.Injective (ppsPrefixTailIndex (m := m) (n := n)) := by
  intro a b h
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      change i.val = j.val at h
      exact congrArg Sum.inl (Fin.ext h)
    | inr j =>
      have hi := i.isLt
      simp [ppsPrefixTailIndex] at h
      omega
  | inr i =>
    cases b with
    | inl j =>
      have hj := j.isLt
      simp [ppsPrefixTailIndex] at h
      omega
    | inr j =>
      have hv : i.val = j.val := by
        simp [ppsPrefixTailIndex] at h
        omega
      exact congrArg Sum.inr (Fin.ext hv)

/-- The first `m` coordinates and the next `n+1` coordinates of a canonical
infinite iid exponential sequence have the corresponding product law. This is
the exact finite-cylinder marginal supplied by the countable product. -/
theorem pps_infinite_wait_prefix_tail_block_law
    (rate : ℝ) (hrate : 0 < rate) (m n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.expMeasure rate)).map
      (fun ω : ℕ → ℝ =>
        (fun i : Fin m => ω i.val, fun j : Fin (n + 1) => ω (m + j.val))) =
      (Measure.pi (fun _ : Fin m => ProbabilityTheory.expMeasure rate)).prod
        (Measure.pi (fun _ : Fin (n + 1) => ProbabilityTheory.expMeasure rate)) := by
  letI : IsProbabilityMeasure (ProbabilityTheory.expMeasure rate) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hrate
  let μsum : (i : Fin m ⊕ Fin (n + 1)) → Measure ℝ := fun _ =>
    ProbabilityTheory.expMeasure rate
  have hindex :
      (Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.expMeasure rate)).map
        (fun (ω : ℕ → ℝ) (i : Fin m ⊕ Fin (n + 1)) =>
          ω (ppsPrefixTailIndex (m := m) (n := n) i)) = Measure.pi μsum := by
    calc
      _ = Measure.infinitePi (fun _ : Fin m ⊕ Fin (n + 1) =>
          ProbabilityTheory.expMeasure rate) :=
        Measure.map_infinitePi_infinitePi_of_inj
          (P := fun _ : ℕ => ProbabilityTheory.expMeasure rate)
          (f := ppsPrefixTailIndex (m := m) (n := n))
          (ppsPrefixTailIndex_injective m n)
      _ = Measure.pi μsum := Measure.infinitePi_eq_pi _
  let takeIndex : (ℕ → ℝ) → (i : Fin m ⊕ Fin (n + 1)) → ℝ :=
    fun ω i => ω (ppsPrefixTailIndex (m := m) (n := n) i)
  have htake : Measurable takeIndex := by
    apply measurable_pi_iff.mpr
    intro i
    exact measurable_pi_apply _
  let splitBlocks : ((i : Fin m ⊕ Fin (n + 1)) → ℝ) →
      (Fin m → ℝ) × (Fin (n + 1) → ℝ) :=
    MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin (n + 1) => ℝ)
  have hsplit := (measurePreserving_sumPiEquivProdPi μsum).comp
    (MeasurePreserving.mk htake hindex)
  have hfunctions : splitBlocks ∘ takeIndex =
      fun ω : ℕ → ℝ =>
        (fun i : Fin m => ω i.val, fun j : Fin (n + 1) => ω (m + j.val)) := by
    funext ω
    ext i <;> simp [splitBlocks, takeIndex, MeasurableEquiv.coe_sumPiEquivProdPi,
      ppsPrefixTailIndex]
  rw [← hfunctions]
  simpa [splitBlocks, μsum, Function.comp_def] using hsplit.map_eq

/-- The random-prefix finite-vector factorization now holds on the actual
countable product space of an infinite iid exponential wait sequence. -/
theorem pps_infinite_randomPrefix_borel_factorization
    (rate s : ℝ) {m n : ℕ} (hrate : 0 < rate)
    (A : Set (Fin m → ℝ)) (hA : MeasurableSet A)
    (D : Set (Fin (n + 1) → ℝ)) (hD : MeasurableSet D) :
    (Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.expMeasure rate))
      {ω | (fun i : Fin m => ω i.val) ∈ A ∧
        ppsFixedPrefixTime (fun i : Fin m => ω i.val) ≤ s ∧
        ω m ∈ Ioi (s - ppsFixedPrefixTime (fun i : Fin m => ω i.val)) ∧
        ppsShiftResidualVector (n := n)
          (s - ppsFixedPrefixTime (fun i : Fin m => ω i.val))
          (fun j : Fin (n + 1) => ω (m + j.val)) ∈ D} =
    (Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.expMeasure rate))
      {ω | (fun i : Fin m => ω i.val) ∈ A ∧
        ppsFixedPrefixTime (fun i : Fin m => ω i.val) ≤ s ∧
        ω m ∈ Ioi (s - ppsFixedPrefixTime (fun i : Fin m => ω i.val))} *
    (Measure.pi (fun _ : Fin (n + 1) => ProbabilityTheory.expMeasure rate)) D := by
  let μInf : Measure (ℕ → ℝ) :=
    Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.expMeasure rate)
  let μpre : Measure (Fin m → ℝ) :=
    Measure.pi (fun _ : Fin m => ProbabilityTheory.expMeasure rate)
  let μfuture : Measure (Fin (n + 1) → ℝ) :=
    Measure.pi (fun _ : Fin (n + 1) => ProbabilityTheory.expMeasure rate)
  let block : (ℕ → ℝ) → (Fin m → ℝ) × (Fin (n + 1) → ℝ) :=
    fun ω => (fun i => ω i.val, fun j => ω (m + j.val))
  let S₁ : Set ((Fin m → ℝ) × (Fin (n + 1) → ℝ)) :=
    {z | z.1 ∈ A ∧ ppsRandomPrefixCountEvent s z ∧
      ppsShiftResidualVector (n := n)
        (s - ppsFixedPrefixTime z.1) z.2 ∈ D}
  let S₀ : Set ((Fin m → ℝ) × (Fin (n + 1) → ℝ)) :=
    {z | z.1 ∈ A ∧ ppsRandomPrefixCountEvent s z}
  letI : IsProbabilityMeasure (ProbabilityTheory.expMeasure rate) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hrate
  have hprefixBlock : Measurable (fun ω : ℕ → ℝ => fun i : Fin m => ω i.val) := by
    apply measurable_pi_iff.mpr
    intro i
    exact measurable_pi_apply _
  have hfutureBlock : Measurable
      (fun ω : ℕ → ℝ => fun j : Fin (n + 1) => ω (m + j.val)) := by
    apply measurable_pi_iff.mpr
    intro j
    exact measurable_pi_apply _
  have hblock : Measurable block := Measurable.prod hprefixBlock hfutureBlock
  have htime : Measurable
      (fun z : (Fin m → ℝ) × (Fin (n + 1) → ℝ) => ppsFixedPrefixTime z.1) := by
    unfold ppsFixedPrefixTime
    fun_prop
  have hfirst : Measurable
      (fun z : (Fin m → ℝ) × (Fin (n + 1) → ℝ) => z.2 0) := by
    fun_prop
  have hcount : MeasurableSet
      {z : (Fin m → ℝ) × (Fin (n + 1) → ℝ) |
        ppsRandomPrefixCountEvent s z} := by
    unfold ppsRandomPrefixCountEvent
    change MeasurableSet {z : (Fin m → ℝ) × (Fin (n + 1) → ℝ) |
      ppsFixedPrefixTime z.1 ≤ s ∧ s - ppsFixedPrefixTime z.1 < z.2 0}
    exact (measurableSet_le htime measurable_const).inter
      (measurableSet_lt (measurable_const.sub htime) hfirst)
  have hshift : Measurable
      (fun z : (Fin m → ℝ) × (Fin (n + 1) → ℝ) =>
        ppsShiftResidualVector (n := n)
          (s - ppsFixedPrefixTime z.1) z.2) := by
    apply measurable_pi_iff.mpr
    intro i
    by_cases hi : i = 0
    · subst i
      simp [ppsShiftResidualVector]
      fun_prop
    · simp [ppsShiftResidualVector, hi]
      fun_prop
  have hApre : MeasurableSet
      {z : (Fin m → ℝ) × (Fin (n + 1) → ℝ) | z.1 ∈ A} :=
    hA.preimage measurable_fst
  have hDpre : MeasurableSet
      {z : (Fin m → ℝ) × (Fin (n + 1) → ℝ) |
        ppsShiftResidualVector (n := n)
          (s - ppsFixedPrefixTime z.1) z.2 ∈ D} := hD.preimage hshift
  have hS₀ : MeasurableSet S₀ := by
    dsimp [S₀]
    exact hApre.inter hcount
  have hS₁ : MeasurableSet S₁ := by
    dsimp [S₁]
    exact hApre.inter (hcount.inter hDpre)
  have hjoint : μInf.map block = μpre.prod μfuture := by
    simpa [μInf, μpre, μfuture, block] using
      pps_infinite_wait_prefix_tail_block_law rate hrate m n
  have hnum : (Measure.map block μInf) S₁ = μInf (block ⁻¹' S₁) :=
    Measure.map_apply hblock hS₁
  have hden : (Measure.map block μInf) S₀ = μInf (block ⁻¹' S₀) :=
    Measure.map_apply hblock hS₀
  have hfinite := pps_randomPrefix_borel_factorization rate s hrate A hA D hD
  have hS1set :
      {ω : ℕ → ℝ | (fun i : Fin m => ω i.val) ∈ A ∧
        ppsFixedPrefixTime (fun i : Fin m => ω i.val) ≤ s ∧
        ω m ∈ Ioi (s - ppsFixedPrefixTime (fun i : Fin m => ω i.val)) ∧
        ppsShiftResidualVector (n := n)
          (s - ppsFixedPrefixTime (fun i : Fin m => ω i.val))
          (fun j : Fin (n + 1) => ω (m + j.val)) ∈ D} = block ⁻¹' S₁ := by
    ext ω
    simp [block, S₁, ppsRandomPrefixCountEvent, Set.mem_Ioi,
      and_left_comm, and_assoc]
  have hS0set :
      {ω : ℕ → ℝ | (fun i : Fin m => ω i.val) ∈ A ∧
        ppsFixedPrefixTime (fun i : Fin m => ω i.val) ≤ s ∧
        ω m ∈ Ioi (s - ppsFixedPrefixTime (fun i : Fin m => ω i.val))} =
        block ⁻¹' S₀ := by
    ext ω
    simp [block, S₀, ppsRandomPrefixCountEvent, Set.mem_Ioi,
      and_comm, and_assoc]
  calc
    μInf {ω | (fun i : Fin m => ω i.val) ∈ A ∧
        ppsFixedPrefixTime (fun i : Fin m => ω i.val) ≤ s ∧
        ω m ∈ Ioi (s - ppsFixedPrefixTime (fun i : Fin m => ω i.val)) ∧
        ppsShiftResidualVector (n := n)
          (s - ppsFixedPrefixTime (fun i : Fin m => ω i.val))
          (fun j : Fin (n + 1) => ω (m + j.val)) ∈ D} =
        μInf (block ⁻¹' S₁) := by rw [hS1set]
    _ = (Measure.map block μInf) S₁ := hnum.symm
    _ = (μpre.prod μfuture) S₁ := by rw [hjoint]
    _ = (μpre.prod μfuture) S₀ * μfuture D := hfinite
    _ = μInf (block ⁻¹' S₀) * μfuture D := by rw [← hjoint, hden]
    _ = μInf {ω | (fun i : Fin m => ω i.val) ∈ A ∧
        ppsFixedPrefixTime (fun i : Fin m => ω i.val) ≤ s ∧
        ω m ∈ Ioi (s - ppsFixedPrefixTime (fun i : Fin m => ω i.val))} *
        (Measure.pi (fun _ : Fin (n + 1) => ProbabilityTheory.expMeasure rate)) D := by
          rw [← hS0set]

end ProSto.Poisson
