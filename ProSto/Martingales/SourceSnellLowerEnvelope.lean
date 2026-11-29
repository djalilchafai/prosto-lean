import ProSto.Martingales.SnellSourceTheorem

/-! The greatest submartingale below a finite-horizon payoff is the negative
of the Snell envelope of its negative. Both envelopes agree at the horizon
and coincide throughout for martingale payoffs. -/

open MeasureTheory
noncomputable section

namespace ProSto.Martingales

theorem source_snell_upper_lower_envelopes
    {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℕ m) (X : ℕ → Ω → ℝ) (N : ℕ)
    (ha : ∀ n, n ≤ N → StronglyMeasurable[F n] (X n))
    (hi : ∀ n, n ≤ N → Integrable (X n) P) :
    let U := snellBackwardValue P F X N
    let L := -snellBackwardValue P F (-X) N
    Supermartingale U F P ∧ Submartingale L F P ∧
    (∀ n, n ≤ N → ∀ ω, L n ω ≤ X n ω ∧ X n ω ≤ U n ω) ∧
    (∀ Z : ℕ → Ω → ℝ, Supermartingale Z F P →
      (∀ n, n ≤ N → X n ≤ᵐ[P] Z n) → ∀ n, n ≤ N → U n ≤ᵐ[P] Z n) ∧
    (∀ Z : ℕ → Ω → ℝ, Submartingale Z F P →
      (∀ n, n ≤ N → Z n ≤ᵐ[P] X n) → ∀ n, n ≤ N → Z n ≤ᵐ[P] L n) ∧
    L N = X N ∧ U N = X N ∧
    (Martingale X F P → ∀ n, n ≤ N → L n =ᵐ[P] X n ∧ U n =ᵐ[P] X n) := by
  intro U L
  have hU := snell_full_source_theorem P F X N ha hi
  have hV := snell_full_source_theorem P F (-X) N
    (fun n hn => (ha n hn).neg) (fun n hn => (hi n hn).neg)
  have sandwich (n) (hn : n ≤ N) (ω) : L n ω ≤ X n ω ∧ X n ω ≤ U n ω :=
    ⟨neg_le.mp (hV.2.2.2.1 n hn ω), hU.2.2.2.1 n hn ω⟩
  have upper := hU.2.2.2.2.1
  have lower (Z : ℕ → Ω → ℝ) (hz : Submartingale Z F P)
      (hle : ∀ n, n ≤ N → Z n ≤ᵐ[P] X n) (n) (hn : n ≤ N) : Z n ≤ᵐ[P] L n := by
    have h := hV.2.2.2.2.1 (-Z) hz.neg
      (fun k hk => (hle k hk).mono (fun _ hω => neg_le_neg hω)) n hn
    exact h.mono (fun _ hω => le_neg.mp hω)
  refine ⟨hU.2.2.1, hV.2.2.1.neg, sandwich, upper, lower, ?_, hU.1, ?_⟩
  · funext ω
    change -(snellBackwardValue P F (-X) N N ω) = _
    rw [hV.1]
    exact neg_neg _
  · intro hm n hn
    have hu := upper X hm.supermartingale (fun _ _ => Filter.EventuallyLE.rfl) n hn
    have hl := lower X hm.submartingale (fun _ _ => Filter.EventuallyLE.rfl) n hn
    constructor
    · exact hl.mono (fun ω hω => le_antisymm (sandwich n hn ω).1 hω)
    · exact hu.mono (fun ω hω => le_antisymm hω (sandwich n hn ω).2)

/-- The comparator only needs its successive conditional inequalities on the
source horizon. Equality in those inequalities suffices for both envelopes
to coincide with the payoff at every source time. -/
theorem source_snell_finite_horizon_comparison
    {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℕ m) (X : ℕ → Ω → ℝ) (N : ℕ)
    (hi : ∀ n, n ≤ N → Integrable (X n) P) :
    let U := snellBackwardValue P F X N
    let L := -snellBackwardValue P F (-X) N
    (∀ Z : ℕ → Ω → ℝ, (∀ n, n ≤ N → Integrable (Z n) P) →
      (∀ n, n < N → Z n ≤ᵐ[P] P[Z (n+1) | F n]) →
      (∀ n, n ≤ N → Z n ≤ᵐ[P] X n) → ∀ n, n ≤ N → Z n ≤ᵐ[P] L n) ∧
    ((∀ n, n < N → P[X (n+1) | F n] =ᵐ[P] X n) →
      ∀ n, n ≤ N → L n =ᵐ[P] X n ∧ U n =ᵐ[P] X n) := by
  intro U L
  have lower (Z : ℕ → Ω → ℝ) (hint : ∀ n, n ≤ N → Integrable (Z n) P)
      (hstep : ∀ n, n < N → Z n ≤ᵐ[P] P[Z (n+1) | F n])
      (hle : ∀ n, n ≤ N → Z n ≤ᵐ[P] X n) (n) (hn : n ≤ N) : Z n ≤ᵐ[P] L n := by
    have hneg (k) (hk : k < N) : P[(-Z) (k+1) | F k] ≤ᵐ[P] (-Z) k := by
      filter_upwards [condExp_neg (μ := P) (Z (k+1)) (F k), hstep k hk] with ω hc hs
      exact hc.le.trans (neg_le_neg hs)
    have h := snellBackwardValue_le_supermartingale_majorant P F (-X) (-Z) N
      (fun k hk => (hi k hk).neg) (fun k hk => (hint k hk).neg) hneg
      (fun k hk => (hle k hk).mono (fun _ hω => neg_le_neg hω)) n hn
    exact h.mono (fun _ hω => le_neg.mp hω)
  refine ⟨lower, ?_⟩
  intro he n hn
  have hu := snellBackwardValue_le_supermartingale_majorant P F X X N hi hi
    (fun k hk => (he k hk).le) (fun _ _ => Filter.EventuallyLE.rfl) n hn
  have hl := lower X hi (fun k hk => (he k hk).symm.le) (fun _ _ => Filter.EventuallyLE.rfl) n hn
  constructor
  · exact hl.mono (fun ω hω => le_antisymm
      (neg_le.mp (snellBackwardValue_majorizes P F (-X) N n hn ω)) hω)
  · exact hu.mono (fun ω hω => le_antisymm hω (snellBackwardValue_majorizes P F X N n hn ω))

end ProSto.Martingales
