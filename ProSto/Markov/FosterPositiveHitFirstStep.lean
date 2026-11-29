import ProSto.Markov.FiniteSetPositiveRecurrenceFullSourceTheorem
import ProSto.Markov.FosterFiniteHorizonMeanBound

/-! `foster`: the original positive F-return mean is one step followed by
the actual zero-entrance mean. The first-step mixture is derived from the
primitive chain and strong Markov at deterministic time one, including null
transition events. -/
open MeasureTheory Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

/-- Deterministic positive-hit/zero-entrance identity with infinity preserved. -/
theorem positiveSetHit_value_eq_one_add_shift {E : Type*} (F : Set E) (ω : ℕ → E) :
    optionNatToENNReal (actualFirstPositiveSetHit F ω)=
      1+ENat.toENNReal (sourcePathFirstHit F (fun i => ω (i+1))) := by
  cases ht : actualFirstPositiveSetHit F ω with
  | none =>
    have hs := actualFirstPositiveSetHit_spec F ω
    rw [ht] at hs
    have he : sourcePathFirstHit F (fun i => ω (i+1))=⊤ :=
      (sourcePathFirstHit_eq_top_iff _ _).mpr (by
        rintro ⟨n,hn⟩
        exact hs (n+1) (by omega) hn)
    rw [he]
    change (⊤ : ℝ≥0∞)=1+⊤
    simp
  | some t =>
    have hs := (actualFirstPositiveSetHit_eq_some_iff F ω t).mp ht
    have he : sourcePathFirstHit F (fun i => ω (i+1))=((t-1 : ℕ) : WithTop ℕ) := by
      apply (sourcePathFirstHit_eq_coe_iff _ _ _).mpr
      constructor
      · simpa only [Nat.sub_add_cancel hs.1] using hs.2.1
      · intro k hk
        exact hs.2.2 (k+1) (by omega) (by omega)
    rw [he]
    change (t : ℝ≥0∞)=1+((t-1 : ℕ) : ℝ≥0∞)
    have hn : 1+(t-1)=t := by omega
    exact_mod_cast hn.symm

variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

/-- The exact nonnegative first-step path mixture, from the original chain. -/
theorem canonical_lintegral_shift_one_eq_tsum
    (K : E → E → ℝ≥0∞) (hK : ∀ x,∑' y,K x y=1) (x : E)
    (f : (ℕ → E) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ω,f (fun i => ω (i+1)) ∂(canonicalSourceLawFrom K hK x).measure)=
      ∑' y,K x y*(∫⁻ z,f z ∂(canonicalSourceLawFrom K hK y).measure) := by
  let S := finiteSetCanonicalSourceProcess K hK x
  let T : (ℕ → E) → WithTop ℕ := fun _ => (1 : ℕ)
  have hT : IsStoppingTime (sourceMarkovProcessFiltration S) T :=
    isStoppingTime_const _ 1
  let H (y : E) : Set (ℕ → E) := {ω | ω 1=y}
  have hH (y : E) : MeasurableSet (H y) :=
    (measurableSet_singleton y).preimage (measurable_pi_apply 1)
  have hdisj : Pairwise (fun y z => Disjoint (H y) (H z)) := by
    intro y z hyz
    rw [Set.disjoint_left]
    exact fun ω hy hz => hyz (hy.symm.trans hz)
  have hcover : (⋃ y,H y)=Set.univ := by ext ω; simp [H]
  have hsplit := lintegral_iUnion hH hdisj
    (fun ω : ℕ → E => f (fun i => ω (i+1))) (μ:=S.measure)
  rw [hcover,Measure.restrict_univ] at hsplit
  change (∫⁻ ω,f (fun i => ω (i+1)) ∂S.measure)=_
  rw [hsplit]
  apply tsum_congr
  intro y
  have hfactor := sourceMarkov_stoppedEvent_lintegral_unnormalized S T hT Set.univ
    MeasurableSet.univ y f hf
  have heH : generalPathStoppedAtEndpoint S.trajectory T Set.univ y=H y := by
    ext ω
    simp only [generalPathStoppedAtEndpoint,generalPathFiniteStoppedEndpoint,Set.mem_inter_iff,
      Set.mem_univ,true_and,Set.mem_iUnion,Set.mem_ofPred_eq]
    change (∃ i : ℕ,(1 : WithTop ℕ)=(i : WithTop ℕ) ∧ ω i=y) ↔ ω 1=y
    constructor
    · rintro ⟨i,hi,hiy⟩
      have he : i=1 := WithTop.coe_injective hi.symm
      simpa only [he] using hiy
    · intro hy
      exact ⟨1,rfl,hy⟩
  have heShift : sourceMarkovStoppedShift S T y=fun ω i => ω (i+1) := by
    funext ω i
    simp [sourceMarkovStoppedShift,generalPathRandomTimeShift,S,finiteSetCanonicalSourceProcess,T,Nat.add_comm]
  rw [heH,heShift] at hfactor
  have hmass : S.measure (H y)=K x y := by
    exact (canonicalSourceLawFrom_marginal K hK x 1 y).trans (countableKernelPower_one K x y)
  rw [hmass] at hfactor
  exact hfactor

/-- The actual source first-positive-F-hit expectation, including time-zero
entrance behavior after its first step, has the literal source mixture. -/
theorem canonicalMeanPositiveSetHit_firstStep
    (K : E → E → ℝ≥0∞) (hK : ∀ x,∑' y,K x y=1) (F : Set E) (x : E) :
    canonicalMeanPositiveSetHit K hK F x=
      1+∑' y,K x y*sourceFirstHitMean K hK F y := by
  letI := (canonicalSourceLawFrom K hK x).probability
  let g : (ℕ → E) → ℝ≥0∞ := fun ω => ENat.toENNReal (sourcePathFirstHit F ω)
  have hg : Measurable g := measurable_sourcePathFirstHit_value F (Set.to_countable F).measurableSet
  have hshift : Measurable (fun ω : ℕ → E => fun i => ω (i+1)) :=
    measurable_pi_iff.mpr (fun i => measurable_pi_apply (i+1))
  unfold canonicalMeanPositiveSetHit
  simp_rw [positiveSetHit_value_eq_one_add_shift]
  rw [lintegral_add_left measurable_const _]
  simp only [lintegral_const,measure_univ,mul_one]
  rw [canonical_lintegral_shift_one_eq_tsum K hK x g hg]
  congr 1
  apply tsum_congr
  intro y
  congr 1
  exact (absorption_source_process_values (finiteSetCanonicalSourceProcess K hK y)
    K hK F y rfl rfl).2

end ProSto.Markov
