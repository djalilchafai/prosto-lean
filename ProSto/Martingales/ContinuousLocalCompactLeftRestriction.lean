import ProSto.Martingales.ContinuousLocalCompactLeftCompletion

/-! Actual compact restrictions and compatible derived L2 limits across
integer horizons. Compatibility is proved from the same finite sums, not
supplied as a desired process-family contract. No raw adaptedness is asserted
for arbitrary Lp representatives of these continuous-path limits. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

def continuousLocal_compactEmbed (T S : ℕ) (hTS : T ≤ S) :
    C(Icc (0 : ℝ≥0) (T : ℝ≥0),Icc (0 : ℝ≥0) (S : ℝ≥0)) :=
  ⟨fun t => ⟨(t : ℝ≥0),⟨t.prop.1,t.prop.2.trans (by exact_mod_cast hTS)⟩⟩,
    Continuous.subtype_mk continuous_subtypeVal _⟩

def continuousLocal_compactRestriction (T S : ℕ) (hTS : T ≤ S) :
    C(Icc (0 : ℝ≥0) (S : ℝ≥0),ℝ) →L[ℝ] C(Icc (0 : ℝ≥0) (T : ℝ≥0),ℝ) :=
  ContinuousMap.compCLM ℝ ℝ (continuousLocal_compactEmbed T S hTS)

lemma continuousLocal_compactLeftLift_restriction {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : ℝ≥0 → Ω → ℝ) (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (T S n : ℕ) (hTS : T ≤ S) (ω : Ω) :
    continuousLocal_compactRestriction T S hTS (continuousLocal_compactLeftLift P M hc S n ω)=
      continuousLocal_compactLeftLift P M hc T n ω := by
  classical
  apply ContinuousMap.ext
  intro t
  change continuousLocal_compactLeftLift P M hc S n ω (continuousLocal_compactEmbed T S hTS t)=
    continuousLocal_compactLeftLift P M hc T n ω t
  by_cases hω : ω ∈ continuousLocal_continuityBadSet P M hc
  · simp [continuousLocal_compactLeftLift,hω]
  · simp only [continuousLocal_compactLeftLift,dite_eq_right hω]
    change continuousLocal_physicalLeftProcess M S n (t : ℝ≥0) ω=
      continuousLocal_physicalLeftProcess M T n (t : ℝ≥0) ω
    exact (congrFun (continuousLocal_physicalLeftProcess_consistent M T S n hTS t t.prop.2) ω).symm

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}

lemma continuousLocal_compactLeftLp_restriction (hM : Martingale M F P)
    (K : ℝ) (hK : 0 ≤ K) (hbM : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ K)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (T S n : ℕ) (hTS : T ≤ S) :
    (continuousLocal_compactRestriction T S hTS).compLpL 2 P (continuousLocal_compactLeftLp hM K hK hbM hc S n)=
      continuousLocal_compactLeftLp hM K hK hbM hc T n := by
  apply Lp.ext
  filter_upwards [(continuousLocal_compactRestriction T S hTS).coeFn_compLpL
      (continuousLocal_compactLeftLp hM K hK hbM hc S n),
    (continuousLocal_compactLeft_memLp hM K hK hbM hc S n).coeFn_toLp,
    (continuousLocal_compactLeft_memLp hM K hK hbM hc T n).coeFn_toLp] with ω hr hs ht
  change (continuousLocal_compactLeftLp hM K hK hbM hc S n : Ω → C(Icc (0 : ℝ≥0) (S : ℝ≥0),ℝ)) ω=
    continuousLocal_compactLeftLift P M hc S n ω at hs
  change (continuousLocal_compactLeftLp hM K hK hbM hc T n : Ω → C(Icc (0 : ℝ≥0) (T : ℝ≥0),ℝ)) ω=
    continuousLocal_compactLeftLift P M hc T n ω at ht
  rw [hr,hs,ht]
  exact continuousLocal_compactLeftLift_restriction P M hc T S n hTS ω

def continuousLocal_compactLeftLimit (hM : Martingale M F P)
    (K : ℝ) (hK : 0 ≤ K) (hbM : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ K)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (T : ℕ) :
    Lp C(Icc (0 : ℝ≥0) (T : ℝ≥0),ℝ) 2 P :=
  Classical.choose (continuousLocal_compactLeftLp_exists_limit hM K hK hbM hc T)

lemma continuousLocal_compactLeftLimit_tendsto (hM : Martingale M F P)
    (K : ℝ) (hK : 0 ≤ K) (hbM : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ K)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (T : ℕ) :
    Tendsto (continuousLocal_compactLeftLp hM K hK hbM hc T) atTop
      (𝓝 (continuousLocal_compactLeftLimit hM K hK hbM hc T)) :=
  Classical.choose_spec (continuousLocal_compactLeftLp_exists_limit hM K hK hbM hc T)

/-- Derived, actual compatibility of the constructed compact limits. -/
theorem continuousLocal_compactLeftLimit_restriction (hM : Martingale M F P)
    (K : ℝ) (hK : 0 ≤ K) (hbM : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ K)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (T S : ℕ) (hTS : T ≤ S) :
    (continuousLocal_compactRestriction T S hTS).compLpL 2 P (continuousLocal_compactLeftLimit hM K hK hbM hc S)=
      continuousLocal_compactLeftLimit hM K hK hbM hc T := by
  have hs := ((continuousLocal_compactRestriction T S hTS).compLpL 2 P).continuous.tendsto
    (continuousLocal_compactLeftLimit hM K hK hbM hc S) |>.comp
      (continuousLocal_compactLeftLimit_tendsto hM K hK hbM hc S)
  have he : (fun n => (continuousLocal_compactRestriction T S hTS).compLpL 2 P
      (continuousLocal_compactLeftLp hM K hK hbM hc S n))=
      continuousLocal_compactLeftLp hM K hK hbM hc T :=
    funext (fun n => continuousLocal_compactLeftLp_restriction hM K hK hbM hc T S n hTS)
  change Tendsto (fun n => (continuousLocal_compactRestriction T S hTS).compLpL 2 P
    (continuousLocal_compactLeftLp hM K hK hbM hc S n)) atTop _ at hs
  rw [he] at hs
  exact tendsto_nhds_unique hs (continuousLocal_compactLeftLimit_tendsto hM K hK hbM hc T)

end
end ProSto.Martingales
