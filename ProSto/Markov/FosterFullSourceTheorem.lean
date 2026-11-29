import ProSto.Markov.FosterNonnegativeCriterion
import Mathlib.Data.EReal.Operations

/-! Full `foster`, ch-markov.tex:2053–2146. The original real potential can
be negative but has a finite lower bound b. Its actual extended row average
is b plus the nonnegative row expectation of V-b; this retains infinity and
never uses the totalized integral of a nonintegrable real function. The
source (ii)/(iii) imply finite rows and reduce to the nonnegative argument. -/
open MeasureTheory Classical
open scoped ENNReal NNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

/-- Nonnegative centered row expectation after choosing a real lower bound. -/
def sourceFosterCenteredAverage (K : E → E → ℝ≥0∞) (V : E → ℝ) (b : ℝ) (x : E) : ℝ≥0∞ :=
  ∑' y,K x y*ENNReal.ofReal (V y-b)

/-- The genuine extended row expectation PV for a lower-bounded real V.
The lower-bound condition is supplied at the source theorem below. -/
def sourceFosterExtendedAverage (K : E → E → ℝ≥0∞) (V : E → ℝ) (b : ℝ) (x : E) : EReal :=
  (b : EReal)+(sourceFosterCenteredAverage K V b x : EReal)

theorem sourceFosterCenteredAverage_lt_top_of_extended_lt_top
    (K : E → E → ℝ≥0∞) (V : E → ℝ) (b : ℝ) (x : E)
    (h : sourceFosterExtendedAverage K V b x<⊤) : sourceFosterCenteredAverage K V b x<⊤ := by
  apply lt_top_iff_ne_top.mpr
  intro hn
  rw [sourceFosterExtendedAverage,hn,EReal.coe_ennreal_top,EReal.coe_add_top] at h
  exact (lt_irrefl _ h)

/-- The centered sum is the actual nonnegative row integral. -/
theorem sourceFosterCenteredAverage_eq_lintegral
    (K : E → E → ℝ≥0∞) (V : E → ℝ) (b : ℝ) (x : E) :
    sourceFosterCenteredAverage K V b x=
      ∫⁻ y,ENNReal.ofReal (V y-b) ∂transitionRowMeasure K x := by
  simp [sourceFosterCenteredAverage,transitionRowMeasure,lintegral_sum_measure]

/-- Where the source PV is finite, V is actually row-integrable and the
extended expectation agrees with its ordinary real row integral. -/
theorem sourceFosterExtendedAverage_eq_integral
    (K : E → E → ℝ≥0∞) (hK : ∀ x,∑' y,K x y=1)
    (V : E → ℝ) (b : ℝ) (hlower : ∀ y,b≤V y) (x : E)
    (hfinite : sourceFosterExtendedAverage K V b x<⊤) :
    Integrable V (transitionRowMeasure K x) ∧
      sourceFosterExtendedAverage K V b x=
        ((∫ y,V y ∂transitionRowMeasure K x : ℝ) : EReal) := by
  let ν := transitionRowMeasure K x
  haveI := transitionRowMeasure_isProbability K hK x
  have hnon : ∀ᵐ y ∂ν,0≤V y-b := ae_of_all _ (fun y => sub_nonneg.mpr (hlower y))
  have hcent := sourceFosterCenteredAverage_lt_top_of_extended_lt_top K V b x hfinite
  have hfi : Integrable (fun y => V y-b) ν := by
    refine ⟨(measurable_of_countable _).aestronglyMeasurable,?_⟩
    apply (hasFiniteIntegral_iff_ofReal hnon).mpr
    rw [← sourceFosterCenteredAverage_eq_lintegral]
    exact hcent
  have hVi : Integrable V ν := by
    have hi := hfi.add (integrable_const b)
    have he : ((fun y => V y-b)+(fun _ => b))=V := by
      funext y
      simp
    rwa [he] at hi
  refine ⟨hVi,?_⟩
  have he : ENNReal.ofReal (∫ y,V y-b ∂ν)=sourceFosterCenteredAverage K V b x := by
    rw [ofReal_integral_eq_lintegral_ofReal hfi hnon]
    exact (sourceFosterCenteredAverage_eq_lintegral K V b x).symm
  have hir : (∫ y,V y-b ∂ν)=(sourceFosterCenteredAverage K V b x).toReal := by
    have ht := congrArg ENNReal.toReal he
    simpa only [ENNReal.toReal_ofReal (integral_nonneg_of_ae hnon)] using ht
  have hsub : (∫ y,V y-b ∂ν)=(∫ y,V y ∂ν)-b := by
    rw [integral_sub hVi (integrable_const b)]
    simp [ν]
  rw [sourceFosterExtendedAverage,← EReal.coe_ennreal_toReal hcent.ne,← EReal.coe_add]
  congr 1
  linarith

/-- The actual PV does not depend on the chosen lower-bound witness.
This covers every row of the original Foster hypotheses, which force PV finite. -/
theorem sourceFosterExtendedAverage_independent_lowerBound
    (K : E → E → ℝ≥0∞) (hK : ∀ x,∑' y,K x y=1)
    (V : E → ℝ) (b c : ℝ) (hb : ∀ y,b≤V y) (hc : ∀ y,c≤V y) (x : E)
    (hfinite : sourceFosterExtendedAverage K V b x<⊤) :
    sourceFosterExtendedAverage K V b x=sourceFosterExtendedAverage K V c x := by
  have hold := sourceFosterExtendedAverage_eq_integral K hK V b hb x hfinite
  let ν := transitionRowMeasure K x
  haveI := transitionRowMeasure_isProbability K hK x
  have hshift : Integrable (fun y => V y-c) ν := hold.1.sub (integrable_const c)
  have hn : ∀ᵐ y ∂ν,0≤V y-c := ae_of_all _ (fun y => sub_nonneg.mpr (hc y))
  have hcent : sourceFosterCenteredAverage K V c x<⊤ := by
    rw [sourceFosterCenteredAverage_eq_lintegral]
    exact (hasFiniteIntegral_iff_ofReal hn).mp hshift.hasFiniteIntegral
  have hnewfin : sourceFosterExtendedAverage K V c x<⊤ := by
    rw [sourceFosterExtendedAverage,← EReal.coe_ennreal_toReal hcent.ne,← EReal.coe_add]
    exact EReal.coe_lt_top _
  exact hold.2.trans (sourceFosterExtendedAverage_eq_integral K hK V c hc x hnewfin).2.symm

/-- The extended source drift inequality, including its implicit finiteness,
gives exactly the nonnegative centered drift inequality after shifting by b. -/
theorem sourceFoster_centered_drift
    (K : E → E → ℝ≥0∞) (V : E → ℝ) (b eps : ℝ) (heps : 0<eps) (x : E)
    (h : sourceFosterExtendedAverage K V b x≤((V x-eps : ℝ) : EReal)) :
    ENNReal.ofReal eps+sourceFosterCenteredAverage K V b x≤ENNReal.ofReal (V x-b) := by
  have hs : sourceFosterCenteredAverage K V b x<⊤ :=
    sourceFosterCenteredAverage_lt_top_of_extended_lt_top K V b x
      (h.trans_lt (EReal.coe_lt_top _))
  have hr : b+(sourceFosterCenteredAverage K V b x).toReal≤V x-eps := by
    apply EReal.coe_le_coe_iff.mp
    rw [EReal.coe_add,EReal.coe_ennreal_toReal hs.ne]
    exact h
  have hreal : eps+(sourceFosterCenteredAverage K V b x).toReal≤V x-b := by linarith
  calc
    ENNReal.ofReal eps+sourceFosterCenteredAverage K V b x=
        ENNReal.ofReal (eps+(sourceFosterCenteredAverage K V b x).toReal) := by
      rw [ENNReal.ofReal_add heps.le ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hs.ne]
    _≤ENNReal.ofReal (V x-b) := ENNReal.ofReal_le_ofReal hreal

/-- Full original Foster criterion with an explicit witness b for inf V>-∞.
(ii) and (iii) are stated for the actual extended expectation PV, so no
integrability, actual hit-time estimate or recurrence premise is added. -/
theorem foster_full_source_theorem
    (K : E → E → ℝ≥0∞) (hK : ∀ x,∑' y,K x y=1)
    (hirr : ∀ x y : E,∃ n : ℕ,0<n ∧ 0<countableKernelPower K n x y)
    (F : Set E) (hF : F.Finite) (hne : F.Nonempty)
    (V : E → ℝ) (b eps : ℝ) (hlower : ∀ x,b≤V x) (heps : 0<eps)
    (hfinite : ∀ x∈F,sourceFosterExtendedAverage K V b x<⊤)
    (hdrift : ∀ x∉F,sourceFosterExtendedAverage K V b x≤((V x-eps : ℝ) : EReal)) :
    CanonicalKernelRecurrent K hK ∧ ∀ x : E,canonicalMeanReturnTime K hK x<⊤ := by
  let V0 : E → ℝ≥0 := fun x => ⟨V x-b,sub_nonneg.mpr (hlower x)⟩
  have hv (x : E) : (V0 x : ℝ≥0∞)=ENNReal.ofReal (V x-b) := by
    exact (show ENNReal.ofReal ((V0 x : ℝ≥0) : ℝ)=(V0 x : ℝ≥0∞) from
      ENNReal.ofReal_coe_nnreal).symm
  apply foster_nonnegative_source_theorem K hK hirr F hF hne V0 eps heps
  · intro x hx
    simp_rw [hv]
    exact sourceFosterCenteredAverage_lt_top_of_extended_lt_top K V b x (hfinite x hx)
  · intro x hx
    simp_rw [hv]
    exact sourceFoster_centered_drift K V b eps heps x (hdrift x hx)

/-- Existential original Lyapunov formulation: a lower-bounded real V and
its two original row conditions suffice; the lower bound is only a witness
used to encode its extended expectation without clipping infinities. -/
theorem foster_exists_lyapunov_full_source
    (K : E → E → ℝ≥0∞) (hK : ∀ x,∑' y,K x y=1)
    (hirr : ∀ x y : E,∃ n : ℕ,0<n ∧ 0<countableKernelPower K n x y)
    (hLyapunov : ∃ (V : E → ℝ) (F : Set E) (b eps : ℝ),
      F.Finite ∧ F.Nonempty ∧ (∀ x,b≤V x) ∧ 0<eps ∧
      (∀ x∈F,sourceFosterExtendedAverage K V b x<⊤) ∧
      (∀ x∉F,sourceFosterExtendedAverage K V b x≤((V x-eps : ℝ) : EReal))) :
    CanonicalKernelRecurrent K hK ∧ ∀ x : E,canonicalMeanReturnTime K hK x<⊤ := by
  obtain ⟨V,F,b,eps,hF,hne,hlower,heps,hfinite,hdrift⟩ := hLyapunov
  exact foster_full_source_theorem K hK hirr F hF hne V b eps hlower heps hfinite hdrift

end ProSto.Markov
