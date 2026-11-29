import ProSto.Markov.FiniteSourceClassInvariantLaw
import ProSto.Markov.FiniteSourceRecurrentCapture

/-! The source finite list of recurrent classes is represented by the actual
communication quotient restricted to recurrent equivalence classes. -/
open MeasureTheory Set Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

def sourceRecurrentClassIndex (K : E → E → ℝ≥0∞) (hK : ∀ z,∑' y,K z y=1) :=
  {q : Quotient (sourceCommunicationSetoid K) // ∃ x,sourceStateRecurrent K hK x ∧
    Quotient.mk (sourceCommunicationSetoid K) x=q}

def sourceRecurrentClassRepresentative (K : E → E → ℝ≥0∞) (hK : ∀ z,∑' y,K z y=1)
    (q : sourceRecurrentClassIndex K hK) : E := Classical.choose q.prop

theorem sourceRecurrentClassRepresentative_recurrent (K : E → E → ℝ≥0∞)
    (hK : ∀ z,∑' y,K z y=1) (q : sourceRecurrentClassIndex K hK) :
    sourceStateRecurrent K hK (sourceRecurrentClassRepresentative K hK q) :=
  (Classical.choose_spec q.prop).1

def sourceRecurrentClassSet (K : E → E → ℝ≥0∞) (hK : ∀ z,∑' y,K z y=1)
    (q : sourceRecurrentClassIndex K hK) : Set E :=
  {y | Quotient.mk (sourceCommunicationSetoid K) y=q.val}

theorem sourceRecurrentClassSet_eq_class (K : E → E → ℝ≥0∞)
    (hK : ∀ z,∑' y,K z y=1) (q : sourceRecurrentClassIndex K hK) :
    sourceRecurrentClassSet K hK q=sourceCommunicationClass K (sourceRecurrentClassRepresentative K hK q) := by
  have hrep := (Classical.choose_spec q.prop).2
  ext y
  constructor
  · intro hy
    change sourceKernelCommunicates K (sourceRecurrentClassRepresentative K hK q) y
    exact Quotient.exact (s:=sourceCommunicationSetoid K) (hrep.trans hy.symm)
  · intro hy
    exact (Quotient.sound hy).symm.trans hrep

def sourceRecurrentClassIndexOfState (K : E → E → ℝ≥0∞) (hK : ∀ z,∑' y,K z y=1)
    (x : E) (hx : sourceStateRecurrent K hK x) : sourceRecurrentClassIndex K hK :=
  ⟨Quotient.mk (sourceCommunicationSetoid K) x,x,hx,rfl⟩

theorem sourceRecurrentClassIndex_unique (K : E → E → ℝ≥0∞)
    (hK : ∀ z,∑' y,K z y=1) (q r : sourceRecurrentClassIndex K hK) (y : E)
    (hq : y∈sourceRecurrentClassSet K hK q) (hr : y∈sourceRecurrentClassSet K hK r) : q=r := by
  exact Subtype.ext (hq.symm.trans hr)

theorem sourceRecurrent_iff_mem_indexClass (K : E → E → ℝ≥0∞)
    (hK : ∀ z,∑' y,K z y=1) (y : E) :
    sourceStateRecurrent K hK y ↔ ∃ q : sourceRecurrentClassIndex K hK,y∈sourceRecurrentClassSet K hK q := by
  constructor
  · intro hy
    exact ⟨sourceRecurrentClassIndexOfState K hK y hy,rfl⟩
  · rintro ⟨q,hq⟩
    rw [sourceRecurrentClassSet_eq_class] at hq
    exact (sourceStateRecurrent_iff_communicates K hK hq).mp
      (sourceRecurrentClassRepresentative_recurrent K hK q)

/-- The finite source family, extended by zero outside each actual quotient
class. Its construction uses the restricted finite irreducible kernel. -/
def sourceRecurrentClassLaw [Finite E] (K : E → E → ℝ≥0∞)
    (hK : ∀ z,∑' y,K z y=1) (q : sourceRecurrentClassIndex K hK) : E → ℝ≥0∞ :=
  sourceRecurrentClassProbability K hK (sourceRecurrentClassRepresentative K hK q)
    (sourceRecurrentClassRepresentative_recurrent K hK q)

theorem sourceRecurrentClassLaw_properties [Finite E] (K : E → E → ℝ≥0∞)
    (hK : ∀ z,∑' y,K z y=1) (q : sourceRecurrentClassIndex K hK) :
    InvariantENNWeight K (sourceRecurrentClassLaw K hK q) ∧
      (∑' y,sourceRecurrentClassLaw K hK q y)=1 ∧
      ∀ y,y∉sourceRecurrentClassSet K hK q → sourceRecurrentClassLaw K hK q y=0 := by
  rw [sourceRecurrentClassSet_eq_class]
  exact sourceRecurrentClassProbability_properties K hK _ _

theorem sourceRecurrentClassLaw_unique [Finite E] (K : E → E → ℝ≥0∞)
    (hK : ∀ z,∑' y,K z y=1) (q : sourceRecurrentClassIndex K hK) (μ : E → ℝ≥0∞)
    (hμ : InvariantENNWeight K μ) (hprob : (∑' y,μ y)=1)
    (hs : ∀ y,y∉sourceRecurrentClassSet K hK q → μ y=0) : μ=sourceRecurrentClassLaw K hK q := by
  rw [sourceRecurrentClassSet_eq_class] at hs
  exact sourceRecurrentClassProbability_unique K hK _ _ μ hμ hprob hs

theorem sourceRecurrentClassLaw_pos_iff [Finite E] (K : E → E → ℝ≥0∞)
    (hK : ∀ z,∑' y,K z y=1) (q : sourceRecurrentClassIndex K hK) (y : E) :
    0<sourceRecurrentClassLaw K hK q y ↔ y∈sourceRecurrentClassSet K hK q := by
  rw [sourceRecurrentClassSet_eq_class]
  exact sourceRecurrentClassProbability_pos_iff K hK _ _ y

end ProSto.Markov
