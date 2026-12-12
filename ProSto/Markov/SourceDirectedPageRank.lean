import ProSto.Markov.SourceInvariantMassEstimators
import ProSto.Markov.FiniteAndIidPositiveRecurrence
import Mathlib.Probability.Distributions.Uniform
import ProSto.Basics.UniformPMF

/-! The finite directed uniform-link walk and the PageRank walk with restart.
Each page has finitely many outgoing links. A page with none uses the restart law. -/
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov

variable {E : Type*} [Fintype E] [DecidableEq E]

def directedLinkRow (out : E → Finset E) (restart : PMF E) (x : E) : PMF E :=
  if h : (out x).Nonempty then uniformPMF (out x) h else restart

def surferKernel (out : E → Finset E) (restart : PMF E) (follow jump : ℝ≥0∞) (x y : E) :
    ℝ≥0∞ := follow * directedLinkRow out restart x y + jump * restart y

theorem directed_link_incoming_balance (out : E → Finset E) (restart : PMF E) (w : E → ℝ≥0∞) :
    InvariantENNWeight (fun x y => directedLinkRow out restart x y) w ↔
      ∀ y, w y = ∑ x, (if (out x).Nonempty then
        (if y ∈ out x then ((out x).card : ℝ≥0∞)⁻¹ * w x else 0) else restart y * w x) := by
  have entry (x y : E) :
      directedLinkRow out restart x y * w x = (if (out x).Nonempty then
        (if y ∈ out x then ((out x).card : ℝ≥0∞)⁻¹ * w x else 0) else restart y * w x) := by
    by_cases h : (out x).Nonempty
    · by_cases hy : y ∈ out x <;> simp [directedLinkRow,h,uniformPMF_apply,hy]
    · simp [directedLinkRow,h]
  simp only [InvariantENNWeight,tsum_fintype,entry,eq_comm]

variable [MeasurableSpace E] [MeasurableSingletonClass E]

theorem pageRank_stationary_walk (out : E → Finset E) (r : PMF E) (full : ∀ y,0<r y)
    (follow jump : ℝ≥0∞) (weights : follow+jump=1) (positive : 0<jump) (x₀ : E) :
    let K := surferKernel out r follow jump
    (∀ x, ∑' y, K x y=1) ∧
    (∃! π : E → ℝ≥0∞, InvariantENNWeight K π ∧ (∑' x,π x)=1) ∧
    ∀ (π : E → ℝ≥0∞), InvariantENNWeight K π → (∑' x,π x)=1 →
      (∀ y, π y = follow * (∑' x, directedLinkRow out r x y * π x) + jump * r y) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (S : SourceMarkovProcess Ω E), S.transition=K →
        ∀ᵐ ω ∂S.measure, ∀ y, Tendsto (fun n : ℕ =>
          (∑ k ∈ Finset.range n, if S.trajectory ω k=y then (1:ℝ) else 0)/n) atTop (𝓝 (π y).toReal) := by
  intro K
  have rows (x : E) : ∑' y,K x y=1 := by
    simp only [K,surferKernel,tsum_add,ENNReal.tsum_mul_left,PMF.tsum_coe,mul_one,weights]
  have ir (x y : E) : sourceKernelLeads K x y := by
    refine ⟨1,by decide,?_⟩
    rw [countableKernelPower_one]
    exact (pos_iff_ne_zero.mpr (mul_ne_zero positive.ne' (full y).ne')).trans_le (le_add_self)
  refine ⟨rows,(finite_irreducible_positiveRecurrent K rows ir x₀).2.2,?_⟩
  intro π inv norm
  constructor
  · intro y
    rw [←inv y]
    change (∑' x,(follow * directedLinkRow out r x y + jump*r y) * π x) = _
    simp only [add_mul,mul_assoc,tsum_add,ENNReal.tsum_mul_left,norm,mul_one]
  · intro Ω mΩ S sK
    let p : PMF E := ⟨π,CompleteLattice.summable.hasSum_iff.mpr norm⟩
    have atoms (y : E) : p.toMeasure {y}=π y := p.toMeasure_apply_singleton y (measurableSet_singleton y)
    have h := empirical_histogram_invariant_mass S (sK ▸ ir) p.toMeasure (by simpa only [atoms,sK] using inv)
    filter_upwards [h] with ω hω
    simpa only [atoms] using hω.1

/-- A strongly connected two-page link graph with no dangling pages.
Page false links to both pages, while page true links only to false. -/
def twoPageLinks (x : Bool) : Finset Bool := if x then {false} else Finset.univ

theorem pageRank_link_only_counterexample :
    let r := uniformPMF (Finset.univ : Finset Bool) Finset.univ_nonempty
    let Q := fun x y => directedLinkRow twoPageLinks r x y
    let K := surferKernel twoPageLinks r (1/2) (1/2)
    let π := fun x : Bool => if x then (2/5 : ℝ≥0∞) else 3/5
    (∀ x, (twoPageLinks x).Nonempty) ∧ (∀ x y, sourceKernelLeads Q x y) ∧
    (∑' x,π x)=1 ∧ InvariantENNWeight K π ∧ ¬InvariantENNWeight Q π := by
  intro r Q K π
  have nonempty (x : Bool) : (twoPageLinks x).Nonempty := by cases x <;> simp [twoPageLinks]
  have uniform (y : Bool) : r y = (2 : ℝ≥0∞)⁻¹ := by simp [r,uniformPMF_apply]
  have raw (x y : Bool) : Q x y = (if x then (if y then 0 else 1) else (2:ℝ≥0∞)⁻¹) := by
    cases x <;> cases y <;> simp [Q,directedLinkRow,twoPageLinks,uniformPMF_apply]
  have damp (x y : Bool) : K x y = (1/2)*Q x y+(1/2)*r y := rfl
  have ir (x y : Bool) : sourceKernelLeads Q x y := by
    have toFalse (u : Bool) : sourceKernelLeads Q u false := by
      refine ⟨1,by decide,?_⟩
      rw [countableKernelPower_one,raw]; cases u <;> norm_num
    have fromFalse (v : Bool) : sourceKernelLeads Q false v := by
      refine ⟨1,by decide,?_⟩
      rw [countableKernelPower_one,raw]; norm_num
    exact sourceKernelLeads_trans Q (toFalse x) (fromFalse y)
  refine ⟨nonempty,ir,?_,?_,?_⟩
  · rw [tsum_fintype,Fintype.sum_bool]
    norm_num [π]
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_div]
    norm_num
  · intro y
    rw [tsum_fintype,Fintype.sum_bool]
    cases y <;> norm_num [π,damp,raw,uniform] <;>
      apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp <;>
      simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_div] <;> norm_num [ENNReal.toReal_div,ENNReal.toReal_inv,ENNReal.toReal_mul]
  · intro h
    have eq := h true
    rw [tsum_fintype,Fintype.sum_bool] at eq
    norm_num [raw,π] at eq
    have e := congrArg ENNReal.toReal eq
    norm_num [ENNReal.toReal_div,ENNReal.toReal_inv,ENNReal.toReal_mul] at e

end ProSto.Markov
