import ProSto.Poisson.CtmcActualSimulationRows
import ProSto.Markov.SourceWeakMarkovComplete

/-! Exact finite run histories of the original discrete chain. These retain
all holding counts jointly, as required for the whole-path law conclusion. -/
open MeasureTheory ProbabilityTheory Set Classical
open scoped ENNReal
set_option autoImplicit false
noncomputable section
namespace ProSto.Poisson
open ProSto.Markov

def sourceCtmcRunBoundary (m : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => sourceCtmcRunBoundary m r + (m r+1)

@[simp] theorem sourceCtmcRunBoundary_zero (m : ℕ → ℕ) : sourceCtmcRunBoundary m 0 = 0 := rfl
@[simp] theorem sourceCtmcRunBoundary_succ (m : ℕ → ℕ) (r : ℕ) :
    sourceCtmcRunBoundary m (r+1) = sourceCtmcRunBoundary m r + (m r+1) := rfl

theorem sourceCtmcRunBoundary_strictMono (m : ℕ → ℕ) : StrictMono (sourceCtmcRunBoundary m) := by
  apply strictMono_nat_of_lt_succ
  intro r
  simp only [sourceCtmcRunBoundary_succ]
  omega

def sourceCtmcRunAtom {E : Type*} (x : ℕ → E) (m : ℕ → ℕ) (r : ℕ) : Set (ℕ → E) :=
  {z | ∀ j, j ≤ r → sourceCtmcEmbeddedIndex z j = (sourceCtmcRunBoundary m j : WithTop ℕ) ∧
    z (sourceCtmcRunBoundary m j) = x j}

@[simp] theorem sourceCtmcRunAtom_zero {E : Type*} (x : ℕ → E) (m : ℕ → ℕ) :
    sourceCtmcRunAtom x m 0 = {z | z 0 = x 0} := by
  ext z
  simp [sourceCtmcRunAtom]

theorem sourceCtmcRunAtom_succ {E : Type*} (x : ℕ → E) (m : ℕ → ℕ) (r : ℕ) :
    sourceCtmcRunAtom x m (r+1) = sourceCtmcRunAtom x m r ∩
      (fun z i => z (sourceCtmcRunBoundary m r+i)) ⁻¹' sourceCtmcFirstExitAtom (x r) (x (r+1)) (m r) := by
  ext z
  let u := sourceCtmcRunBoundary m r
  constructor
  · intro hz
    have hr := hz r (by omega)
    have hs := hz (r+1) le_rfl
    refine ⟨fun j hj => hz j (by omega), ?_⟩
    change z (u+0) = x r ∧ sourceCtmcFirstExitIndex (fun i => z (u+i)) = ((m r+1 : ℕ) : WithTop ℕ) ∧
      z (u+(m r+1)) = x (r+1)
    refine ⟨by simpa only [Nat.add_zero] using hr.2, ?_, hs.2⟩
    have hn := sourceCtmcEmbeddedIndex_next z r u hr.1
    rw [hs.1] at hn
    cases he : sourceCtmcFirstExitIndex (fun i => z (u+i)) with
    | top => simp [he] at hn
    | coe v =>
      rw [he] at hn
      have hn' : u+(m r+1) = u+v := WithTop.coe_injective hn
      have hv : v = m r+1 := by omega
      simpa [hv] using he
  · rintro ⟨hr,he⟩ j hj
    by_cases hjr : j ≤ r
    · exact hr j hjr
    · have hje : j = r+1 := by omega
      subst j
      have hcur := hr r le_rfl
      change z (u+0) = x r ∧ sourceCtmcFirstExitIndex (fun i => z (u+i)) = ((m r+1 : ℕ) : WithTop ℕ) ∧
        z (u+(m r+1)) = x (r+1) at he
      refine ⟨?_,he.2.2⟩
      rw [sourceCtmcEmbeddedIndex_next z r u hcur.1,he.2.1]
      rfl

variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E]
  [MeasurableSpace E] [MeasurableSingletonClass E]

/-- Every exact finite run history is observed by its actual final global
step, rather than an assumed jump-history filtration. -/
theorem sourceCtmcRunAtom_measurable_at_boundary (S : SourceMarkovProcess Ω E)
    (x : ℕ → E) (m : ℕ → ℕ) (r : ℕ) :
    MeasurableSet[sourceMarkovProcessFiltration S (sourceCtmcRunBoundary m r)]
      (S.trajectory ⁻¹' sourceCtmcRunAtom x m r) := by
  have he : S.trajectory ⁻¹' sourceCtmcRunAtom x m r =
      ⋂ j : Fin (r+1), {ω | sourceCtmcEmbeddedIndex (S.trajectory ω) j.val =
        (sourceCtmcRunBoundary m j.val : WithTop ℕ)} ∩
          {ω | S.trajectory ω (sourceCtmcRunBoundary m j.val) = x j.val} := by
    ext ω
    simp only [sourceCtmcRunAtom, mem_preimage, mem_ofPred_eq, mem_iInter,mem_inter_iff]
    constructor
    · intro h j
      exact h j.val (by omega)
    · intro h j hj
      exact h ⟨j,by omega⟩
  rw [he]
  apply MeasurableSet.iInter
  intro j
  have hb : sourceCtmcRunBoundary m j.val ≤ sourceCtmcRunBoundary m r :=
    (sourceCtmcRunBoundary_strictMono m).monotone (by omega)
  apply MeasurableSet.inter
  · exact (sourceMarkovProcessFiltration S).mono hb _
      ((sourceCtmcEmbeddedIndex_isStoppingTime S j.val).measurableSet_eq (sourceCtmcRunBoundary m j.val))
  · change MeasurableSet[MeasurableSpace.comap
      (generalPathPrefix S.trajectory (sourceCtmcRunBoundary m r)) MeasurableSpace.pi] _
    rw [MeasurableSpace.measurableSet_comap]
    refine ⟨{a : Fin (sourceCtmcRunBoundary m r+1) → E | a ⟨sourceCtmcRunBoundary m j.val,by omega⟩ = x j.val},
      (measurableSet_singleton _).preimage (measurable_pi_apply _),rfl⟩

end ProSto.Poisson
