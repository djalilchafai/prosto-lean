import ProSto.Markov.AbsorptionWeakMarkovPathLaw
import ProSto.Markov.SourceMarkovProcessLawTransfer

/-! A source-chain bridge for the actual Ionescu–Tulcea absorption path law.
Source: ch-markov.tex, primitive CM definition and abs (1223–1280).
The existing conditional-distribution theorem is evaluated at each positive
history atom to derive the primitive conditional ratio. No path-law,
conditional or prefix-product contract is a caller input. -/
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]

/-- The actual initial coordinate law of the legacy IT construction. -/
theorem absorptionSource_initial_map (K : E → E → ℝ≥0∞)
    (hrow : ∀ x, ∑' y, K x y=1) (x : E) :
    (homogeneousMarkovPathMeasure K hrow x).map (fun ω=>ω 0)=Measure.dirac x := by
  have hp := homogeneousMarkovPathMeasure_prefix K hrow x 0
  rw [Kernel.partialTraj_self, Measure.id_comp] at hp
  let e := MeasurableEquiv.piUnique (fun _ : Finset.Iic 0=>E)
  have h := congrArg (fun ρ : Measure (Finset.Iic 0→E)=>ρ.map e) hp
  rw [Measure.map_map e.measurable (Preorder.measurable_frestrictLe 0),
    Measure.map_map e.measurable e.symm.measurable] at h
  have hd : ((default : Finset.Iic 0) : ℕ)=0 :=
    le_antisymm (Finset.mem_Iic.mp (default : Finset.Iic 0).property) (Nat.zero_le _)
  simpa [e, Function.comp_def, hd] using h

/-- The initial atom formula, with exactly the source δ_x mass function. -/
theorem absorptionSource_initial_atom (K : E → E → ℝ≥0∞)
    (hrow : ∀ x, ∑' y, K x y=1) (x z : E) :
    homogeneousMarkovPathMeasure K hrow x {ω | ω 0=z}=constructCmPointInitialLaw x z := by
  classical
  have h := congrArg (fun ρ : Measure E=>ρ {z}) (absorptionSource_initial_map K hrow x)
  rw [Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton z)] at h
  change homogeneousMarkovPathMeasure K hrow x {ω | ω 0=z}=(Measure.dirac x) {z} at h
  rw [h]
  simp [constructCmPointInitialLaw, Pi.single_apply, eq_comm]

/-- The actual primitive one-step source rule, derived by evaluating the
legacy conditional law at a positive finite-history atom. -/
theorem absorptionSource_markov_conditional (K : E → E → ℝ≥0∞)
    (hrow : ∀ x, ∑' y, K x y=1) (x : E)
    (n : ℕ) (a : Fin (n+1)→E) (y : E)
    (hpos : homogeneousMarkovPathMeasure K hrow x (pathHistoryCylinder n a) ≠ 0) :
    homogeneousMarkovPathMeasure K hrow x (sourceHistoryNextEvent n a y) /
      homogeneousMarkovPathMeasure K hrow x (pathHistoryCylinder n a) = K (a (Fin.last n)) y := by
  classical
  let : Nonempty E := ⟨x⟩
  let μ := homogeneousMarkovPathMeasure K hrow x
  let b : Finset.Iic n→E := fun i=>a ⟨i.val, by have := Finset.mem_Iic.mp i.property; omega⟩
  have hh : (Preorder.frestrictLe n) ⁻¹' ({b} : Set (Finset.Iic n→E))=pathHistoryCylinder n a := by
    ext ω
    change (Preorder.frestrictLe n ω=b) ↔ ∀ i : Fin (n+1), ω i.val=a i
    constructor
    · intro he i
      exact congrFun he ⟨i.val, Finset.mem_Iic.mpr (by omega)⟩
    · intro he
      funext i
      exact he ⟨i.val, by have := Finset.mem_Iic.mp i.property; omega⟩
  have hmass : μ.map (Preorder.frestrictLe n) {b}=μ (pathHistoryCylinder n a) := by
    rw [Measure.map_apply (Preorder.measurable_frestrictLe n) (measurableSet_singleton b),hh]
  have hbpos : μ.map (Preorder.frestrictLe n) {b} ≠ 0 := by rw [hmass]; exact hpos
  have hk := (ae_iff_of_countable.mp (condDistrib_homogeneousMarkovPathMeasure K hrow x n)) b hbpos
  have hc := condDistrib_apply_of_ne_zero (μ:=μ)
    (X:=(Preorder.frestrictLe n : (ℕ→E)→Finset.Iic n→E)) (Y:=fun ω : ℕ→E=>ω (n+1))
    (Preorder.measurable_frestrictLe n)
    (measurable_pi_apply (n+1)) b hbpos ({y} : Set E)
  rw [hk] at hc
  have hs : homogeneousStepKernel K n b {y}=K (a (Fin.last n)) y := by
    change transitionRowMeasure K (a (Fin.last n)) {y}=K (a (Fin.last n)) y
    rw [transitionRowMeasure, Measure.sum_apply _ (measurableSet_singleton y)]
    simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply]
    rw [tsum_eq_single y]
    · simp
    · intro z hz
      simp [hz]
  have hj : μ.map (fun ω=>(Preorder.frestrictLe n ω,ω (n+1))) ({b}×ˢ{y})=
      μ (sourceHistoryNextEvent n a y) := by
    rw [Measure.map_apply ((Preorder.measurable_frestrictLe n).prodMk (measurable_pi_apply (n+1)))
      ((measurableSet_singleton b).prod (measurableSet_singleton y))]
    congr 1
    change ((Preorder.frestrictLe n : (ℕ→E)→Finset.Iic n→E) ⁻¹' {b}) ∩ {ω | ω (n+1)=y}=sourceHistoryNextEvent n a y
    rw [hh]
    rfl
  rw [hs,hmass,hj] at hc
  simpa only [div_eq_mul_inv,mul_comm] using hc.symm

/-- Actual primitive homogeneous source path law for the IT measure. -/
def absorptionSourcePathLaw (K : E → E → ℝ≥0∞)
    (hrow : ∀ x, ∑' y, K x y=1) (x : E) : SourceHomogeneousMarkovPathLaw (E:=E) where
  measure := homogeneousMarkovPathMeasure K hrow x
  probability := inferInstance
  initialLaw := constructCmPointInitialLaw x
  initialLaw_sum := constructCmPointInitialLaw_sum x
  transition := K
  transition_row_sum := hrow
  initial_atom := absorptionSource_initial_atom K hrow x
  markov_conditional := absorptionSource_markov_conditional K hrow x

/-- The coordinate process under the actual IT measure is a genuine source
chain, with no supplied inhabitance or default state beyond its initial x. -/
def absorptionSourceProcess (K : E → E → ℝ≥0∞)
    (hrow : ∀ x, ∑' y, K x y=1) (x : E) : SourceMarkovProcess (ℕ→E) E :=
  sourceMarkovProcess_of_trajectory_law (homogeneousMarkovPathMeasure K hrow x)
    inferInstance id measurable_id (absorptionSourcePathLaw K hrow x) (by simp [absorptionSourcePathLaw])

/-- Every original source process with δ_x,K has this actual IT trajectory
law, on arbitrary original Ω. This is derived by accepted source uniqueness. -/
theorem sourceMarkovProcess_map_eq_homogeneousMarkovPathMeasure
    {Ω : Type*} [MeasurableSpace Ω] (S : SourceMarkovProcess Ω E)
    (K : E → E → ℝ≥0∞) (hrow : ∀ x, ∑' y, K x y=1) (x : E)
    (hν : S.initialLaw=constructCmPointInitialLaw x) (hK : S.transition=K) :
    Measure.map S.trajectory S.measure=homogeneousMarkovPathMeasure K hrow x := by
  have h := sourceMarkovProcess_law_unique S (absorptionSourceProcess K hrow x) hν hK
  simpa [absorptionSourceProcess, sourceMarkovProcess_of_trajectory_law] using h

end ProSto.Markov
