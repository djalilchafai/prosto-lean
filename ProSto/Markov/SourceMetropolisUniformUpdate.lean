import ProSto.Markov.SourceMetropolisAcceptanceAndThinning
import ProSto.Markov.ReversibilitySourceRowMeasure
import ProSto.Markov.PeriodSourceTheorem
import ProSto.Markov.SourceReversibleMeasureTheorem
import ProSto.Gaussian.RejectionSamplerUniformCoin

/-! The proposal and strict uniform acceptance test on their original probability space. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
noncomputable section
namespace ProSto.Markov
variable {E Ω : Type*} [Countable E] [DecidableEq E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [MeasurableSpace Ω]

def metropolisCoinAcceptance (m : E → ℝ) (R : E → E → ℝ) (x y : E) : ℝ :=
  if x=y then 1 else mhAcceptance (m x) (m y) (R x y) (R y x)

def metropolisUniformUpdate (m : E → ℝ) (R : E → E → ℝ) (x : E) (y : E) (u : ℝ) : E :=
  if u < metropolisCoinAcceptance m R x y then y else x

private lemma prob_eq_of_away (ν κ : Measure E) [IsProbabilityMeasure ν] [IsProbabilityMeasure κ]
    (x : E) (off : ∀ y, y ≠ x → ν {y}=κ {y}) : ν=κ := by
  classical
  apply Measure.ext_of_singleton
  intro y
  by_cases h : y=x
  · subst y
    let A (M : Measure E) := ∑' j : E, if j=x then 0 else M {j}
    have eq (M : Measure E) [IsProbabilityMeasure M] : M {x} + A M = 1 := by
      have split := (ENNReal.tsum_eq_add_tsum_ite (f := fun j => M {j}) x).symm.trans
        (probabilityMeasure_atom_sum M inferInstance)
      convert split using 1
      apply congrArg (M {x} + ·)
      apply tsum_congr
      intro j
      by_cases h : j=x <;> simp [h]
    have same : A ν = A κ := by
      apply tsum_congr
      intro j
      by_cases hj : j=x
      · simp [hj]
      · simp [hj,off j hj]
    have hf : A κ ≠ ⊤ := ne_top_of_le_ne_top (by simp : (1 : ℝ≥0∞) ≠ ⊤)
      ((le_add_self : A κ ≤ κ {x} + A κ).trans (eq κ).le)
    exact (ENNReal.add_left_inj hf).mp ((same ▸ eq ν).trans (eq κ).symm)
  · exact off y h

theorem metropolis_original_uniform_update (m : E → ℝ) (R : E → E → ℝ)
    (positive : ∀ x, 0 < m x) (nr : ∀ x y, 0 ≤ R x y) (rows : ∀ x, ∑' y, R x y = 1)
    (x : E) (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → E) (U : Ω → ℝ)
    (mY : Measurable Y) (mU : Measurable U)
    (proposal : P.map Y = sourceKernelRowMeasure (realKernelENN R) x)
    (coin : P.map U = ProSto.Gaussian.rejectionSamplerUniformLaw) (ind : IndepFun Y U P) :
    let a := metropolisCoinAcceptance m R x
    let Z := fun ω => metropolisUniformUpdate m R x (Y ω) (U ω)
    a x = 1 ∧ (∀ ω, Z ω = if U ω < a (Y ω) then Y ω else x) ∧
    (∀ y, y ≠ x → P {ω | Z ω = y} = P {ω | U ω < a (Y ω) ∧ Y ω = y} ∧
      P {ω | U ω < a (Y ω) ∧ Y ω = y} = ENNReal.ofReal (a y) * ENNReal.ofReal (R x y) ∧
      ENNReal.ofReal (a y) * ENNReal.ofReal (R x y) = ENNReal.ofReal (mhHastingsEntry m R x y)) ∧
    P.map Z = sourceKernelRowMeasure (realKernelENN (mhHastingsEntry m R)) x := by
  intro a Z
  have mZ : Measurable Z :=
    Measurable.ite (measurableSet_lt mU ((measurable_of_countable a).comp mY)) mY measurable_const
  have calcOff (y : E) (hy : y ≠ x) :
      P {ω | Z ω = y} = P {ω | U ω < a (Y ω) ∧ Y ω = y} ∧
      P {ω | U ω < a (Y ω) ∧ Y ω = y} = ENNReal.ofReal (a y) * ENNReal.ofReal (R x y) ∧
      ENNReal.ofReal (a y) * ENNReal.ofReal (R x y) = ENNReal.ofReal (mhHastingsEntry m R x y) := by
    have ev : {ω | Z ω = y} = {ω | U ω < a (Y ω) ∧ Y ω = y} := by
      ext ω
      change (if U ω < a (Y ω) then Y ω else x) = y ↔ _
      by_cases h : U ω < a (Y ω) <;> simp [h,Ne.symm hy]
    have event : {ω | U ω < a (Y ω) ∧ Y ω = y} = Y ⁻¹' {y} ∩ U ⁻¹' Iio (a y) := by
      ext ω
      simp only [mem_ofPred_eq,mem_inter_iff,mem_preimage,mem_singleton_iff,mem_Iio]
      constructor <;> rintro ⟨h,k⟩ <;> simp_all
    have ab : 0 ≤ a y ∧ a y ≤ 1 := by
      simpa [a,metropolisCoinAcceptance,Ne.symm hy,mhAcceptance,metropolisAcceptance] using
        metropolisAcceptance_bounds (m x) (m y) (R x y) (R y x) (positive x) (positive y).le (nr _ _) (nr _ _)
    refine ⟨congrArg P ev,?_,?_⟩
    · rw [event,ind.measure_inter_preimage_eq_mul {y} (Iio (a y)) (measurableSet_singleton _) measurableSet_Iio,
        ←Measure.map_apply mY (measurableSet_singleton y),proposal,sourceKernelRowMeasure_singleton,
        ←Measure.map_apply mU measurableSet_Iio,coin,
        ProSto.Gaussian.rejectionSampler_uniform_threshold _ ab.1 ab.2,mul_comm]
      rfl
    · simp [a,metropolisCoinAcceptance,Ne.symm hy,mhHastingsEntry,ENNReal.ofReal_mul (nr x y),mul_comm]
  refine ⟨by simp [a,metropolisCoinAcceptance],fun _ => rfl,calcOff,?_⟩
  let K := mhHastingsEntry m R
  have row := mhHastingsEntry_stochastic_row m R positive nr rows
  let : IsProbabilityMeasure (sourceKernelRowMeasure (realKernelENN K) x) :=
    sourceKernelRowMeasure_probability _ (sourcePeriodENN_rows K (fun z => (row z).1) (fun z => (row z).2.2)) x
  let : IsProbabilityMeasure (P.map Z) := (Measure.isProbabilityMeasure_map_iff mZ.aemeasurable).mpr inferInstance
  apply prob_eq_of_away _ _ x
  intro y hy
  rw [Measure.map_apply mZ (measurableSet_singleton _),sourceKernelRowMeasure_singleton]
  exact (calcOff y hy).1.trans ((calcOff y hy).2.1.trans (calcOff y hy).2.2)

/-- Repeating the update with a fresh proposal and coin at each observed history
gives the entire Markov process, including its initial and transition laws. -/
theorem successive_metropolis_uniform_updates (m : E → ℝ) (R : E → E → ℝ)
    (positive : ∀ x, 0 < m x) (nr : ∀ x y, 0 ≤ R x y) (rows : ∀ x, ∑' y, R x y = 1)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℕ → E) (mx : Measurable X)
    (Y : ℕ → Ω → E) (U : ℕ → Ω → ℝ) (mY : ∀ n, Measurable (Y n)) (mU : ∀ n, Measurable (U n))
    (update : ∀ n ω, X ω (n+1) = metropolisUniformUpdate m R (X ω n) (Y n ω) (U n ω))
    (fresh : ∀ n (a : Fin (n+1) → E), let H := {ω | ∀ i, X ω i.val = a i}
      P H ≠ 0 → (P[|H]).map (Y n) = sourceKernelRowMeasure (realKernelENN R) (a (Fin.last n)) ∧
        (P[|H]).map (U n) = ProSto.Gaussian.rejectionSamplerUniformLaw ∧ IndepFun (Y n) (U n) P[|H]) :
    ∃ S : SourceMarkovProcess Ω E, S.measure = P ∧ S.trajectory = X ∧
      S.transition = realKernelENN (mhHastingsEntry m R) := by
  have mc n := (measurable_pi_apply n).comp mx
  let ν := P.map fun ω => X ω 0
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff (mc 0).aemeasurable).mpr inferInstance
  have row := mhHastingsEntry_stochastic_row m R positive nr rows
  refine ⟨{
    measure := P
    probability := inferInstance
    trajectory := X
    measurable_trajectory := mx
    initialLaw := fun x => ν {x}
    initialLaw_sum := probabilityMeasure_atom_sum ν inferInstance
    transition := realKernelENN (mhHastingsEntry m R)
    transition_row_sum := sourcePeriodENN_rows _ (fun x => (row x).1) (fun x => (row x).2.2)
    initial_atom := fun x => (Measure.map_apply (mc 0) (measurableSet_singleton x)).symm
    markov_conditional := ?_ }, rfl, rfl, rfl⟩
  intro n a y hpos
  let H := {ω | ∀ i : Fin (n+1), X ω i.val = a i}
  have mh : MeasurableSet H := by
    rw [show H = ⋂ i : Fin (n+1), (fun ω => X ω i.val) ⁻¹' {a i} by ext; simp [H]]
    exact MeasurableSet.iInter fun i => (mc i.val) (measurableSet_singleton _)
  let Q := P[|H]
  let : IsProbabilityMeasure Q := cond_isProbabilityMeasure hpos
  obtain ⟨proposal,coin,ind⟩ := fresh n a hpos
  let Z := fun ω => metropolisUniformUpdate m R (a (Fin.last n)) (Y n ω) (U n ω)
  have law := (metropolis_original_uniform_update m R positive nr rows _ Q _ _ (mY n) (mU n)
    proposal coin ind).2.2.2
  have mz : Measurable Z := Measurable.ite
    (measurableSet_lt (mU n) ((measurable_of_countable (metropolisCoinAcceptance m R (a (Fin.last n)))).comp (mY n))) (mY n) measurable_const
  have atY := congrArg (fun M : Measure E => M {y}) law
  change Q.map Z {y} = _ at atY
  rw [Measure.map_apply mz (measurableSet_singleton _),sourceKernelRowMeasure_singleton] at atY
  have agree : H ∩ Z ⁻¹' {y} = {ω | (∀ i : Fin (n+1), X ω i = a i) ∧ X ω (n+1) = y} := by
    ext ω
    constructor
    · rintro ⟨past,z⟩
      change metropolisUniformUpdate m R (a (Fin.last n)) (Y n ω) (U n ω) = y at z
      exact ⟨past,by simpa only [update,show X ω n = a (Fin.last n) from past (Fin.last n)] using z⟩
    · rintro ⟨past,step⟩
      refine ⟨past,?_⟩
      change metropolisUniformUpdate m R (a (Fin.last n)) (Y n ω) (U n ω) = y
      simpa only [update,show X ω n = a (Fin.last n) from past (Fin.last n)] using step
  change (P[|H]) (Z ⁻¹' {y}) = _ at atY
  rw [cond_apply mh,agree,mul_comm,←div_eq_mul_inv] at atY
  exact atY

end ProSto.Markov
