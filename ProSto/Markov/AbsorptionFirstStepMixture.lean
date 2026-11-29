import ProSto.Markov.AbsorptionFiniteHittingRecurrencePath
import ProSto.Markov.AbsorptionFiniteHorizonRecurrence

/-!
# First-step mixture for finite hitting events

This module performs the source's first-step mixture after the finite suffix
identity: compose the first transition with the remaining path, then sum over
its countable state space.
-/

open MeasureTheory ProbabilityTheory
open Classical
open scoped ENNReal

namespace ProSto.Markov

variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]

/-- The state at time one of the first finite trajectory segment. -/
def firstStepState (p : Π _i : Finset.Iic 1, E) : E :=
  p ⟨1, Finset.mem_Iic.mpr le_rfl⟩

@[fun_prop] theorem measurable_firstStepState : Measurable (firstStepState (E := E)) :=
  measurable_of_countable _

/-- The first prefix has the prescribed initial state and its endpoint has row
law `K x ·`. -/
theorem firstPrefix_map_endpoint
    (K : E → E → ℝ≥0∞) (hrow : ∀ x, ∑' y, K x y = 1) (x : E) :
    Measure.map (firstStepState (E := E))
      (Kernel.partialTraj (X := fun _ : ℕ => E) (homogeneousStepKernel K)
        0 1 (fun _ => x)) = transitionRowMeasure K x := by
  let : ∀ k, IsMarkovKernel (homogeneousStepKernel K k) :=
    fun k => homogeneousStepKernel_isMarkov K hrow k
  have h := congrArg (fun κ => κ (fun _ => x))
    (Kernel.map_partialTraj_succ_self
      (X := fun _ : ℕ => E) (κ := homogeneousStepKernel K) 0)
  rw [Kernel.map_apply _ (by fun_prop)] at h
  change Measure.map (fun p : Π i : Finset.Iic 1, E =>
      p ⟨1, Finset.mem_Iic.mpr le_rfl⟩)
      (Kernel.partialTraj (X := fun _ : ℕ => E) (homogeneousStepKernel K)
        0 1 (fun _ => x)) = transitionRowMeasure K x
  exact h

/-- Integrating a function of the first new state against the one-step prefix
law is the source's sum over the transition row. -/
theorem lintegral_firstPrefix_eq_tsum
    (K : E → E → ℝ≥0∞) (hrow : ∀ x, ∑' y, K x y = 1) (x : E)
    (f : E → ℝ≥0∞) :
    ∫⁻ p, f (firstStepState (E := E) p) ∂
        Kernel.partialTraj (X := fun _ : ℕ => E) (homogeneousStepKernel K)
          0 1 (fun _ => x) = ∑' y, K x y * f y := by
  rw [← MeasureTheory.lintegral_map (measurable_of_countable f)
    measurable_firstStepState, firstPrefix_map_endpoint K hrow x]
  simp [transitionRowMeasure, MeasureTheory.lintegral_sum_measure]

/-- The initial state of a one-step prefix is fixed almost everywhere. -/
theorem firstPrefix_initialState_ae
    (K : E → E → ℝ≥0∞) (hrow : ∀ x, ∑' y, K x y = 1) (x : E) :
    ∀ᵐ p ∂Kernel.partialTraj (X := fun _ : ℕ => E) (homogeneousStepKernel K)
      0 1 (fun _ => x),
      p ⟨0, Finset.mem_Iic.mpr (by omega)⟩ = x := by
  let μ := Kernel.partialTraj (X := fun _ : ℕ => E) (homogeneousStepKernel K)
    0 1 (fun _ => x)
  let pref : (Π i : Finset.Iic 1, E) → Π i : Finset.Iic 0, E :=
    Preorder.frestrictLe₂ (π := fun _ : ℕ => E) (show 0 ≤ 1 by omega)
  let constx : Π i : Finset.Iic 0, E := fun _ => x
  let : ∀ k, IsMarkovKernel (homogeneousStepKernel K k) :=
    fun k => homogeneousStepKernel_isMarkov K hrow k
  have hmarg : μ.map pref = Measure.dirac constx := by
    dsimp [μ, pref, constx]
    rw [← Kernel.map_apply _ (by fun_prop), Kernel.partialTraj_map_frestrictLe₂]
    simp [Kernel.partialTraj_self, Kernel.id_apply]
  have hpref : Measurable pref := by dsimp [pref]; fun_prop
  have hEq : μ {p | pref p = constx} = 1 := by
    calc
      μ {p | pref p = constx} = μ (pref ⁻¹' ({constx} : Set (Π i : Finset.Iic 0, E))) := by
        congr 1
      _ = (μ.map pref) {constx} := (Measure.map_apply hpref (measurableSet_singleton _)).symm
      _ = 1 := by rw [hmarg]; simp
  have hNe : μ {p | pref p ≠ constx} = 0 := by
    have hCompl : {p | pref p ≠ constx} = {p | pref p = constx}ᶜ := by ext; simp
    rw [hCompl, measure_compl]
    · rw [hEq]; simp
    · exact (measurableSet_singleton constx).preimage hpref
    · exact measure_ne_top μ {p | pref p = constx}
  rw [ae_iff]
  have hset : {p | pref p ≠ constx} =
      {p | p ⟨0, Finset.mem_Iic.mpr (by omega)⟩ ≠ x} := by
    ext p
    have hfun : pref p = constx ↔ p ⟨0, Finset.mem_Iic.mpr (by omega)⟩ = x := by
      constructor
      · intro h
        have hz := congrFun h ⟨0, Finset.mem_Iic.mpr (by omega)⟩
        simpa [pref, constx] using hz
      · intro h
        funext i
        have hi : i = ⟨0, Finset.mem_Iic.mpr (by omega)⟩ := by
          apply Subtype.ext
          have hib := Finset.mem_Iic.mp i.2
          exact Nat.eq_zero_of_le_zero hib
        simpa [pref, constx, hi] using h
    simp only [Set.mem_ofPred_eq, Ne, not_iff_not]
    exact hfun
  rw [← hset]
  exact hNe

/-- Mixing the suffix identity over the first transition gives the genuine
finite-horizon recurrence for the path-prefix hitting event. -/
theorem finitePrefixHittingProbability_step
    (K : E → E → ℝ≥0∞) (hrow : ∀ x, ∑' y, K x y = 1)
    (F : Set E) (hF : MeasurableSet F) (x : E) (hx : x ∉ F) (n : ℕ) :
    finitePrefixHittingProbability K F (n + 1) x =
      ∑' y, K x y * finitePrefixHittingProbability K F n y := by
  let : ∀ k, IsMarkovKernel (homogeneousStepKernel K k) :=
    fun k => homogeneousStepKernel_isMarkov K hrow k
  let μ := Kernel.partialTraj (X := fun _ : ℕ => E) (homogeneousStepKernel K)
    0 1 (fun _ => x)
  let p : (Π i : Finset.Iic 1, E) → ℝ≥0∞ := fun h =>
    Kernel.partialTraj (X := fun _ : ℕ => E) (homogeneousStepKernel K)
      1 (n + 1) h (finitePrefixHitSet (n + 1) F)
  let q : (Π i : Finset.Iic 1, E) → ℝ≥0∞ := fun h =>
    finitePrefixHittingProbability K F n (firstStepState h)
  have hAE : p =ᵐ[μ] q := by
    filter_upwards [firstPrefix_initialState_ae K hrow x] with h h0
    have hh : h = initialTwoHistory x (firstStepState h) := by
      funext i
      by_cases hi : i.1 = 0
      · have hiEq : i = ⟨0, Finset.mem_Iic.mpr (by omega)⟩ := Subtype.ext hi
        rw [hiEq]
        simp [initialTwoHistory, h0]
      · have hi1 : i.1 = 1 := by
          have hib := Finset.mem_Iic.mp i.2
          omega
        have hiEq : i = ⟨1, Finset.mem_Iic.mpr (by omega)⟩ := Subtype.ext hi1
        rw [hiEq]
        simp [initialTwoHistory, firstStepState]
    dsimp [p, q, finitePrefixHittingProbability]
    rw [hh]
    exact suffixHitMass_eq_finitePrefixHittingProbability K hrow F hF x
      (firstStepState h) hx n
  have hcomp := congrArg (fun κ => κ (fun _ => x))
    (Kernel.partialTraj_comp_partialTraj
      (X := fun _ : ℕ => E) (κ := homogeneousStepKernel K)
      (show 0 ≤ 1 by omega) (show 1 ≤ n + 1 by omega))
  change Kernel.partialTraj (X := fun _ : ℕ => E) (homogeneousStepKernel K)
    0 (n + 1) (fun _ => x) (finitePrefixHitSet (n + 1) F) = _
  rw [← hcomp]
  rw [Kernel.comp_apply, Measure.bind_apply
    (measurableSet_finitePrefixHitSet (n + 1) hF) (by fun_prop)]
  rw [MeasureTheory.lintegral_congr_ae hAE]
  exact lintegral_firstPrefix_eq_tsum K hrow x
    (fun y => finitePrefixHittingProbability K F n y)

/-- The initial coordinate remains equal to the starting state under every
finite trajectory law. -/
theorem partialTraj_initialState_ae
    (K : E → E → ℝ≥0∞) (hrow : ∀ x, ∑' y, K x y = 1)
    (n : ℕ) (x : E) :
    ∀ᵐ h ∂Kernel.partialTraj (X := fun _ : ℕ => E) (homogeneousStepKernel K)
      0 n (fun _ => x),
      h ⟨0, Finset.mem_Iic.mpr (by omega)⟩ = x := by
  let μ := Kernel.partialTraj (X := fun _ : ℕ => E) (homogeneousStepKernel K)
    0 n (fun _ => x)
  let pref : (Π i : Finset.Iic n, E) → Π i : Finset.Iic 0, E :=
    Preorder.frestrictLe₂ (π := fun _ : ℕ => E) (show 0 ≤ n by omega)
  let constx : Π i : Finset.Iic 0, E := fun _ => x
  let : ∀ k, IsMarkovKernel (homogeneousStepKernel K k) :=
    fun k => homogeneousStepKernel_isMarkov K hrow k
  have hmarg : μ.map pref = Measure.dirac constx := by
    dsimp [μ, pref, constx]
    rw [← Kernel.map_apply _ (by fun_prop), Kernel.partialTraj_map_frestrictLe₂]
    simp [Kernel.partialTraj_self, Kernel.id_apply]
  have hpref : Measurable pref := by dsimp [pref]; fun_prop
  have hEq : μ {h | pref h = constx} = 1 := by
    calc
      μ {h | pref h = constx} = μ (pref ⁻¹' ({constx} : Set (Π i : Finset.Iic 0, E))) := by
        congr 1
      _ = (μ.map pref) {constx} := (Measure.map_apply hpref (measurableSet_singleton _)).symm
      _ = 1 := by rw [hmarg]; simp
  have hNe : μ {h | pref h ≠ constx} = 0 := by
    have hCompl : {h | pref h ≠ constx} = {h | pref h = constx}ᶜ := by ext; simp
    rw [hCompl, measure_compl]
    · rw [hEq]; simp
    · exact (measurableSet_singleton constx).preimage hpref
    · exact measure_ne_top μ {h | pref h = constx}
  rw [ae_iff]
  have hset : {h | pref h ≠ constx} =
      {h | h ⟨0, Finset.mem_Iic.mpr (by omega)⟩ ≠ x} := by
    ext h
    have hfun : pref h = constx ↔ h ⟨0, Finset.mem_Iic.mpr (by omega)⟩ = x := by
      constructor
      · intro hh
        have hz := congrFun hh ⟨0, Finset.mem_Iic.mpr (by omega)⟩
        simpa [pref, constx] using hz
      · intro hx
        funext i
        have hi : i = ⟨0, Finset.mem_Iic.mpr (by omega)⟩ := by
          apply Subtype.ext
          exact Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp i.2)
        simpa [pref, constx, hi] using hx
    simp only [Set.mem_ofPred_eq, Ne, not_iff_not]
    exact hfun
  rw [← hset]
  simpa [μ, pref, constx] using hNe

/-- If the initial state belongs to the target, the finite hitting event has
probability one at every horizon. -/
theorem finitePrefixHittingProbability_onTarget
    (K : E → E → ℝ≥0∞) (hrow : ∀ x, ∑' y, K x y = 1)
    (F : Set E) (_hF : MeasurableSet F) (n : ℕ) (x : E) (hx : x ∈ F) :
    finitePrefixHittingProbability K F n x = 1 := by
  let μ := Kernel.partialTraj (X := fun _ : ℕ => E) (homogeneousStepKernel K)
    0 n (fun _ => x)
  let : ∀ k, IsMarkovKernel (homogeneousStepKernel K k) :=
    fun k => homogeneousStepKernel_isMarkov K hrow k
  have hhit : ∀ᵐ h ∂μ, h ∈ finitePrefixHitSet n F := by
    filter_upwards [partialTraj_initialState_ae K hrow n x] with h h0
    refine ⟨⟨0, Finset.mem_Iic.mpr (by omega)⟩, ?_⟩
    simpa [h0] using hx
  have hset : finitePrefixHitSet n F =ᵐ[μ] Set.univ := by
    filter_upwards [hhit] with h hh
    simp [hh]
  change μ (finitePrefixHitSet n F) = 1
  rw [measure_congr hset]
  simp [μ]

/-- At horizon zero the event is exactly the initial state being in the target. -/
theorem finitePrefixHittingProbability_atZero
    (K : E → E → ℝ≥0∞) (hrow : ∀ x, ∑' y, K x y = 1)
    (F : Set E) (hF : MeasurableSet F) (x : E) :
    finitePrefixHittingProbability K F 0 x = if x ∈ F then 1 else 0 := by
  classical
  by_cases hx : x ∈ F
  · rw [finitePrefixHittingProbability_onTarget K hrow F hF 0 x hx]
    simp [hx]
  · simp [finitePrefixHittingProbability, finitePrefixHitSet, hx,
      Kernel.partialTraj_self, Kernel.id_apply]

/-- The path-space finite hitting probability is the canonical recursive
`FiniteHittingProbability` value used in the minimality argument. -/
theorem finitePrefixHittingProbability_eq_finiteHittingRecurrence
    (K : E → E → ℝ≥0∞) (hrow : ∀ x, ∑' y, K x y = 1)
    (F : Set E) (hF : MeasurableSet F) :
    ∀ n x, finitePrefixHittingProbability K F n x =
      finiteHittingRecurrence K F n x := by
  intro n
  induction n with
  | zero =>
      intro x
      rw [finitePrefixHittingProbability_atZero K hrow F hF x]
      simp [finiteHittingRecurrence]
  | succ n ih =>
      intro x
      by_cases hx : x ∈ F
      · rw [finitePrefixHittingProbability_onTarget K hrow F hF (n + 1) x hx]
        exact (finiteHittingRecurrence_onTarget K F (n + 1) x hx).symm
      · rw [finitePrefixHittingProbability_step K hrow F hF x hx n]
        rw [finiteHittingRecurrence_step K F n x hx]
        congr 1
        funext y
        rw [ih y]

/-- The course's actual path-space probability `Pˣ(T_F ≤ n)` is the canonical
finite-horizon recursive value. -/
theorem homogeneousMarkovPathMeasure_hitEvent_eq_finiteHittingRecurrence
    (K : E → E → ℝ≥0∞) (hrow : ∀ x, ∑' y, K x y = 1)
    (F : Set E) (hF : MeasurableSet F) (x : E) (n : ℕ) :
    homogeneousMarkovPathMeasure K hrow x (pathHitSet n F) =
      finiteHittingRecurrence K F n x := by
  rw [homogeneousMarkovPathMeasure_hitEvent_eq_prefixKernel K hrow x n hF]
  change (Kernel.partialTraj (X := fun _ : ℕ => E) (homogeneousStepKernel K)
      0 n ∘ₘ Measure.map (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => E)).symm
        (Measure.dirac x)) (finitePrefixHitSet n F) = _
  rw [Measure.map_dirac]
  calc
    (Kernel.partialTraj (X := fun _ : ℕ => E) (homogeneousStepKernel K)
      0 n ∘ₘ Measure.dirac (fun _ => x)) (finitePrefixHitSet n F) =
        finitePrefixHittingProbability K F n x := by
          rw [Measure.bind_apply (measurableSet_finitePrefixHitSet n hF) (by fun_prop)]
          simp [finitePrefixHittingProbability, MeasureTheory.lintegral_dirac]
    _ = finiteHittingRecurrence K F n x :=
      finitePrefixHittingProbability_eq_finiteHittingRecurrence K hrow F hF n x

end ProSto.Markov
