import ProSto.Markov.SourceTransitionKernelDefinition

/-!
# The law `CM(E,ν,𝐏)` lives on `F^ℕ`, `F` the charged states (corrected source v2)

Source: `ch-markov.tex` v2, lines 203–204 (after the theorem
"Caractérisation par loi initiale et noyau de transition", lines 191–201,
where `𝐏(x,y) = ℙ(X_{n+1}=y | X_n=x)` is only defined for `ℙ(X_n=x) > 0`):

> Autrement dit, chaque couple `(ν,𝐏)` définit une unique loi sur `F^ℕ` où
> `F = {x ∈ E : ∃ n ∈ ℕ, ℙ(X_n = x) > 0}`.

Objects are the project's `SourceMarkovProcess` (homogeneous source chain on an
arbitrary sample space, line 191) and its trajectory law
`S.measure.map S.trajectory` (the law `CM(E,ν,𝐏)` of line 199, see
`source_cm_notation`). The existing endpoints already give uniqueness on `E^ℕ`
when the full kernels agree (`source_cm_law_characterization`,
`source_cm_pair_unique_law`). This module adds the v2 refinement:

* the trajectory law is carried by `F^ℕ`;
* it is determined by `ν` and the restriction of `𝐏` to rows `x ∈ F`
  (any other source chain, on any sample space, with the same `ν` and a kernel
  agreeing with `𝐏` on the rows of `F` has the same law);
* it is the image of a unique probability law on `ℕ → F` (the subtype),
  i.e. a unique law on `F^ℕ` in the literal sense.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace ProSto.Markov

universe u w

variable {Ω : Type u} {E : Type*} [MeasurableSpace Ω] [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E]

omit [Countable E] [MeasurableSingletonClass E] in
/-- Line 204: the set `F = {x ∈ E : ∃ n, ℙ(X_n = x) > 0}` of states charged at
some time by the source chain `S`. -/
def sourceChargedStates (S : SourceMarkovProcess Ω E) : Set E :=
  {x | ∃ n, 0 < S.measure {ω | S.trajectory ω n = x}}

/-- Canonical injection `F^ℕ → E^ℕ`. -/
def chargedPathInclusion (F : Set E) : (ℕ → F) → (ℕ → E) := fun w n => (w n : E)

omit [Countable E] [MeasurableSingletonClass E] in
theorem measurable_chargedPathInclusion (F : Set E) : Measurable (chargedPathInclusion F) :=
  measurable_pi_iff.mpr fun n => measurable_subtype_coe.comp (measurable_pi_apply n)

omit [Countable E] [MeasurableSingletonClass E] in
/-- The product σ-algebra on `F^ℕ` is the trace of the product σ-algebra of `E^ℕ`. -/
theorem comap_chargedPathInclusion (F : Set E) :
    MeasurableSpace.comap (chargedPathInclusion F) MeasurableSpace.pi =
      (MeasurableSpace.pi : MeasurableSpace (ℕ → F)) := by
  simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  congr 1
  funext i
  change MeasurableSpace.comap (Subtype.val ∘ fun b : ℕ → F => b i) _ =
    MeasurableSpace.comap (fun b : ℕ → F => b i) (MeasurableSpace.comap Subtype.val _)
  rw [MeasurableSpace.comap_comp]

omit [Countable E] [MeasurableSingletonClass E] in
/-- A law on `F^ℕ` is determined by its image in `E^ℕ`. -/
theorem chargedPath_measure_eq_of_map_eq (F : Set E) (μ₁ μ₂ : Measure (ℕ → F))
    (h : μ₁.map (chargedPathInclusion F) = μ₂.map (chargedPathInclusion F)) : μ₁ = μ₂ := by
  ext s hs
  rw [← comap_chargedPathInclusion F] at hs
  obtain ⟨t, ht, rfl⟩ := hs
  rw [← Measure.map_apply (measurable_chargedPathInclusion F) ht,
    ← Measure.map_apply (measurable_chargedPathInclusion F) ht, h]

/-- Lines 203–204 (corrected source v2): for a source chain `S` with initial law
`ν` and kernel `𝐏`, and `F = {x : ∃ n, ℙ(X_n=x) > 0}`,
1. the trajectory law `CM(E,ν,𝐏)` is carried by `F^ℕ`;
2. it depends only on `ν` and on `𝐏` restricted to the rows of `F`: every source
   chain `R` (on any sample space) with initial law `ν` and a kernel agreeing
   with `𝐏(x,·)` for every `x ∈ F` (arbitrary elsewhere) has the same law;
3. it is the image of a unique probability law on `F^ℕ` (`ℕ → F`). -/
theorem source_cm_law_on_charged_states (S : SourceMarkovProcess Ω E) :
    (S.measure.map S.trajectory) {w : ℕ → E | ∀ n, w n ∈ sourceChargedStates S}ᶜ = 0 ∧
    (∀ (Ω' : Type w) [MeasurableSpace Ω'] (R : SourceMarkovProcess Ω' E),
      R.initialLaw = S.initialLaw →
      (∀ x ∈ sourceChargedStates S, ∀ y, R.transition x y = S.transition x y) →
        R.measure.map R.trajectory = S.measure.map S.trajectory) ∧
    ∃! μF : Measure (ℕ → sourceChargedStates S), IsProbabilityMeasure μF ∧
      μF.map (chargedPathInclusion (sourceChargedStates S)) = S.measure.map S.trajectory := by
  classical
  set F := sourceChargedStates S with hFdef
  have hpos_mem : ∀ n x, S.measure {ω | S.trajectory ω n = x} ≠ 0 → x ∈ F :=
    fun n x h => ⟨n, pos_iff_ne_zero.mpr h⟩
  -- (1) support
  have hsupp : (S.measure.map S.trajectory) {w : ℕ → E | ∀ n, w n ∈ F}ᶜ = 0 := by
    have hset : {w : ℕ → E | ∀ n, w n ∈ F}ᶜ = ⋃ n, ⋃ x : (Fᶜ : Set E), {w : ℕ → E | w n = (x : E)} := by
      ext w
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, Set.mem_iUnion]
      constructor
      · rintro ⟨n, hn⟩; exact ⟨n, ⟨w n, hn⟩, rfl⟩
      · rintro ⟨n, x, hx⟩; exact ⟨n, by rw [hx]; exact x.2⟩
    rw [hset]
    refine measure_iUnion_null fun n => measure_iUnion_null fun x => ?_
    have hs : MeasurableSet {w : ℕ → E | w n = (x : E)} :=
      (measurableSet_singleton (x : E)).preimage (measurable_pi_apply n)
    rw [Measure.map_apply S.measurable_trajectory hs]
    by_contra h
    exact x.2 (hpos_mem n x h)
  refine ⟨hsupp, ?_, ?_⟩
  · -- (2) uniqueness when kernels agree only on `F`
    intro Ω' _ R hν hK
    let K' : E → E → ℝ≥0∞ := fun x y => if x ∈ F then S.transition x y else R.transition x y
    have hK'row : ∀ x, ∑' y, K' x y = 1 := by
      intro x
      by_cases hx : x ∈ F
      · simp only [K', hx, ite_true]; exact S.transition_row_sum x
      · simp only [K', hx, ite_false]; exact R.transition_row_sum x
    let S' : SourceMarkovProcess Ω E :=
      { S with
        transition := K'
        transition_row_sum := hK'row
        markov_conditional := by
          intro n a y hpos
          have hsub : {ω | ∀ i : Fin (n + 1), S.trajectory ω i.val = a i} ⊆
              {ω | S.trajectory ω n = a (Fin.last n)} := fun ω hω => hω (Fin.last n)
          have hmem : a (Fin.last n) ∈ F :=
            hpos_mem n _ fun h0 => hpos (measure_mono_null hsub h0)
          simp only [K', hmem, ite_true]
          exact S.markov_conditional n a y hpos }
    let R' : SourceMarkovProcess Ω' E :=
      { R with
        initialLaw := S.initialLaw
        initialLaw_sum := S.initialLaw_sum
        initial_atom := fun z => (R.initial_atom z).trans (congrFun hν z)
        transition := K'
        transition_row_sum := hK'row
        markov_conditional := by
          intro n a y hpos
          by_cases hmem : a (Fin.last n) ∈ F
          · simp only [K', hmem, ite_true]
            rw [← hK _ hmem y]
            exact R.markov_conditional n a y hpos
          · simp only [K', hmem, ite_false]
            exact R.markov_conditional n a y hpos }
    exact sourceMarkovProcess_law_unique R' S' rfl rfl
  · -- (3) unique law on `F^ℕ`
    have hFne : F.Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      have h0 : ∀ z, S.initialLaw z = 0 := by
        intro z
        rw [← S.initial_atom z]
        by_contra h
        have := hpos_mem 0 z h
        rw [hne] at this
        exact this
      have := S.initialLaw_sum
      simp [h0] at this
    obtain ⟨x₀, hx₀⟩ := hFne
    let ρ : (ℕ → E) → (ℕ → F) := fun w n => if h : w n ∈ F then ⟨w n, h⟩ else ⟨x₀, hx₀⟩
    have hρ : Measurable ρ :=
      measurable_pi_iff.mpr fun n =>
        (measurable_of_countable (fun e : E =>
          if h : e ∈ F then (⟨e, h⟩ : F) else ⟨x₀, hx₀⟩)).comp (measurable_pi_apply n)
    let _ := S.probability
    have hprobE : IsProbabilityMeasure (S.measure.map S.trajectory) :=
      (Measure.isProbabilityMeasure_map_iff S.measurable_trajectory.aemeasurable).mpr
        inferInstance
    refine ⟨(S.measure.map S.trajectory).map ρ, ⟨?_, ?_⟩, ?_⟩
    · exact (Measure.isProbabilityMeasure_map_iff hρ.aemeasurable).mpr hprobE
    · rw [Measure.map_map (measurable_chargedPathInclusion F) hρ]
      conv_rhs => rw [← Measure.map_id (μ := S.measure.map S.trajectory)]
      apply Measure.map_congr
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null ?_ hsupp
      intro w hw hall
      apply hw
      funext n
      simp [ρ, chargedPathInclusion, hall n]
    · rintro μ ⟨_, hμ⟩
      apply chargedPath_measure_eq_of_map_eq F
      rw [hμ, Measure.map_map (measurable_chargedPathInclusion F) hρ]
      conv_lhs => rw [← Measure.map_id (μ := S.measure.map S.trajectory)]
      apply Measure.map_congr
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null ?_ hsupp
      intro w hw hall
      apply hw
      funext n
      simp [ρ, chargedPathInclusion, hall n]

end ProSto.Markov
