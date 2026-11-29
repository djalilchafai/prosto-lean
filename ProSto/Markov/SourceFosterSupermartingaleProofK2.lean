import ProSto.Markov.FosterFullSourceTheorem
import ProSto.Markov.SourceMarkovActualEdgeSupport
import ProSto.Markov.SourceMarkovStoppedSpace

/-! The printed proof of Foster's criterion, `ch-markov.tex` lines 2098–2141:
reduction to V ≥ 0, the stopped potential Yₙ = V(Xₙ)1_{T*_F ≥ n}, its
conditional drift inequality, the telescoped expectation bound
E^x(T*_F) ≤ ε⁻¹V(x) for x ∉ F and the first-step bound for x ∈ F.
All expectations are lower Lebesgue integrals of nonnegative functions, so
infinite values are kept and no totalized integral is used. The conditional
inequality is stated in its integrated form over every event of the observed
past σ(X₀,…,Xₙ). -/

open MeasureTheory ProbabilityTheory Classical
open scoped ENNReal

set_option linter.unusedSectionVars false

noncomputable section
namespace ProSto.Markov

/-! ### Reduction to a nonnegative potential, lines 2099–2100 -/

section Shift
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

/-- Lines 2099–2100: adding a constant c to V (and to its lower bound) adds c
to the extended row average PV, so (ii) and (iii) are invariant; with c = −b
the potential V − b is nonnegative and (ii), (iii) are equivalent to the
nonnegative conditions P(V−b) < ∞ on F and ε + P(V−b) ≤ V − b on Fᶜ. -/
theorem foster_constant_shift_reduction (K : E → E → ℝ≥0∞) (V : E → ℝ) (b ε : ℝ)
    (hlower : ∀ y, b ≤ V y) (hε : 0 < ε) (x : E) :
    (∀ c : ℝ, sourceFosterExtendedAverage K (fun y => V y + c) (b + c) x =
      sourceFosterExtendedAverage K V b x + (c : EReal)) ∧
    (sourceFosterExtendedAverage K V b x < ⊤ ↔ sourceFosterCenteredAverage K V b x < ⊤) ∧
    (sourceFosterExtendedAverage K V b x ≤ ((V x - ε : ℝ) : EReal) ↔
      ENNReal.ofReal ε + sourceFosterCenteredAverage K V b x ≤ ENNReal.ofReal (V x - b)) := by
  refine ⟨fun c => ?_, ⟨sourceFosterCenteredAverage_lt_top_of_extended_lt_top K V b x, fun h => ?_⟩,
    ⟨sourceFoster_centered_drift K V b ε hε x, fun h => ?_⟩⟩
  · have hc : sourceFosterCenteredAverage K (fun y => V y + c) (b + c) x =
        sourceFosterCenteredAverage K V b x := by
      unfold sourceFosterCenteredAverage
      congr 1; funext y; congr 2; ring
    rw [sourceFosterExtendedAverage, sourceFosterExtendedAverage, hc, EReal.coe_add]
    rw [add_assoc, add_comm (c : EReal), ← add_assoc]
  · rw [sourceFosterExtendedAverage, ← EReal.coe_ennreal_toReal h.ne, ← EReal.coe_add]
    exact EReal.coe_lt_top _
  · have hfin : sourceFosterCenteredAverage K V b x < ⊤ :=
      lt_of_le_of_lt le_add_self (h.trans_lt ENNReal.ofReal_lt_top)
    have hr : ε + (sourceFosterCenteredAverage K V b x).toReal ≤ V x - b := by
      rw [← ENNReal.ofReal_toReal hfin.ne, ← ENNReal.ofReal_add hε.le ENNReal.toReal_nonneg] at h
      exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr (hlower x))).mp h
    rw [sourceFosterExtendedAverage, ← EReal.coe_ennreal_toReal hfin.ne, ← EReal.coe_add]
    exact EReal.coe_le_coe_iff.mpr (by linarith)

/-- Lines 2100–2103: T*_F = inf{n ≥ 1 : Xₙ ∈ F} (none = +∞), and for F finite
nonempty and P irreducible, finiteness of E^x(T*_F) for x ∈ F suffices
(lemma `critrecpos`) for positive recurrence. -/
theorem foster_positive_entrance_time_and_reduction :
    (∀ (F : Set E) (ω : ℕ → E) (t : ℕ), actualFirstPositiveSetHit F ω = some t ↔
      0 < t ∧ ω t ∈ F ∧ ∀ k, 0 < k → k < t → ω k ∉ F) ∧
    (∀ (F : Set E) (ω : ℕ → E), actualFirstPositiveSetHit F ω = none → ∀ n, 0 < n → ω n ∉ F) ∧
    ∀ (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1),
      (∀ x y : E, ∃ n : ℕ, 0 < n ∧ 0 < countableKernelPower K n x y) →
      ∀ F : Set E, F.Finite → F.Nonempty →
      (∀ y ∈ F, canonicalMeanPositiveSetHit K hK F y < ⊤) →
      CanonicalKernelRecurrent K hK ∧ ∀ x : E, canonicalMeanReturnTime K hK x < ⊤ := by
  refine ⟨actualFirstPositiveSetHit_eq_some_iff, fun F ω h => ?_,
    fun K hK hirr F hF hne hm => critrecpos_full_source_theorem K hK hirr F hF hne hm⟩
  have hs := actualFirstPositiveSetHit_spec F ω
  rw [h] at hs
  exact hs

end Shift

/-! ### The stopped potential on an arbitrary chain -/

section Chain
variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

/-- `T*_F ≥ n`: no visit of F at a time k with 0 < k < n. -/
def fosterSurvives (F : Set E) (X : Ω → ℕ → E) (n : ℕ) (ω : Ω) : Prop :=
  ∀ k, 0 < k → k < n → X ω k ∉ F

/-- The stopped potential Yₙ = V(Xₙ) 1_{T*_F ≥ n}. -/
def fosterY (F : Set E) (V : E → ℝ≥0∞) (X : Ω → ℕ → E) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  if fosterSurvives F X n ω then V (X ω n) else 0

omit [MeasurableSpace Ω] [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]
  [DecidableEq E] in
theorem fosterSurvives_iff_hit (F : Set E) (X : Ω → ℕ → E) (n : ℕ) (ω : Ω) :
    fosterSurvives F X n ω ↔ ∀ t, actualFirstPositiveSetHit F (X ω) = some t → n ≤ t := by
  constructor
  · intro h t ht
    obtain ⟨h0, hF, -⟩ := (actualFirstPositiveSetHit_eq_some_iff F (X ω) t).mp ht
    by_contra hlt
    exact h t h0 (by omega) hF
  · intro h k hk hkn hF
    cases ht : actualFirstPositiveSetHit F (X ω) with
    | none =>
      have hs := actualFirstPositiveSetHit_spec F (X ω)
      rw [ht] at hs
      exact hs k hk hF
    | some t =>
      obtain ⟨-, -, hmin⟩ := (actualFirstPositiveSetHit_eq_some_iff F (X ω) t).mp ht
      have := h t ht
      by_cases hkt : k < t
      · exact hmin k hk hkt hF
      · omega

omit [DecidableEq E] in
theorem fosterSurvives_measurable (S : SourceMarkovProcess Ω E) (F : Set E) (m : ℕ) :
    MeasurableSet[sourceMarkovProcessFiltration S m] {ω | fosterSurvives F S.trajectory (m+1) ω} := by
  have hcoord (i : Fin (m+1)) (U : Set E) :
      MeasurableSet[sourceMarkovProcessFiltration S m] {ω | S.trajectory ω i.val ∈ U} := by
    rw [sourceMarkovProcessFiltration_eq_coordinateSigma]
    exact MeasurableSpace.measurableSet_generateFrom ⟨i, U, (Set.to_countable U).measurableSet, rfl⟩
  have he : {ω | fosterSurvives F S.trajectory (m+1) ω} =
      ⋂ i : Fin (m+1), {ω | S.trajectory ω i.val ∈ {z | 0 < i.val → z ∉ F}} := by
    ext ω
    simp only [fosterSurvives, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro h i hi; exact h i.val hi i.isLt
    · intro h k hk hkm; exact h ⟨k, hkm⟩ hk
  rw [he]
  exact MeasurableSet.iInter fun i => hcoord i _

/-- Weak Markov property at time n in integrated form: for every event A of
the observed past σ(X₀,…,Xₙ) and every g ≥ 0,
∫_A g(X_{n+1}) = ∫_A (Pg)(Xₙ). -/
theorem source_past_next_lintegral (S : SourceMarkovProcess Ω E) (n : ℕ) (A : Set Ω)
    (hA : MeasurableSet[sourceMarkovProcessFiltration S n] A) (g : E → ℝ≥0∞) :
    ∫⁻ ω in A, g (S.trajectory ω (n+1)) ∂S.measure =
      ∫⁻ ω in A, (∑' y, S.transition (S.trajectory ω n) y * g y) ∂S.measure := by
  have hAm : MeasurableSet A := (sourceMarkovProcessFiltration S).le n A hA
  let Xn := fun ω => S.trajectory ω n
  let Xs := fun ω => S.trajectory ω (n+1)
  have hXn : Measurable Xn := sourceMarkovProcess_coordinate_measurable S n
  have hXs : Measurable Xs := sourceMarkovProcess_coordinate_measurable S (n+1)
  let Z := fun ω => (Xn ω, Xs ω)
  have hZ : Measurable Z := hXn.prodMk hXs
  have hl : ∫⁻ ω in A, g (Xs ω) ∂S.measure =
      ∑' p : E × E, g p.2 * (S.transition p.1 p.2 * S.measure {ω | ω ∈ A ∧ Xn ω = p.1}) := by
    change ∫⁻ ω, (fun p : E × E => g p.2) (Z ω) ∂(S.measure.restrict A) = _
    rw [← lintegral_map (μ := S.measure.restrict A) (f := fun p : E × E => g p.2)
      (measurable_of_countable _) hZ, lintegral_countable']
    apply tsum_congr
    intro p
    congr 1
    rw [Measure.map_apply hZ (measurableSet_singleton p), Measure.restrict_apply
      (hZ (measurableSet_singleton p))]
    have hs : Z ⁻¹' {p} ∩ A = {ω | ω ∈ A ∧ S.trajectory ω n = p.1 ∧ S.trajectory ω (n+1) = p.2} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Prod.ext_iff,
        Set.mem_ofPred_eq, Z, Xn, Xs]
      tauto
    rw [hs, sourceMarkovProcess_past_next_joint S n A hA p.1 p.2]
  have hr : ∫⁻ ω in A, (∑' y, S.transition (Xn ω) y * g y) ∂S.measure =
      ∑' x, (∑' y, S.transition x y * g y) * S.measure {ω | ω ∈ A ∧ Xn ω = x} := by
    rw [← lintegral_map (measurable_of_countable (fun x => ∑' y, S.transition x y * g y)) hXn,
      lintegral_countable']
    apply tsum_congr
    intro x
    congr 1
    rw [Measure.map_apply hXn (measurableSet_singleton x), Measure.restrict_apply
      (hXn (measurableSet_singleton x))]
    congr 1
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    tauto
  change ∫⁻ ω in A, g (Xs ω) ∂S.measure = ∫⁻ ω in A, (∑' y, S.transition (Xn ω) y * g y) ∂S.measure
  rw [hl, hr, ENNReal.tsum_prod']
  apply tsum_congr
  intro x
  rw [← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro y
  ring

/-- Lines 2104–2106: (iii) is the statement E(V(X_{n+1}) | Xₙ = x) ≤ V(x) − ε
for x ∉ F: the conditional expectation given {Xₙ = x} (of positive
probability) is the row average PV(x), and ε + PV(x) ≤ V(x). -/
theorem foster_drift_conditional_expectation (S : SourceMarkovProcess Ω E) (F : Set E)
    (V : E → ℝ≥0∞) (e : ℝ≥0∞) (hdrift : ∀ x ∉ F, e + ∑' y, S.transition x y * V y ≤ V x)
    (n : ℕ) (x : E) (hx : S.measure {ω | S.trajectory ω n = x} ≠ 0) :
    ∫⁻ ω, V (S.trajectory ω (n+1)) ∂(S.measure[|{ω | S.trajectory ω n = x}]) =
      ∑' y, S.transition x y * V y ∧
    (x ∉ F → e + ∫⁻ ω, V (S.trajectory ω (n+1)) ∂(S.measure[|{ω | S.trajectory ω n = x}]) ≤ V x) := by
  have hA : MeasurableSet[sourceMarkovProcessFiltration S n] {ω | S.trajectory ω n = x} := by
    rw [sourceMarkovProcessFiltration_eq_coordinateSigma]
    exact MeasurableSpace.measurableSet_generateFrom ⟨⟨n, by omega⟩, {x}, measurableSet_singleton x, rfl⟩
  have hfin : S.measure {ω | S.trajectory ω n = x} ≠ ⊤ := by
    have := S.probability; exact measure_ne_top _ _
  have key := source_past_next_lintegral S n _ hA V
  have hconst : ∫⁻ ω in {ω | S.trajectory ω n = x}, (∑' y, S.transition (S.trajectory ω n) y * V y)
      ∂S.measure = (∑' y, S.transition x y * V y) * S.measure {ω | S.trajectory ω n = x} := by
    rw [← lintegral_indicator ((sourceMarkovProcessFiltration S).le n _ hA)]
    have : (Set.indicator {ω | S.trajectory ω n = x}
        (fun ω => ∑' y, S.transition (S.trajectory ω n) y * V y)) =
        Set.indicator {ω | S.trajectory ω n = x} (fun _ => ∑' y, S.transition x y * V y) := by
      funext ω
      by_cases h : S.trajectory ω n = x
      · simp [Set.indicator, h]
      · simp [Set.indicator, h]
    rw [this, lintegral_indicator_const ((sourceMarkovProcessFiltration S).le n _ hA)]
  have hcond : ∫⁻ ω, V (S.trajectory ω (n+1)) ∂(S.measure[|{ω | S.trajectory ω n = x}]) =
      ∑' y, S.transition x y * V y := by
    rw [ProbabilityTheory.cond, lintegral_smul_measure, key, hconst, smul_eq_mul, mul_comm,
      mul_assoc, ENNReal.mul_inv_cancel hx hfin, mul_one]
  exact ⟨hcond, fun hxF => hcond ▸ hdrift x hxF⟩

/-- Lines 2114–2115: on {T*_F > n} one has Xₙ ∉ F (for n ≥ 1; at n = 0 this
is the starting state), and 1_{T*_F>n} V(Xₙ) ≤ Yₙ because V ≥ 0. -/
theorem foster_survival_facts (F : Set E) (V : E → ℝ≥0∞) (X : Ω → ℕ → E) (n : ℕ) (ω : Ω) :
    (fosterSurvives F X (n+1) ω → 0 < n → X ω n ∉ F) ∧
    (if fosterSurvives F X (n+1) ω then V (X ω n) else 0) ≤ fosterY F V X n ω ∧
    fosterY F V X (n+1) ω = (if fosterSurvives F X (n+1) ω then V (X ω (n+1)) else 0) ∧
    fosterY F V X 0 ω = V (X ω 0) := by
  refine ⟨fun h hn => h n hn (by omega), ?_, rfl, ?_⟩
  · unfold fosterY
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (fun k hk hkn => h1 k hk (by omega)) h2
    · exact bot_le
    · exact le_rfl
  · simp [fosterY, fosterSurvives]

/-- Lines 2107–2113: for a chain started outside F (a.s.), for every event A
of σ(X₀,…,Xₙ),
∫_A Y_{n+1} = ∫_{A∩{T*_F>n}} (PV)(Xₙ) and ∫_A Y_{n+1} + ε P(A∩{T*_F>n}) ≤ ∫_A Yₙ,
the integrated form of E^x(Y_{n+1}|X₀,…,Xₙ) ≤ Yₙ − ε 1_{T*_F>n}. -/
theorem foster_stopped_potential_step (S : SourceMarkovProcess Ω E) (F : Set E)
    (V : E → ℝ≥0∞) (e : ℝ≥0∞) (hdrift : ∀ x ∉ F, e + ∑' y, S.transition x y * V y ≤ V x)
    (h0 : ∀ᵐ ω ∂S.measure, S.trajectory ω 0 ∉ F) (n : ℕ) (A : Set Ω)
    (hA : MeasurableSet[sourceMarkovProcessFiltration S n] A) :
    let B := A ∩ {ω | fosterSurvives F S.trajectory (n+1) ω}
    ∫⁻ ω in A, fosterY F V S.trajectory (n+1) ω ∂S.measure =
      ∫⁻ ω in B, (∑' y, S.transition (S.trajectory ω n) y * V y) ∂S.measure ∧
    (∫⁻ ω in A, fosterY F V S.trajectory (n+1) ω ∂S.measure) + e * S.measure B ≤
      ∫⁻ ω in A, fosterY F V S.trajectory n ω ∂S.measure := by
  intro B
  have hsF := fosterSurvives_measurable S F n
  have hB : MeasurableSet[sourceMarkovProcessFiltration S n] B := hA.inter hsF
  have hAm : MeasurableSet A := (sourceMarkovProcessFiltration S).le n A hA
  have hsm : MeasurableSet {ω | fosterSurvives F S.trajectory (n+1) ω} :=
    (sourceMarkovProcessFiltration S).le n _ hsF
  have hBm : MeasurableSet B := hAm.inter hsm
  have h1 : ∫⁻ ω in A, fosterY F V S.trajectory (n+1) ω ∂S.measure =
      ∫⁻ ω in B, V (S.trajectory ω (n+1)) ∂S.measure := by
    have : (fun ω => fosterY F V S.trajectory (n+1) ω) =
        Set.indicator {ω | fosterSurvives F S.trajectory (n+1) ω} (fun ω => V (S.trajectory ω (n+1))) := by
      funext ω; unfold fosterY; by_cases h : fosterSurvives F S.trajectory (n+1) ω <;> simp [h]
    rw [this, lintegral_indicator hsm, Measure.restrict_restrict hsm, Set.inter_comm]
  have h2 := source_past_next_lintegral S n B hB V
  refine ⟨h1.trans h2, ?_⟩
  rw [h1, h2]
  have hpt : ∀ᵐ ω ∂S.measure, ω ∈ B →
      (∑' y, S.transition (S.trajectory ω n) y * V y) + e ≤ V (S.trajectory ω n) := by
    filter_upwards [h0] with ω hω hmem
    have hnF : S.trajectory ω n ∉ F := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact hω
      · exact hmem.2 n hn (by omega)
    rw [add_comm]; exact hdrift _ hnF
  calc (∫⁻ ω in B, (∑' y, S.transition (S.trajectory ω n) y * V y) ∂S.measure) + e * S.measure B
      = ∫⁻ ω in B, ((∑' y, S.transition (S.trajectory ω n) y * V y) + e) ∂S.measure := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, Measure.restrict_apply_univ,
          mul_comm]
    _ ≤ ∫⁻ ω in B, V (S.trajectory ω n) ∂S.measure :=
        setLIntegral_mono_ae ((measurable_of_countable V).comp
          (sourceMarkovProcess_coordinate_measurable S n)).aemeasurable hpt
    _ = ∫⁻ ω in B, fosterY F V S.trajectory n ω ∂S.measure := by
        apply setLIntegral_congr_fun hBm
        intro ω hω
        have : fosterSurvives F S.trajectory n ω := fun k hk hkn => hω.2 k hk (by omega)
        simp [fosterY, this]
    _ ≤ ∫⁻ ω in A, fosterY F V S.trajectory n ω ∂S.measure :=
        lintegral_mono_set Set.inter_subset_left

/-- Lines 2116–2120: taking expectations, E(Y_{n+1}) + ε P(T*_F > n) ≤ E(Yₙ)
(0 ≤ E(Y_{n+1}) is automatic for the nonnegative Y). -/
theorem foster_expectation_step (S : SourceMarkovProcess Ω E) (F : Set E)
    (V : E → ℝ≥0∞) (e : ℝ≥0∞) (hdrift : ∀ x ∉ F, e + ∑' y, S.transition x y * V y ≤ V x)
    (h0 : ∀ᵐ ω ∂S.measure, S.trajectory ω 0 ∉ F) (n : ℕ) :
    (∫⁻ ω, fosterY F V S.trajectory (n+1) ω ∂S.measure) +
        e * S.measure {ω | fosterSurvives F S.trajectory (n+1) ω} ≤
      ∫⁻ ω, fosterY F V S.trajectory n ω ∂S.measure := by
  have h := (foster_stopped_potential_step S F V e hdrift h0 n Set.univ MeasurableSet.univ).2
  simpa only [Measure.restrict_univ, Set.univ_inter] using h

/-- Lines 2121–2124: iterating, E(Y_{n+1}) + ε Σ_{k=0}^{n} P(T*_F > k) ≤ E(Y₀),
hence ε Σ_{k=0}^{n} P(T*_F > k) ≤ E(Y₀). -/
theorem foster_iterated_bound (S : SourceMarkovProcess Ω E) (F : Set E)
    (V : E → ℝ≥0∞) (e : ℝ≥0∞) (hdrift : ∀ x ∉ F, e + ∑' y, S.transition x y * V y ≤ V x)
    (h0 : ∀ᵐ ω ∂S.measure, S.trajectory ω 0 ∉ F) (n : ℕ) :
    (∫⁻ ω, fosterY F V S.trajectory (n+1) ω ∂S.measure) +
        e * ∑ k ∈ Finset.range (n+1), S.measure {ω | fosterSurvives F S.trajectory (k+1) ω} ≤
      ∫⁻ ω, fosterY F V S.trajectory 0 ω ∂S.measure ∧
    e * ∑ k ∈ Finset.range (n+1), S.measure {ω | fosterSurvives F S.trajectory (k+1) ω} ≤
      ∫⁻ ω, fosterY F V S.trajectory 0 ω ∂S.measure := by
  have main : ∀ n, (∫⁻ ω, fosterY F V S.trajectory (n+1) ω ∂S.measure) +
      e * ∑ k ∈ Finset.range (n+1), S.measure {ω | fosterSurvives F S.trajectory (k+1) ω} ≤
      ∫⁻ ω, fosterY F V S.trajectory 0 ω ∂S.measure := by
    intro n
    induction n with
    | zero => simpa using foster_expectation_step S F V e hdrift h0 0
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ← add_assoc, add_right_comm]
      calc _ ≤ (∫⁻ ω, fosterY F V S.trajectory (n+1) ω ∂S.measure) +
            e * ∑ k ∈ Finset.range (n+1), S.measure {ω | fosterSurvives F S.trajectory (k+1) ω} := by
            gcongr
            exact foster_expectation_step S F V e hdrift h0 (n+1)
        _ ≤ _ := ih
  exact ⟨main n, le_trans le_add_self (main n)⟩

omit [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E] [DecidableEq E] in
/-- Lines 2125–2127 (pointwise part): the positive entrance time is the sum
of the indicators of {T*_F > k}, k ≥ 0, with value +∞ when F is never entered. -/
theorem foster_entrance_time_eq_tsum (F : Set E) (X : Ω → ℕ → E) (ω : Ω) :
    optionNatToENNReal (actualFirstPositiveSetHit F (X ω)) =
      ∑' k : ℕ, (if fosterSurvives F X (k+1) ω then 1 else 0) := by
  have hiff (k : ℕ) : fosterSurvives F X (k+1) ω ↔
      ∀ t, actualFirstPositiveSetHit F (X ω) = some t → k < t := by
    rw [fosterSurvives_iff_hit]; rfl
  cases ht : actualFirstPositiveSetHit F (X ω) with
  | none =>
    have : ∀ k, fosterSurvives F X (k+1) ω := fun k => (hiff k).mpr (by simp [ht])
    simp only [this, ite_true]
    rw [ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]
    rfl
  | some t =>
    have : ∀ k, fosterSurvives F X (k+1) ω ↔ k < t := fun k => by rw [hiff k]; simp [ht]
    simp only [this]
    rw [tsum_eq_sum (s := Finset.range t) (fun k hk => by simp at hk; simp; omega)]
    simp only [Finset.sum_boole]
    change (t : ℝ≥0∞) = _
    rw [Finset.filter_true_of_mem (fun k hk => Finset.mem_range.mp hk), Finset.card_range]

/-- Lines 2125–2127: Y₀ = V(X₀) and E(T*_F) = Σ_{k≥0} P(T*_F > k). -/
theorem foster_initial_and_mean_entrance (S : SourceMarkovProcess Ω E) (F : Set E) (V : E → ℝ≥0∞) :
    (∀ ω, fosterY F V S.trajectory 0 ω = V (S.trajectory ω 0)) ∧
    ∫⁻ ω, optionNatToENNReal (actualFirstPositiveSetHit F (S.trajectory ω)) ∂S.measure =
      ∑' k : ℕ, S.measure {ω | fosterSurvives F S.trajectory (k+1) ω} := by
  refine ⟨fun ω => (foster_survival_facts F V S.trajectory 0 ω).2.2.2, ?_⟩
  simp_rw [foster_entrance_time_eq_tsum F S.trajectory]
  have hm (k : ℕ) : MeasurableSet {ω | fosterSurvives F S.trajectory (k+1) ω} :=
    (sourceMarkovProcessFiltration S).le k _ (fosterSurvives_measurable S F k)
  rw [lintegral_tsum (fun k => (measurable_one.indicator (hm k)).aemeasurable.congr
    (.of_forall fun ω => by simp [Set.indicator]))]
  apply tsum_congr
  intro k
  have : (fun ω => if fosterSurvives F S.trajectory (k+1) ω then (1 : ℝ≥0∞) else 0) =
      Set.indicator {ω | fosterSurvives F S.trajectory (k+1) ω} 1 := by
    funext ω; simp [Set.indicator]
  rw [this, lintegral_indicator_one (hm k)]

end Chain

/-! ### Conclusions for the canonical chain started at x, lines 2125–2140 -/

section Canonical
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

theorem canonical_start_ae (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x : E) :
    ∀ᵐ ω ∂(canonicalSourceLawFrom K hK x).measure, ω 0 = x := by
  have := (canonicalSourceLawFrom K hK x).probability
  have h1 : (canonicalSourceLawFrom K hK x).measure {ω | ω 0 = x} = 1 := by
    rw [canonicalSourceLawFrom_marginal]; simp [countableKernelPower]
  have hm : MeasurableSet {ω : ℕ → E | ω 0 = x} :=
    (measurableSet_singleton x).preimage (measurable_pi_apply 0)
  rw [ae_iff]
  have hc : {ω : ℕ → E | ¬ ω 0 = x} = {ω | ω 0 = x}ᶜ := rfl
  rw [hc, prob_compl_eq_one_sub hm, h1, tsub_self]

/-- Lines 2125–2130: for x ∉ F, E^x(T*_F) ≤ ε⁻¹ V(x) < ∞ (ε ∈ (0,∞),
V finite-valued). -/
theorem foster_outside_mean_entrance_bound (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1)
    (F : Set E) (V : E → ℝ≥0∞) (e : ℝ≥0∞) (he : e ≠ 0) (het : e ≠ ⊤)
    (hdrift : ∀ x ∉ F, e + ∑' y, K x y * V y ≤ V x) (x : E) (hx : x ∉ F) :
    canonicalMeanPositiveSetHit K hK F x ≤ e⁻¹ * V x ∧
    (V x ≠ ⊤ → canonicalMeanPositiveSetHit K hK F x < ⊤) := by
  let S := finiteSetCanonicalSourceProcess K hK x
  have hS0 : ∀ᵐ ω ∂S.measure, S.trajectory ω 0 = x := canonical_start_ae K hK x
  have h0 : ∀ᵐ ω ∂S.measure, S.trajectory ω 0 ∉ F := hS0.mono fun ω h => h ▸ hx
  have hY0 : ∫⁻ ω, fosterY F V S.trajectory 0 ω ∂S.measure = V x := by
    have := S.probability
    rw [lintegral_congr_ae (hS0.mono fun ω h => by
      rw [(foster_initial_and_mean_entrance S F V).1 ω, h])]
    simp
  have hmean := (foster_initial_and_mean_entrance S F V).2
  have hsum : e * ∑' k : ℕ, S.measure {ω | fosterSurvives F S.trajectory (k+1) ω} ≤ V x := by
    rw [ENNReal.tsum_eq_iSup_nat, ENNReal.mul_iSup]
    apply iSup_le
    intro n
    cases n with
    | zero => simp
    | succ n =>
      have := (foster_iterated_bound S F V e hdrift h0 n).2
      rwa [hY0] at this
  have hb : canonicalMeanPositiveSetHit K hK F x ≤ e⁻¹ * V x := by
    change ∫⁻ ω, optionNatToENNReal (actualFirstPositiveSetHit F (S.trajectory ω)) ∂S.measure ≤ _
    rw [hmean]
    rw [mul_comm] at hsum
    have := (ENNReal.le_div_iff_mul_le (a := ∑' k : ℕ, S.measure {ω | fosterSurvives F S.trajectory (k+1) ω})
      (b := e) (c := V x) (Or.inl he) (Or.inl het)).mpr hsum
    rwa [ENNReal.div_eq_inv_mul] at this
  exact ⟨hb, fun hvt => hb.trans_lt (ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr
    (pos_iff_ne_zero.mpr he)) hvt.lt_top)⟩

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E] in
theorem zeroEntrance_eq_positiveEntrance (F : Set E) (ω : ℕ → E) (h : ω 0 ∉ F) :
    ENat.toENNReal (sourcePathFirstHit F ω) = optionNatToENNReal (actualFirstPositiveSetHit F ω) := by
  cases ht : actualFirstPositiveSetHit F ω with
  | none =>
    have hs := actualFirstPositiveSetHit_spec F ω
    rw [ht] at hs
    have : sourcePathFirstHit F ω = ⊤ := (sourcePathFirstHit_eq_top_iff F ω).mpr (by
      rintro ⟨n, hn⟩
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · exact h hn
      · exact hs n hpos hn)
    rw [this]; rfl
  | some t =>
    obtain ⟨-, hF, hmin⟩ := (actualFirstPositiveSetHit_eq_some_iff F ω t).mp ht
    have : sourcePathFirstHit F ω = (t : WithTop ℕ) := (sourcePathFirstHit_eq_coe_iff F ω t).mpr
      ⟨hF, fun k hk => by
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · exact h
        · exact hmin k hpos hk⟩
    rw [this]; rfl

/-- The zero-entrance mean from y is 0 for y ∈ F and E^y(T*_F) for y ∉ F. -/
theorem sourceFirstHitMean_eq_entrance (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1)
    (F : Set E) (y : E) :
    sourceFirstHitMean K hK F y = if y ∈ F then 0 else canonicalMeanPositiveSetHit K hK F y := by
  have hv := (absorption_source_process_values (finiteSetCanonicalSourceProcess K hK y)
    K hK F y rfl rfl).2
  rw [← hv]
  have hs := canonical_start_ae K hK y
  split_ifs with hy
  · apply le_antisymm _ bot_le
    calc _ = ∫⁻ ω, (0 : ℝ≥0∞) ∂(canonicalSourceLawFrom K hK y).measure := by
          apply lintegral_congr_ae
          filter_upwards [hs] with ω hω
          have : sourcePathFirstHit F ω = 0 :=
            (sourcePathFirstHit_eq_coe_iff F ω 0).mpr ⟨hω ▸ hy, fun k hk => absurd hk (by omega)⟩
          change ENat.toENNReal (sourcePathFirstHit F ω) = 0
          rw [this]; exact ENat.toENNReal_zero
      _ ≤ 0 := by simp
  · apply lintegral_congr_ae
    filter_upwards [hs] with ω hω
    exact zeroEntrance_eq_positiveEntrance F ω (hω ▸ hy)

/-- Lines 2131–2140: for x ∈ F, splitting on X₁ (weak Markov property) gives
E^x(T*_F) = 1 + Σ_{y∉F} P(x,y) E^y(T*_F) (the source's first ≤ holds with
equality), hence E^x(T*_F) ≤ 1 + ε⁻¹ Σ_{y∉F} P(x,y)V(y) ≤ 1 + ε⁻¹ Σ_y P(x,y)V(y),
which is finite under (ii). -/
theorem foster_inside_first_step_bound (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1)
    (F : Set E) (V : E → ℝ≥0∞) (e : ℝ≥0∞) (he : e ≠ 0) (het : e ≠ ⊤)
    (hdrift : ∀ x ∉ F, e + ∑' y, K x y * V y ≤ V x) (x : E) (_hx : x ∈ F) :
    canonicalMeanPositiveSetHit K hK F x =
      1 + ∑' y, K x y * (if y ∈ F then 0 else canonicalMeanPositiveSetHit K hK F y) ∧
    canonicalMeanPositiveSetHit K hK F x ≤ 1 + e⁻¹ * ∑' y, K x y * (if y ∈ F then 0 else V y) ∧
    1 + e⁻¹ * ∑' y, K x y * (if y ∈ F then 0 else V y) ≤ 1 + e⁻¹ * ∑' y, K x y * V y ∧
    ((∑' y, K x y * V y) ≠ ⊤ → canonicalMeanPositiveSetHit K hK F x < ⊤) := by
  have h1 : canonicalMeanPositiveSetHit K hK F x =
      1 + ∑' y, K x y * (if y ∈ F then 0 else canonicalMeanPositiveSetHit K hK F y) := by
    rw [canonicalMeanPositiveSetHit_firstStep]
    simp_rw [sourceFirstHitMean_eq_entrance]
  have h2 : canonicalMeanPositiveSetHit K hK F x ≤ 1 + e⁻¹ * ∑' y, K x y * (if y ∈ F then 0 else V y) := by
    rw [h1, ← ENNReal.tsum_mul_left]
    refine add_le_add le_rfl (ENNReal.tsum_le_tsum fun y => ?_)
    split_ifs with hy
    · simp
    · rw [mul_left_comm]
      gcongr
      exact (foster_outside_mean_entrance_bound K hK F V e he het hdrift y hy).1
  have h3 : 1 + e⁻¹ * ∑' y, K x y * (if y ∈ F then 0 else V y) ≤ 1 + e⁻¹ * ∑' y, K x y * V y := by
    refine add_le_add le_rfl (mul_le_mul_right (ENNReal.tsum_le_tsum fun y => ?_) _)
    split_ifs <;> simp
  refine ⟨h1, h2, h3, fun hfin => (h2.trans h3).trans_lt ?_⟩
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.mul_lt_top
    (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr he)) hfin.lt_top⟩

end Canonical

end ProSto.Markov
