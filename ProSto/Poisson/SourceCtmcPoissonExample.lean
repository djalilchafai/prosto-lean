import ProSto.Poisson.SourceCtmcTransitionKernel
import ProSto.Poisson.PoissonCountMarginalFromArrivals
import ProSto.Poisson.NonExplosionClockHistoryLaws

/-! Source bindings for the example `Processus de Poisson simple`,
ch-poisson.tex lines 1916–1939, for the actual original construction with
`E = ℕ`, `P(x,·) = δ_{x+1}` and constant intensity `λ`: the generator `Q`, the
transition kernel `P_t(x,y) = e^{-tλ}(tλ)^{y-x}/(y-x)!` (for `y ≥ x`, `0` else),
non-explosion from the bounded (constant) diagonal of `Q`, i.i.d. `Exp(λ)`
inter-jump times, `Q = λ(P-I)`, and `Loi(X_t | X_0=x) = δ_x * Poi(λt)`.
Rows of `P_t` are stated for initial states charged by the initial law (the
elementary conditional probability is undefined otherwise). -/
open MeasureTheory ProbabilityTheory Set Filter Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false
noncomputable section
namespace ProSto.Poisson
open ProSto.Markov SourceCtmcOriginalConstruction
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The embedded chain of the shift kernel moves by `+1` at every step. -/
theorem source_shift_chain_increments (C : SourceMarkovProcess Ω ℕ)
    (hK : C.transition = sourcePoissonShiftKernel) :
    ∀ᵐ ω ∂C.measure, ∀ k, C.trajectory ω k = C.trajectory ω 0 + k := by
  filter_upwards [sourceMarkovProcess_estimP_positive_edges_ae C] with ω he
  intro k
  induction k with
  | zero => rfl
  | succ n ih =>
    have := he n
    rw [hK] at this
    unfold sourcePoissonShiftKernel at this
    by_contra hne
    rw [ite_eq_right_iff.2 (fun h => absurd h (by omega))] at this
    exact lt_irrefl _ this

/-- ch-poisson.tex 1916–1932 (generator part) and 1936–1937.
`Q(x,x) = -λ`, `Q(x,x+1) = λ`, `Q(x,y) = 0` otherwise, i.e. `Q = λ(P-I)` with
`P(x,x+1) = 1`. -/
theorem source_poisson_example_generator (C : SourceCtmcOriginalConstruction Ω ℕ)
    (hK : C.chain.transition = sourcePoissonShiftKernel) (lam : ℝ) (hrate : ∀ x, C.rate x = lam) :
    (∀ x y, C.generator x y = if y = x then -lam else if y = x + 1 then lam else 0) ∧
    (∀ x, C.chain.transition x (x+1) = 1) ∧
    (∀ x y, C.generator x y =
      lam * ((C.chain.transition x y).toReal - if y = x then 1 else 0)) := by
  have hg : ∀ x y, C.generator x y =
      C.rate x * ((C.chain.transition x y).toReal - if y = x then 1 else 0) := by
    intro x y
    by_cases h : y = x <;> simp [SourceCtmcOriginalConstruction.generator, sourceCtmcGenerator, h]
  refine ⟨fun x y => ?_, fun x => by rw [hK]; simp [sourcePoissonShiftKernel], fun x y => ?_⟩
  · rw [hg, hrate, hK]
    unfold sourcePoissonShiftKernel
    by_cases h1 : y = x
    · subst h1; simp
    · by_cases h2 : y = x + 1
      · subst h2; simp
      · simp [h1, h2]
  · rw [hg, hrate]

/-- ch-poisson.tex 1937–1939 and 1919–1932 (transition kernel part). For every
initial state `x` charged by the initial law and every `t ≥ 0`,
`Loi(X_t | X_0=x) = δ_x * Poi(λt)` and
`P_t(x,y) = e^{-tλ}(tλ)^{y-x}/(y-x)!` for `y ≥ x`, `0` otherwise. -/
theorem source_poisson_example_transition (C : SourceCtmcOriginalConstruction Ω ℕ)
    (hK : C.chain.transition = sourcePoissonShiftKernel) (lam : ℝ) (hrate : ∀ x, C.rate x = lam)
    (t : ℝ≥0) (x : ℕ) (hx : C.chain.initialLaw x ≠ 0) :
    (C.chain.measure[|{ω | C.path ω 0 = x}]).map (fun ω => C.path ω t) =
      (poissonMeasure ⟨t * lam, mul_nonneg t.prop (hrate x ▸ (C.rate_pos x).le)⟩).map
        (fun n => x + n) ∧
    ∀ y, (C.transitionKernel t x y).toReal =
      Real.exp (-(t * lam)) * (if x ≤ y then (t * lam) ^ (y - x) / ((y - x).factorial : ℝ) else 0) := by
  let := C.chain.probability
  have hlam : 0 < lam := hrate x ▸ C.rate_pos x
  set r : ℝ≥0 := ⟨t * lam, mul_nonneg t.prop hlam.le⟩ with hr_def
  let Z : ℕ → Ω → ℕ := fun k ω => C.chain.trajectory ω k
  have hZ (k : ℕ) : Measurable (Z k) := (measurable_pi_apply k).comp C.chain.measurable_trajectory
  let Ex : ℕ → Ω → ℝ := fun k => C.waits (x + k, k)
  have hEx (k : ℕ) : Measurable (Ex k) := C.measurable_waits _
  have hlawEx (k : ℕ) : HasLaw (Ex k) (expMeasure lam) C.chain.measure := by
    have := C.wait_law (x + k, k); rwa [hrate] at this
  have hiEx : iIndepFun Ex C.chain.measure :=
    C.independent_waits.precomp (fun m n h => by simpa using congrArg Prod.snd h)
  let N : Ω → ℕ := fun ω => sourcePoissonCount (fun k => Ex k ω) t
  have hNlaw : HasLaw N (poissonMeasure r) C.chain.measure := by
    have h := sourcePoisson_count_has_poisson_law C.chain.measure Ex hEx lam hlam hlawEx hiEx t t.prop
    have he : r = ⟨lam * t, mul_nonneg hlam.le t.prop⟩ := by
      rw [hr_def]; ext; simp [mul_comm]
    rwa [he]
  have hNm : Measurable N := (measurable_sourcePoissonCount (t : ℝ)).comp (measurable_pi_iff.mpr hEx)
  let G : Set Ω := {ω | C.path ω 0 = x}
  let F : Set Ω := {ω | Z 0 ω = x}
  have hFm : MeasurableSet F := (measurableSet_singleton x).preimage (hZ 0)
  have hGF : G =ᵐ[C.chain.measure] F := by
    filter_upwards [C.path_zero_ae] with ω hω
    change (C.path ω 0 = x) ↔ (C.chain.trajectory ω 0 = x)
    rw [hω]
  have hPF : C.chain.measure F ≠ 0 := by
    rw [← measure_congr hGF]; change C.chain.measure {ω | C.path ω 0 = x} ≠ 0
    rwa [C.initial_law_path]
  have hcond : C.chain.measure[|G] = C.chain.measure[|F] := by
    unfold ProbabilityTheory.cond
    rw [measure_congr hGF, Measure.restrict_congr_set hGF]
  have hpath : ∀ᵐ ω ∂C.chain.measure, Z 0 ω = x → C.path ω t = x + N ω := by
    filter_upwards [source_shift_chain_increments C.chain hK] with ω hω h0
    have hw : (fun k => sourceCtmcWait Z C.waits k ω) = fun k => Ex k ω := by
      funext k
      change C.waits (Z k ω, k) ω = C.waits (x + k, k) ω
      rw [show Z k ω = x + k from (hω k).trans (by rw [show C.chain.trajectory ω 0 = x from h0])]
    change Z (sourcePoissonCount (fun k => sourceCtmcWait Z C.waits k ω) t) ω = x + N ω
    rw [hw]
    exact (hω _).trans (by rw [show C.chain.trajectory ω 0 = x from h0])
  have hlaw_cond : (C.chain.measure[|G]).map (fun ω => C.path ω t) =
      (poissonMeasure r).map (fun n => x + n) := by
    rw [hcond]
    ext B hB
    have hB' : MeasurableSet ((fun n => x + n) ⁻¹' B) := measurable_of_countable _ hB
    rw [Measure.map_apply (C.path_measurable t) hB, Measure.map_apply (measurable_of_countable _) hB,
      ProbabilityTheory.cond_apply hFm]
    have hI : F ∩ (fun ω => C.path ω t) ⁻¹' B =ᵐ[C.chain.measure]
        F ∩ N ⁻¹' ((fun n => x + n) ⁻¹' B) := by
      filter_upwards [hpath] with ω hω
      constructor
      · rintro ⟨h0, h1⟩; exact ⟨h0, by simpa [hω h0] using h1⟩
      · rintro ⟨h0, h1⟩; exact ⟨h0, by simpa [hω h0] using h1⟩
    let Φ : (ℕ × ℕ → ℝ) → ℕ := fun a => sourcePoissonCount (fun k => a (x + k, k)) t
    have hΦ : Measurable Φ := (measurable_sourcePoissonCount (t : ℝ)).comp
      (measurable_pi_iff.mpr fun k => measurable_pi_apply _)
    have hind := C.independent_chain_waits.measure_inter_preimage_eq_mul
      {w : ℕ → ℕ | w 0 = x} (Φ ⁻¹' ((fun n => x + n) ⁻¹' B))
      ((measurableSet_singleton x).preimage (measurable_pi_apply 0)) (hΦ hB')
    rw [measure_congr hI]
    change (C.chain.measure F)⁻¹ * C.chain.measure (F ∩ N ⁻¹' ((fun n => x + n) ⁻¹' B)) = _
    have hF : F = C.chain.trajectory ⁻¹' {w : ℕ → ℕ | w 0 = x} := rfl
    have hN : N ⁻¹' ((fun n => x + n) ⁻¹' B) =
        (fun ω q => C.waits q ω) ⁻¹' (Φ ⁻¹' ((fun n => x + n) ⁻¹' B)) := rfl
    rw [hN, hF, hind, ← hF, ← hN, ← mul_assoc, ENNReal.inv_mul_cancel hPF (measure_ne_top _ _),
      one_mul, ← Measure.map_apply hNm hB', hNlaw.map_eq]
  refine ⟨hlaw_cond, fun y => ?_⟩
  have hP : C.transitionKernel t x y =
      ((poissonMeasure r).map (fun n => x + n)) {y} := by
    rw [← hlaw_cond, Measure.map_apply (C.path_measurable t) (measurableSet_singleton y)]
    rfl
  rw [hP, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton y)]
  split_ifs with hxy
  · have : (fun n => x + n) ⁻¹' {y} = {y - x} := by
      ext n; simp only [Set.mem_preimage, Set.mem_singleton_iff]; omega
    rw [this, ← measureReal_def, poissonMeasure_real_singleton, show (r : ℝ) = t * lam from rfl]
    ring
  · have : (fun n => x + n) ⁻¹' {y} = ∅ := by
      ext n; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        iff_false]; omega
    rw [this, measure_empty]
    simp

/-- ch-poisson.tex 1933–1936. The process does not explode, because the
diagonal `Q(x,x) = -λ` is constant hence bounded (derived from the bounded
rate, not from the packaged standing assumption), and the inter-jump times
`T_{n+1}-T_n` are i.i.d. `Exp(λ)`: every finite vector of them has the product
law `Exp(λ)^{⊗m}` (and they are all genuine jumps since `P` has zero diagonal). -/
theorem source_poisson_example_nonexplosion_iid (C : SourceCtmcOriginalConstruction Ω ℕ)
    (hK : C.chain.transition = sourcePoissonShiftKernel) (lam : ℝ) (hrate : ∀ x, C.rate x = lam) :
    let Z : ℕ → Ω → ℕ := fun k ω => C.chain.trajectory ω k
    let T : ℕ → Ω → ℝ := fun m ω => sourcePoissonArrival (fun k => sourceCtmcWait Z C.waits k ω) m
    (∀ x, C.generator x x = -lam) ∧
    C.chain.measure {ω | nonExplosionTotalTime (sourceCtmcHolding Z C.waits) ω = ∞} = 1 ∧
    (∀ m : ℕ, HasLaw (fun ω (i : Fin m) => T (i+1) ω - T i ω)
      (Measure.pi (fun _ : Fin m => expMeasure lam)) C.chain.measure) ∧
    (∀ m : ℕ, iIndepFun (fun (i : Fin m) ω => T (i+1) ω - T i ω) C.chain.measure) := by
  intro Z T
  let := C.chain.probability
  have hlam : 0 < lam := hrate 0 ▸ C.rate_pos 0
  have hZ (k : ℕ) : Measurable (Z k) := (measurable_pi_apply k).comp C.chain.measurable_trajectory
  have hgen := (source_poisson_example_generator C hK lam hrate).1
  have hdiff (i : ℕ) : (fun ω => T (i+1) ω - T i ω) = sourceCtmcWait Z C.waits i := by
    funext ω; simp only [T, sourcePoissonArrival, Finset.sum_range_succ]; ring
  have hlawm (m : ℕ) : HasLaw (fun ω (i : Fin m) => T (i+1) ω - T i ω)
      (Measure.pi (fun _ : Fin m => expMeasure lam)) C.chain.measure := by
    have hV : (fun ω (i : Fin m) => T (i+1) ω - T i ω) = sourceCtmcWaitVector (m := m) Z C.waits := by
      funext ω i; exact congrFun (hdiff i) ω
    rw [hV]
    have hVm : Measurable (sourceCtmcWaitVector (m := m) Z C.waits) :=
      measurable_pi_iff.mpr (fun i => sourceCtmcWait_measurable Z hZ C.waits C.measurable_waits i.val)
    refine ⟨hVm.aemeasurable, ?_⟩
    ext B hB
    let H : (Fin m → ℕ) → Set Ω := fun z => {ω | sourceCtmcHistory (m := m) Z ω = z}
    have hHm (z : Fin m → ℕ) : MeasurableSet (H z) :=
      (measurableSet_singleton z).preimage (measurable_pi_iff.mpr (fun i => hZ i.val))
    have hpart : sourceCtmcWaitVector (m := m) Z C.waits ⁻¹' B =
        ⋃ z, sourceCtmcWaitVector (m := m) Z C.waits ⁻¹' B ∩ H z := by
      ext ω; simp [H]
    rw [Measure.map_apply hVm hB, hpart, measure_iUnion
      (f := fun z => sourceCtmcWaitVector (m := m) Z C.waits ⁻¹' B ∩ H z) (fun a b hab => Set.disjoint_left.2
      fun ω ha hb => hab (ha.2.symm.trans hb.2)) (fun z => (hVm hB).inter (hHm z))]
    have hz (z : Fin m → ℕ) : C.chain.measure (sourceCtmcWaitVector (m := m) Z C.waits ⁻¹' B ∩ H z) =
        C.chain.measure (H z) * Measure.pi (fun _ : Fin m => expMeasure lam) B := by
      have h := sourceCtmc_history_wait_restricted_law C.chain.measure Z hZ C.waits C.measurable_waits
        C.rate C.wait_law C.independent_waits C.independent_chain_waits z
      have h2 := congrArg (fun μ : Measure (Fin m → ℝ) => μ B) h
      simp only [Measure.map_apply hVm hB, Measure.restrict_apply (hVm hB), smul_apply,
        smul_eq_mul, hrate] at h2
      exact h2
    simp_rw [hz]
    rw [ENNReal.tsum_mul_right, ← measure_iUnion (f := H) (fun a b hab => Set.disjoint_left.2
      fun ω ha hb => hab (ha.symm.trans hb)) hHm]
    have : (⋃ z, H z) = Set.univ := by ext ω; simp [H]
    rw [this, measure_univ, one_mul]
  refine ⟨fun x => by rw [hgen]; simp, ?_, hlawm, fun m => ?_⟩
  · exact (source_nonexplosion_recurrent_or_bounded_or_finite C.chain C.waits C.measurable_waits
      C.rate C.rate_pos C.wait_law C.independent_waits C.independent_chain_waits
      (Or.inr (Or.inl ⟨lam, fun s => (hrate s).le⟩))).1
  · have : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
    exact nonExplosion_iIndepFun_of_jointLaw C.chain.measure _ (fun _ => expMeasure lam)
      (fun _ => inferInstance) (hlawm m)

end ProSto.Poisson
