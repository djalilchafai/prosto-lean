import ProSto.Poisson.SourceStatoLemma
import ProSto.Poisson.SourcePoissonIntervalsMartingales
import ProSto.Poisson.SourcePoissonActualResidualIid
import ProSto.Poisson.SourceUniformOrderStatistics
import ProSto.Poisson.PpsPoissonUnitMoments

/-!
# Tops of a Poisson process in an interval: conditional uniformity (`ch-poisson.tex` 938–950)

Remark `PPP`. For the simple Poisson process `N` built on iid `Exp(λ)` waits `E` and a bounded
interval `I ⊆ ℝ_+` of positive length (`Ioo a b ⊆ I ⊆ Icc a b`, `0 ≤ a < b`, any endpoint
convention), with `N_I` the number of tops (arrival times `T_k`, `k ≥ 1`) in `I`:

* almost surely the tops in `I` are `T_{N_a+1} < ⋯ < T_{N_b}` and `N_I = N_b - N_a`;
* conditionally on `{N_I = n}` (a non-null event), the increasing enumeration of the tops in
  `I` has the order-statistic law (shifted form: `(T_{N_a+i} - a)_{1≤i≤n} ∼ STU(n,[0,|I|])`),
  and the tops are «i.i.d. uniformes» in the unordered sense: for every measurable
  relabelling-invariant set `A` of `n`-tuples, `P(tops ∈ A | N_I = n) = Unif(I)^{⊗n}(A)`;
* `λ × Lebesgue` is the intensity measure: `𝔼(N_I) = λ|I|`.

Proof: restart at time `a` (the residual waits after `a` are actual iid `Exp(λ)` variables,
accepted `sourcePoisson_iid_residual_law`), lemma `stato` (v) for the restarted clock on
`[0,|I|]`, and translation by `a` of the uniform laws; sorting does not change a
relabelling-invariant event.
-/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Poisson

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The residual waits after time `s` are actual iid `Exp(λ)` variables. -/
theorem sourceResidual_iid_exp (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i)) (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P) (s : ℝ≥0) :
    (∀ i, Measurable (fun ω => sourcePoissonIidResidual E s ω i)) ∧
    (∀ i, HasLaw (fun ω => sourcePoissonIidResidual E s ω i) (expMeasure rate) P) ∧
    iIndepFun (fun i ω => sourcePoissonIidResidual E s ω i) P := by
  have hRm : Measurable (sourcePoissonIidResidual E s) :=
    (measurable_sourcePoissonResidualAt s).comp (measurable_pi_iff.mpr hE)
  have hR := sourcePoisson_iid_residual_law P E hE rate hr hlaw hind s
  have hm : ∀ i, Measurable (fun ω => sourcePoissonIidResidual E s ω i) :=
    fun i => (measurable_pi_iff.mp hRm) i
  have hmarg : ∀ i, HasLaw (fun ω => sourcePoissonIidResidual E s ω i) (expMeasure rate) P := by
    intro i
    refine ⟨(hm i).aemeasurable, ?_⟩
    have hc : (fun ω => sourcePoissonIidResidual E s ω i) =
        (fun w : ℕ → ℝ => w i) ∘ sourcePoissonIidResidual E s := rfl
    have := isProbabilityMeasure_expMeasure hr
    rw [hc, ← Measure.map_map (measurable_pi_apply i) hRm, hR.map_eq, sourcePoissonWaitLaw,
      Measure.infinitePi_map_eval]
  exact ⟨hm, hmarg, (iIndepFun_iff_hasLaw_Pi_infinitePi hmarg hRm.aemeasurable).mpr hR⟩


/-- Translating the uniform law on `[0,t]` by `a` gives the uniform law on `[a,a+t]`. -/
theorem sourceUniform_translate (t a : ℝ) :
    (poissonUniformIntervalLaw t).map (fun x => x + a) =
      ProbabilityTheory.cond volume (Icc a (a + t)) := by
  have hpres := measurePreserving_add_right (volume : Measure ℝ) a
  have hpre : (fun x => x + a) ⁻¹' Ioo a (a + t) = Ioo 0 t := by
    ext x; simp only [mem_preimage, mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hIooIcc : Ioo a (a + t) =ᵐ[volume] Icc a (a + t) := Ioo_ae_eq_Icc
  rw [poissonUniformIntervalLaw, ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.map_smul,
    ← hpre, (hpres.restrict_preimage measurableSet_Ioo).map_eq, hpres.measure_preimage
      measurableSet_Ioo.nullMeasurableSet, measure_congr hIooIcc, Measure.restrict_congr_set hIooIcc]
  exact (measurable_add_const a).aemeasurable

/-- Almost surely the tops in an interval `I` with `Ioo a b ⊆ I ⊆ Icc a b` (`0 ≤ a < b`) are the
indices `N_a < k ≤ N_b`, and `N_I = N_b - N_a`. -/
theorem sourcePoisson_tops_interval_ae (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i)) (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (I : Set ℝ) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hI₁ : Ioo a b ⊆ I) (hI₂ : I ⊆ Icc a b) :
    ∀ᵐ ω ∂P, sourcePoissonTops (fun i => E i ω) I =
        ↑(Finset.Ioc (sourcePoissonCount (fun i => E i ω) a) (sourcePoissonCount (fun i => E i ω) b)) ∧
      sourcePoissonTopCount (fun i => E i ω) I =
        sourcePoissonCount (fun i => E i ω) b - sourcePoissonCount (fun i => E i ω) a := by
  filter_upwards [sourcePoisson_clock_good_ae P E rate hr hlaw hind,
    sourcePoisson_no_top_at P E hE rate hr hlaw hind a,
    sourcePoisson_no_top_at P E hE rate hr hlaw hind b] with ω hw hx' hy'
  have hset : sourcePoissonTops (fun i => E i ω) I =
      sourcePoissonTops (fun i => E i ω) (Ioc a ((b - a) + a)) := by
    ext k
    simp only [sourcePoissonTops, mem_ofPred_eq, sub_add_cancel, mem_Ioc]
    constructor
    · rintro ⟨hk, hK⟩
      have h := hI₂ hK
      exact ⟨hk, lt_of_le_of_ne h.1 (Ne.symm (hx' k hk)), h.2⟩
    · rintro ⟨hk, h1, h2⟩
      exact ⟨hk, hI₁ ⟨h1, lt_of_le_of_ne h2 (hy' k hk)⟩⟩
  have h := sourcePoissonTops_Ioc _ hw.1 hw.2 a (b - a) ha (by linarith)
  simp only [sub_add_cancel] at h hset
  refine ⟨hset.trans h.1, ?_⟩
  rw [sourcePoissonTopCount, hset]
  exact h.2

theorem sourceCond_congr_set {P : Measure Ω} {S S' : Set Ω} (h : S =ᵐ[P] S') :
    ProbabilityTheory.cond P S = ProbabilityTheory.cond P S' := by
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, measure_congr h, Measure.restrict_congr_set h]

/-- `ch-poisson.tex` 938–950 (remark `PPP`): for a `PPS(0,λ)` built on iid `Exp(λ)` waits and a
bounded interval `I` of `ℝ_+` of positive length (`Ioo a b ⊆ I ⊆ Icc a b`, `0 ≤ a < b`, any
endpoint convention), almost surely the tops in `I` are `T_{N_a+1} < ⋯ < T_{N_b}` and
`N_I = N_b - N_a`; for every `n`, `P(N_I = n) > 0`, and conditionally on `{N_I = n}`:
* (ordered form) the increasing enumeration `(T_{N_a+1}, …, T_{N_a+n})` of the tops in `I`,
  shifted by `-a`, has the order-statistic law `STU(n,[0,|I|])` (law of the sorted vector of
  `n` iid uniforms on `[0,|I|]`);
* (unordered form, «les tops dans `I` sont i.i.d. uniformes») for every measurable set `A` of
  `n`-tuples invariant under relabelling (coordinate permutations), the conditional
  probability that the tops in `I` form a configuration in `A` equals `Unif(I)^{⊗n}(A)`, the
  probability for `n` iid uniform points on `I`. -/
theorem source_pps_conditional_tops_interval (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i)) (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (I : Set ℝ) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hI₁ : Ioo a b ⊆ I) (hI₂ : I ⊆ Icc a b)
    (n : ℕ) :
    (∀ᵐ ω ∂P, sourcePoissonTops (fun i => E i ω) I =
        ↑(Finset.Ioc (sourcePoissonCount (fun i => E i ω) a) (sourcePoissonCount (fun i => E i ω) b)) ∧
      sourcePoissonTopCount (fun i => E i ω) I =
        sourcePoissonCount (fun i => E i ω) b - sourcePoissonCount (fun i => E i ω) a) ∧
    P {ω | sourcePoissonTopCount (fun i => E i ω) I = n} ≠ 0 ∧
    (ProbabilityTheory.cond P {ω | sourcePoissonTopCount (fun i => E i ω) I = n}).map
        (fun ω (i : Fin n) =>
          sourcePoissonArrival (fun k => E k ω) (sourcePoissonCount (fun k => E k ω) a + i + 1) - a) =
      poissonUniformOrderStatisticLaw n (b - a) ∧
    (∀ A : Set (Fin n → ℝ), MeasurableSet A →
      (∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), x ∈ A ↔ x ∘ σ ∈ A) →
      ProbabilityTheory.cond P {ω | sourcePoissonTopCount (fun i => E i ω) I = n}
          {ω | (fun i : Fin n => sourcePoissonArrival (fun k => E k ω)
            (sourcePoissonCount (fun k => E k ω) a + i + 1)) ∈ A} =
        Measure.pi (fun _ : Fin n => ProbabilityTheory.cond volume (Icc a b)) A) := by
  set s : ℝ≥0 := ⟨a, ha⟩ with hs
  set t : ℝ := b - a with htdef
  have ht : 0 < t := by simp only [htdef]; linarith
  obtain ⟨hRm, hRl, hRi⟩ := sourceResidual_iid_exp P E hE rate hr hlaw hind s
  have hst := source_stato_count_conditional P (fun i ω => sourcePoissonIidResidual E s ω i) hRm
    rate hr hRl hRi n t ht.le (Or.inl ht)
  have harr : ∀ ω (i : Fin n),
      sourcePoissonArrival (fun k => sourcePoissonIidResidual E s ω k) ((i : ℕ) + 1) =
        sourcePoissonArrival (fun k => E k ω) (sourcePoissonCount (fun k => E k ω) a + i + 1) - a := by
    intro ω i
    exact sourcePoissonResidual_arrival_succ (fun k => E k ω) _ i a
  have htops := sourcePoisson_tops_interval_ae P E hE rate hr hlaw hind I a b ha hab hI₁ hI₂
  have hcnt : ∀ᵐ ω ∂P, sourcePoissonCount (fun k => sourcePoissonIidResidual E s ω k) t =
      sourcePoissonTopCount (fun i => E i ω) I := by
    filter_upwards [sourcePoisson_clock_good_ae P E rate hr hlaw hind, htops] with ω hw hT
    rw [hT.2]
    have := sourcePoissonResidual_count_shift (fun k => E k ω) a t ha ht.le hw.1 hw.2
    rw [show a + t = b by simp only [htdef]; ring] at this
    exact this
  have hset : {ω | sourcePoissonCount (fun k => sourcePoissonIidResidual E s ω k) t = n} =ᵐ[P]
      {ω | sourcePoissonTopCount (fun i => E i ω) I = n} := by
    filter_upwards [hcnt] with ω hω
    rw [hω]
  have hcond := sourceCond_congr_set hset
  have hfun : (fun ω (i : Fin n) => sourcePoissonArrival (fun k => sourcePoissonIidResidual E s ω k)
      ((i : ℕ) + 1)) = (fun ω (i : Fin n) =>
        sourcePoissonArrival (fun k => E k ω) (sourcePoissonCount (fun k => E k ω) a + i + 1) - a) := by
    funext ω i; exact harr ω i
  have hord : (ProbabilityTheory.cond P {ω | sourcePoissonTopCount (fun i => E i ω) I = n}).map
        (fun ω (i : Fin n) =>
          sourcePoissonArrival (fun k => E k ω) (sourcePoissonCount (fun k => E k ω) a + i + 1) - a) =
      poissonUniformOrderStatisticLaw n t := by
    rw [← hcond, ← hfun]; exact hst.2
  refine ⟨htops, (measure_congr hset) ▸ hst.1, hord, ?_⟩
  intro A hA hperm
  have hRm' : Measurable (fun ω k => sourcePoissonIidResidual E s ω k) := measurable_pi_iff.mpr hRm
  have hYm : Measurable (fun ω (i : Fin n) =>
      sourcePoissonArrival (fun k => E k ω) (sourcePoissonCount (fun k => E k ω) a + i + 1) - a) := by
    rw [← hfun]
    exact measurable_pi_iff.mpr fun i => (measurable_sourcePoissonArrival _).comp hRm'
  set shift : (Fin n → ℝ) → (Fin n → ℝ) := fun x i => x i + a with hshift
  have hshm : Measurable shift := by
    rw [hshift]; fun_prop
  have hA' : MeasurableSet (shift ⁻¹' A) := hshm hA
  have hset2 : {ω | (fun i : Fin n => sourcePoissonArrival (fun k => E k ω)
      (sourcePoissonCount (fun k => E k ω) a + i + 1)) ∈ A} =
      (fun ω (i : Fin n) => sourcePoissonArrival (fun k => E k ω)
        (sourcePoissonCount (fun k => E k ω) a + i + 1) - a) ⁻¹' (shift ⁻¹' A) := by
    ext ω; simp [hshift]
  rw [hset2, ← Measure.map_apply hYm hA', hord, poissonUniformOrderStatisticLaw,
    Measure.map_apply (poissonUniformSort_measurable n) hA']
  have hsort : poissonUniformSort n ⁻¹' (shift ⁻¹' A) = shift ⁻¹' A := by
    ext x
    simp only [mem_preimage, poissonUniformSort, hshift]
    exact (hperm (Tuple.sort x) (fun i => x i + a)).symm
  rw [hsort, ← Measure.map_apply hshm hA]
  have : IsFiniteMeasure (poissonUniformIntervalLaw t) := by
    rw [poissonUniformIntervalLaw]; infer_instance
  rw [hshift, Measure.pi_map_pi (fun i => (measurable_add_const a).aemeasurable)]
  simp only [sourceUniform_translate, htdef, add_sub_cancel]


/-- `ch-poisson.tex` 945–946: `λ × Lebesgue` is the intensity measure: for every bounded interval
`I` of `ℝ_+` of positive length, `𝔼(N_I) = λ|I|` (with integrability), and `N_I ∼ Poi(λ|I|)`. -/
theorem source_pps_intensity_measure (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i)) (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (I : Set ℝ) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hI₁ : Ioo a b ⊆ I) (hI₂ : I ⊆ Icc a b) :
    volume I = ENNReal.ofReal (b - a) ∧
    HasLaw (fun ω => sourcePoissonTopCount (fun i => E i ω) I)
      (poissonMeasure (Real.toNNReal (rate * (b - a)))) P ∧
    Integrable (fun ω => (sourcePoissonTopCount (fun i => E i ω) I : ℝ)) P ∧
    ∫ ω, (sourcePoissonTopCount (fun i => E i ω) I : ℝ) ∂P = rate * (volume I).toReal := by
  set N : Ω → ℝ → ℕ := fun ω t => sourcePoissonCount (fun i => E i ω) t
  have hII : PpsSourcePoissonIncrements P N rate :=
    pps_source_counting_implies_poisson_increments P N rate hr
      ⟨E, hE, hlaw, hind, ae_of_all _ (fun _ _ _ => rfl)⟩
  have htops := sourcePoisson_tops_interval_ae P E hE rate hr hlaw hind I a b ha hab hI₁ hI₂
  have hvol : volume I = ENNReal.ofReal (b - a) := by
    apply le_antisymm
    · exact (measure_mono hI₂).trans (by rw [Real.volume_Icc])
    · exact (by rw [Real.volume_Ioo] : ENNReal.ofReal (b - a) = volume (Ioo a b)).le.trans
        (measure_mono hI₁)
  have hlawI : HasLaw (fun ω => sourcePoissonTopCount (fun i => E i ω) I)
      (poissonMeasure (Real.toNNReal (rate * (b - a)))) P :=
    (hII.2 a b ha hab.le).congr (htops.mono fun ω h => h.2)
  have hcast : HasLaw (Nat.cast : ℕ → ℝ) (realPoissonUnitLaw (Real.toNNReal (rate * (b - a))))
      (poissonMeasure (Real.toNNReal (rate * (b - a)))) := ⟨by fun_prop, rfl⟩
  have hh := hcast.comp hlawI
  refine ⟨hvol, hlawI, hh.integrable (integrable_id_realPoissonUnitLaw _), ?_⟩
  rw [show (fun ω => (sourcePoissonTopCount (fun i => E i ω) I : ℝ)) =
      (Nat.cast : ℕ → ℝ) ∘ (fun ω => sourcePoissonTopCount (fun i => E i ω) I) from rfl,
    hh.integral_eq, integral_id_realPoissonUnitLaw, hvol,
    ENNReal.toReal_ofReal (by linarith), Real.coe_toNNReal _ (by nlinarith)]

end ProSto.Poisson
