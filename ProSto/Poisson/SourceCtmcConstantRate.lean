import ProSto.Poisson.SourceCtmcConstruction
import ProSto.Poisson.PpsCharacterizationSourceClauses
import ProSto.Markov.CanonicalInitialRestrictionAndPowers

/-! Source bindings for `ch-poisson.tex`, example «Cas particulier de la
poissonisation», lines 1456–1464, in the construction model of
`SourceCtmcConstruction` (clock array `A (z,k) = E^{(z)}_{k+1}` independent with
laws `Exp(λ(z))`, independent of the embedded sequence `Z`).

When `λ ≡ c` is constant:
* the selected waits `E^{(Z_{k})}_{k+1}` are i.i.d. `Exp(c)` and independent of the
  whole sequence `Z` (their joint law with `Z` is the product law);
* hence `N` is a simple Poisson process `PPS(0,c)` in the project's literal sense
  `PpsSourceCounting` (counting map of i.i.d. exponential waits), independent of
  `Z`, `P(T_∞ = ∞) = 1`, and `X_t = Z_{N_t}` is the poissonization of `Z`;
* if moreover `E = ℕ`, `Law(Z_0) = δ_0` and `P(z,·) = δ_{z+1}`, then almost surely
  `X_t = N_t` for all `t ≥ 0`. -/
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace ProSto.Poisson

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [Countable E]
  [MeasurableSingletonClass E]

/-- Selection of the clock coordinates along a path. -/
def sourceCtmcSelect (z : ℕ → E) (a : E × ℕ → ℝ) : ℕ → ℝ := fun k => a (z k, k)

theorem sourceCtmcSelect_measurable :
    Measurable (fun q : (ℕ → E) × (E × ℕ → ℝ) => sourceCtmcSelect q.1 q.2) := by
  rw [measurable_pi_iff]
  intro k
  have h1 : Measurable (fun q : (E × ℕ → ℝ) × E => q.1 (q.2, k)) :=
    measurable_from_prod_countable_left (fun e => measurable_pi_apply (e, k))
  exact h1.comp (measurable_snd.prodMk ((measurable_pi_apply k).comp measurable_fst))

/-- Reindexing an i.i.d. array along the injective map `k ↦ (z k, k)`. -/
theorem infinitePi_map_sourceCtmcSelect (c : ℝ) (hc : 0 < c) (z : ℕ → E) :
    (Measure.infinitePi (fun _ : E × ℕ => expMeasure c)).map (sourceCtmcSelect z) =
      Measure.infinitePi (fun _ : ℕ => expMeasure c) := by
  have : IsProbabilityMeasure (expMeasure c) := isProbabilityMeasure_expMeasure hc
  have hcoord : iIndepFun (fun (q : E × ℕ) (a : E × ℕ → ℝ) => a q)
      (Measure.infinitePi (fun _ : E × ℕ => expMeasure c)) :=
    iIndepFun_infinitePi (X := fun _ (x : ℝ) => x) (fun _ => measurable_id)
  have hinj : Function.Injective (fun k : ℕ => (z k, k)) :=
    fun i j h => congrArg Prod.snd h
  have hsel := hcoord.precomp hinj
  have hlaw : ∀ k, HasLaw (fun a : E × ℕ → ℝ => a (z k, k)) (expMeasure c)
      (Measure.infinitePi (fun _ : E × ℕ => expMeasure c)) := fun k =>
    ⟨(measurable_pi_apply _).aemeasurable, Measure.infinitePi_map_eval _ _⟩
  exact (hsel.hasLaw_infinitePi hlaw
    (measurable_pi_iff.mpr (fun k => measurable_pi_apply (z k, k))).aemeasurable).map_eq

/-- Constant rate: the joint law of the embedded sequence and of the selected waits
is the product of the law of `Z` with the i.i.d. `Exp(c)` sequence law. -/
theorem sourceCtmc_constant_rate_joint_law (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → E) (hZ : ∀ k, Measurable (Z k))
    (A : E × ℕ → Ω → ℝ) (hA : ∀ q, Measurable (A q)) (c : ℝ) (hc : 0 < c)
    (hlaw : ∀ q, HasLaw (A q) (expMeasure c) P) (hiA : iIndepFun A P)
    (hZA : IndepFun (fun ω k => Z k ω) (fun ω q => A q ω) P) :
    P.map (fun ω => ((fun k => Z k ω), (fun k => sourceCtmcWait Z A k ω))) =
      (P.map (fun ω k => Z k ω)).prod (Measure.infinitePi (fun _ : ℕ => expMeasure c)) := by
  have : IsProbabilityMeasure (expMeasure c) := isProbabilityMeasure_expMeasure hc
  have hZm : Measurable (fun ω k => Z k ω) := measurable_pi_iff.mpr hZ
  have hAm : Measurable (fun ω q => A q ω) := measurable_pi_iff.mpr hA
  have hAlaw : P.map (fun ω q => A q ω) = Measure.infinitePi (fun _ : E × ℕ => expMeasure c) :=
    (hiA.hasLaw_infinitePi hlaw hAm.aemeasurable).map_eq
  have hjoint : P.map (fun ω => ((fun k => Z k ω), (fun q => A q ω))) =
      (P.map (fun ω k => Z k ω)).prod (Measure.infinitePi (fun _ : E × ℕ => expMeasure c)) := by
    rw [← hAlaw]
    exact (indepFun_iff_map_prod_eq_prod_map_map hZm.aemeasurable hAm.aemeasurable).mp hZA
  let G : (ℕ → E) × (E × ℕ → ℝ) → (ℕ → E) × (ℕ → ℝ) := fun q => (q.1, sourceCtmcSelect q.1 q.2)
  have hG : Measurable G := measurable_fst.prodMk sourceCtmcSelect_measurable
  have hcomp : (fun ω => ((fun k => Z k ω), (fun k => sourceCtmcWait Z A k ω))) =
      G ∘ (fun ω => ((fun k => Z k ω), (fun q => A q ω))) := rfl
  rw [hcomp, ← Measure.map_map hG (hZm.prodMk hAm), hjoint]
  ext S hS
  rw [Measure.map_apply hG hS, Measure.prod_apply (hG hS), Measure.prod_apply hS]
  apply lintegral_congr
  intro z
  have hpre : Prod.mk z ⁻¹' (G ⁻¹' S) = sourceCtmcSelect z ⁻¹' (Prod.mk z ⁻¹' S) := rfl
  have hsel : Measurable (sourceCtmcSelect (E := E) z) :=
    measurable_pi_iff.mpr (fun k => measurable_pi_apply (z k, k))
  rw [hpre, ← Measure.map_apply hsel (measurable_prodMk_left hS),
    infinitePi_map_sourceCtmcSelect c hc z]

/-- Lines 1456–1460 (constant intensity `λ ≡ c`): the selected waits are i.i.d.
`Exp(c)` and independent of `Z`; therefore `N` is a `PPS(0,c)` (literal counting
definition `PpsSourceCounting`) independent of `Z`, there is almost surely no
explosion, and `X_t = Z_{N_t}` for every `t ≥ 0` (the poissonization of `Z`). -/
theorem source_ctmc_constant_rate_poissonization (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → E) (hZ : ∀ k, Measurable (Z k))
    (A : E × ℕ → Ω → ℝ) (hA : ∀ q, Measurable (A q)) (c : ℝ) (hc : 0 < c)
    (hlaw : ∀ q, HasLaw (A q) (expMeasure c) P) (hiA : iIndepFun A P)
    (hZA : IndepFun (fun ω k => Z k ω) (fun ω q => A q ω) P) :
    (∀ k, HasLaw (fun ω => sourceCtmcWait Z A k ω) (expMeasure c) P) ∧
    iIndepFun (fun k ω => sourceCtmcWait Z A k ω) P ∧
    IndepFun (fun ω k => Z k ω) (fun ω k => sourceCtmcWait Z A k ω) P ∧
    PpsSourceCounting P (fun ω t => sourceCtmcCount Z A t ω) c ∧
    IndepFun (fun ω k => Z k ω) (fun ω t => sourceCtmcCount Z A t ω) P ∧
    P {ω | sourceCtmcExplosionTime Z A ω = ∞} = 1 ∧
    ∀ (t : ℝ≥0) ω, sourceCtmcState Z A t ω = Z (sourceCtmcCount Z A t ω) ω := by
  have : IsProbabilityMeasure (expMeasure c) := isProbabilityMeasure_expMeasure hc
  have hZm : Measurable (fun ω k => Z k ω) := measurable_pi_iff.mpr hZ
  have hWm : Measurable (fun ω k => sourceCtmcWait Z A k ω) :=
    measurable_pi_iff.mpr (fun k => sourceCtmcWait_measurable Z hZ A hA k)
  have hjoint := sourceCtmc_constant_rate_joint_law P Z hZ A hA c hc hlaw hiA hZA
  have hWlaw : P.map (fun ω k => sourceCtmcWait Z A k ω) =
      Measure.infinitePi (fun _ : ℕ => expMeasure c) := by
    have h := congrArg (fun μ => μ.map Prod.snd) hjoint
    rw [Measure.map_map measurable_snd (hZm.prodMk hWm)] at h
    have h' : P.map (fun ω k => sourceCtmcWait Z A k ω) = _ := h
    rw [h', Measure.map_snd_prod]
    simp
  have hWhas : HasLaw (fun ω k => sourceCtmcWait Z A k ω)
      (Measure.infinitePi (fun _ : ℕ => expMeasure c)) P := ⟨hWm.aemeasurable, hWlaw⟩
  have hWk : ∀ k, HasLaw (fun ω => sourceCtmcWait Z A k ω) (expMeasure c) P := by
    intro k
    have := (measurePreserving_eval_infinitePi (fun _ : ℕ => expMeasure c) k).comp_hasLaw hWhas
    exact this
  have hiW : iIndepFun (fun k ω => sourceCtmcWait Z A k ω) P :=
    (iIndepFun_iff_hasLaw_Pi_infinitePi hWk hWm.aemeasurable).mpr hWhas
  have hZW : IndepFun (fun ω k => Z k ω) (fun ω k => sourceCtmcWait Z A k ω) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hZm.aemeasurable hWm.aemeasurable, hWlaw]
    exact hjoint
  have hcountm : Measurable (fun (w : ℕ → ℝ) (t : ℝ) => sourcePoissonCount w t) :=
    measurable_pi_iff.mpr (fun t => measurable_sourcePoissonCount t)
  refine ⟨hWk, hiW, hZW, ?_, ?_, ?_, fun t ω => rfl⟩
  · exact ⟨fun k ω => sourceCtmcWait Z A k ω,
      fun k => sourceCtmcWait_measurable Z hZ A hA k, hWk, hiW,
      Filter.Eventually.of_forall (fun ω t _ => rfl)⟩
  · exact hZW.comp measurable_id hcountm
  · have hgood := sourcePoisson_clock_good_ae P (fun k ω => sourceCtmcWait Z A k ω) c hc hWk hiW
    have hm := (source_ctmc_explosion_time_measurable Z hZ A hA).1
    have hae : ∀ᵐ ω ∂P, sourceCtmcExplosionTime Z A ω = ∞ := by
      filter_upwards [hgood] with ω hω
      obtain ⟨hpos, hunb⟩ := hω
      rw [sourceCtmc_explosion_eq_iSup Z A ω (fun k => (hpos k).le)]
      apply ENNReal.eq_top_of_forall_nnreal_le
      intro r
      obtain ⟨n, hn⟩ := hunb (r : ℝ)
      calc (r : ℝ≥0∞) = ENNReal.ofReal (r : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
        _ ≤ ENNReal.ofReal (sourceCtmcJumpTime Z A n ω) := ENNReal.ofReal_le_ofReal hn.le
        _ ≤ _ := le_iSup (fun n => ENNReal.ofReal (sourceCtmcJumpTime Z A n ω)) n
    have h := (ae_iff_measure_eq (p := fun ω => sourceCtmcExplosionTime Z A ω = ∞)
      (hm (measurableSet_singleton ∞)).nullMeasurableSet).mp hae
    rw [measure_univ] at h
    exact h

open ProSto.Markov in
/-- Powers of the successor kernel `P(z,·) = δ_{z+1}` on `ℕ`. -/
theorem countableKernelPower_succ_kernel (n x y : ℕ) :
    countableKernelPower (fun z y : ℕ => if y = z + 1 then (1 : ℝ≥0∞) else 0) n x y =
      if y = x + n then 1 else 0 := by
  induction n generalizing y with
  | zero => simp [countableKernelPower, eq_comm]
  | succ n ih =>
    change (∑' z, countableKernelPower _ n x z * _) = _
    simp_rw [ih]
    rw [tsum_eq_single (x + n) (fun z hz => by simp [hz])]
    simp [← add_assoc]

open ProSto.Markov in
/-- Lines 1460–1464: with `E = ℕ`, `Law(Z_0) = δ_0` and `P(z,·) = δ_{z+1}` (and
constant intensity), almost surely `X_t = N_t` for every `t ≥ 0`, where `N` is the
`PPS(0,c)` of `source_ctmc_constant_rate_poissonization`. -/
theorem source_ctmc_constant_rate_counting_case (S : SourceMarkovProcess Ω ℕ)
    (h0 : S.initialLaw = fun z => if z = 0 then 1 else 0)
    (hP : S.transition = fun z y => if y = z + 1 then 1 else 0)
    (A : ℕ × ℕ → Ω → ℝ) (hA : ∀ q, Measurable (A q)) (c : ℝ) (hc : 0 < c)
    (hlaw : ∀ q, HasLaw (A q) (expMeasure c) S.measure) (hiA : iIndepFun A S.measure)
    (hZA : IndepFun S.trajectory (fun ω q => A q ω) S.measure) :
    PpsSourceCounting S.measure
        (fun ω t => sourceCtmcCount (fun k ω => S.trajectory ω k) A t ω) c ∧
      ∀ᵐ ω ∂S.measure, ∀ t : ℝ≥0,
        sourceCtmcState (fun k ω => S.trajectory ω k) A t ω =
          sourceCtmcCount (fun k ω => S.trajectory ω k) A t ω := by
  have := S.probability
  have hZ : ∀ k, Measurable (fun ω => S.trajectory ω k) :=
    fun k => (measurable_pi_apply k).comp S.measurable_trajectory
  have hpois := source_ctmc_constant_rate_poissonization S.measure
    (fun k ω => S.trajectory ω k) hZ A hA c hc hlaw hiA hZA
  refine ⟨hpois.2.2.2.1, ?_⟩
  have hn : ∀ n : ℕ, ∀ᵐ ω ∂S.measure, S.trajectory ω n = n := by
    intro n
    have hjoint := sourceMarkovProcess_initial_final_joint S n 0 n
    rw [h0, hP, countableKernelPower_succ_kernel] at hjoint
    simp only [ite_true, zero_add, one_mul] at hjoint
    have hsub : {ω | S.trajectory ω 0 = 0 ∧ S.trajectory ω n = n} ⊆
        {ω | S.trajectory ω n = n} := fun ω h => h.2
    have hle := measure_mono (μ := S.measure) hsub
    rw [hjoint] at hle
    have h1 : S.measure {ω | S.trajectory ω n = n} = 1 :=
      le_antisymm prob_le_one hle
    rw [ae_iff_measure_eq (p := fun ω => S.trajectory ω n = n)
      ((hZ n) (measurableSet_singleton n)).nullMeasurableSet, measure_univ]
    exact h1
  filter_upwards [ae_all_iff.mpr hn] with ω hω t
  exact hω _

end ProSto.Poisson
end
