import Mathlib.Probability.Martingale.Convergence
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.InfinitePi

/-! Model of problem « Renforcement », `examen-prosto-2024-2025.tex`
lines 344–373 (and its solution, lines 740–835).

Encoding. The path `α` is `true` and the path `β` is `false`. The state
after the `n`-th passage is the triple `(X_n, A_n, B_n) ∈ Bool × ℝ × ℝ`.
The uniform variables are `U : ℕ → Ω → [0,1]`; the source family
`(U_{n+1})_{n ∈ ℕ}` is `fun n => U (n+1)` (the value `U 0` is never used by
the dynamics, and the source sets `U_0 = 0` in question 3b). The
reinforcement function `r` is an arbitrary real function; each question
fixes it (`x`, `1+x`, `ρ x`).

The canonical filtration of the sequence `U` is
`ℱ_n = σ(U_1, …, U_n)` (`= σ(U_0, …, U_n)` when `U_0 = 0`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology unitInterval

noncomputable section

namespace ProSto.Martingales

/-- One passage (source display, lines 355–362): path `α` (`true`) if
`U_{n+1} ≤ A_n/(A_n+B_n)`, reinforcing `A`; otherwise path `β`. -/
def reinfStep (r : ℝ → ℝ) (s : Bool × ℝ × ℝ) (u : I) : Bool × ℝ × ℝ :=
  if (u : ℝ) ≤ s.2.1 / (s.2.1 + s.2.2) then (true, r s.2.1, s.2.2)
  else (false, s.2.1, r s.2.2)

/-- The trajectory `(X_n, A_n, B_n)` driven by the uniform sequence `u`,
with `X_0 = x0` and `A_0 = B_0 = 1`; step `n+1` uses `u (n+1) = U_{n+1}`. -/
def reinfPath (r : ℝ → ℝ) (x0 : Bool) (u : ℕ → I) : ℕ → Bool × ℝ × ℝ
  | 0 => (x0, 1, 1)
  | n + 1 => reinfStep r (reinfPath r x0 u n) (u (n + 1))

theorem reinfPath_succ_fst (r : ℝ → ℝ) (x0 : Bool) (u : ℕ → I) (n : ℕ) :
    (reinfPath r x0 u (n + 1)).1 = decide ((u (n + 1) : ℝ) ≤
      (reinfPath r x0 u n).2.1 / ((reinfPath r x0 u n).2.1 + (reinfPath r x0 u n).2.2)) := by
  simp only [reinfPath, reinfStep]; split_ifs with h <;> simp [h]

theorem reinfPath_succ_snd (r : ℝ → ℝ) (x0 : Bool) (u : ℕ → I) (n : ℕ) :
    (reinfPath r x0 u (n + 1)).2 =
      if (reinfPath r x0 u (n + 1)).1 = true then
        (r (reinfPath r x0 u n).2.1, (reinfPath r x0 u n).2.2)
      else ((reinfPath r x0 u n).2.1, r (reinfPath r x0 u n).2.2) := by
  simp only [reinfPath, reinfStep]; split_ifs <;> simp_all

/-- `S_n(α) = ∑_{k=1}^n 1_{X_k = α}`. -/
def reinfSα (p : ℕ → Bool × ℝ × ℝ) (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, if (p (k + 1)).1 = true then 1 else 0

/-- `S_n(β) = ∑_{k=1}^n 1_{X_k = β}`. -/
def reinfSβ (p : ℕ → Bool × ℝ × ℝ) (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, if (p (k + 1)).1 = false then 1 else 0

/-- Lines 372–373: `S_0(α) = S_0(β) = 0` and `S_n(α) + S_n(β) = n`. -/
theorem reinfS_zero_and_sum (p : ℕ → Bool × ℝ × ℝ) (n : ℕ) :
    reinfSα p 0 = 0 ∧ reinfSβ p 0 = 0 ∧ reinfSα p n + reinfSβ p n = n := by
  refine ⟨rfl, rfl, ?_⟩
  unfold reinfSα reinfSβ
  rw [← Finset.sum_add_distrib]
  simp only [Finset.sum_congr rfl (fun k _ => show
    ((if (p (k + 1)).1 = true then 1 else 0) + (if (p (k + 1)).1 = false then 1 else 0) : ℕ) = 1 by
      cases (p (k + 1)).1 <;> simp)]
  simp

theorem reinfSα_succ (p : ℕ → Bool × ℝ × ℝ) (n : ℕ) :
    reinfSα p (n + 1) = reinfSα p n + if (p (n + 1)).1 = true then 1 else 0 :=
  Finset.sum_range_succ _ _

theorem reinfSβ_succ (p : ℕ → Bool × ℝ × ℝ) (n : ℕ) :
    reinfSβ p (n + 1) = reinfSβ p n + if (p (n + 1)).1 = false then 1 else 0 :=
  Finset.sum_range_succ _ _

/-- `Δ_n = S_n(α) - S_n(β)` (line 416). -/
def reinfΔ (p : ℕ → Bool × ℝ × ℝ) (n : ℕ) : ℤ := (reinfSα p n : ℤ) - reinfSβ p n

theorem reinfΔ_zero (p : ℕ → Bool × ℝ × ℝ) : reinfΔ p 0 = 0 := rfl

theorem reinfΔ_succ (p : ℕ → Bool × ℝ × ℝ) (n : ℕ) :
    reinfΔ p (n + 1) = reinfΔ p n + if (p (n + 1)).1 = true then 1 else -1 := by
  unfold reinfΔ
  rw [reinfSα_succ, reinfSβ_succ]
  cases (p (n + 1)).1 <;> simp <;> ring

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- The canonical filtration of the uniform sequence: `ℱ_n = σ(U_1,…,U_n)`. -/
def reinfFiltration (U : ℕ → Ω → I) (hU : ∀ n, Measurable (U n)) : Filtration ℕ mΩ where
  seq n := ⨆ j ∈ Iio n, MeasurableSpace.comap (U (j + 1)) inferInstance
  mono' _ _ hij := biSup_mono fun _ hk => lt_of_lt_of_le hk hij
  le' _ := iSup₂_le fun j _ => (hU (j + 1)).comap_le

theorem reinfFiltration_U_measurable (U : ℕ → Ω → I) (hU : ∀ n, Measurable (U n)) (n : ℕ) :
    Measurable[reinfFiltration U hU (n + 1)] (U (n + 1)) := by
  rw [measurable_iff_comap_le]
  exact le_iSup₂ (f := fun j (_ : j ∈ Iio (n + 1)) =>
    MeasurableSpace.comap (U (j + 1)) inferInstance) n (show n < n + 1 by omega)

/-- `σ(U_0,…,U_n) = σ(U_1,…,U_n)` when `U_0` is the constant `0`
(line 417, `U_0 = 0`). -/
theorem reinfFiltration_eq_natural (U : ℕ → Ω → I) (hU : ∀ n, Measurable (U n))
    (hU0 : ∀ ω, U 0 ω = 0) (n : ℕ) :
    Filtration.natural U (fun i => (hU i).stronglyMeasurable) n = reinfFiltration U hU n := by
  change (⨆ j ≤ n, MeasurableSpace.comap (U j) inferInstance) =
    ⨆ j ∈ Iio n, MeasurableSpace.comap (U (j + 1)) inferInstance
  apply le_antisymm
  · refine iSup₂_le fun j hj => ?_
    rcases j with _ | j
    · have : U 0 = fun _ => (0 : I) := funext hU0
      rw [this, MeasurableSpace.comap_const]; exact bot_le
    · exact le_iSup₂ (f := fun j (_ : j ∈ Iio n) =>
        MeasurableSpace.comap (U (j + 1)) inferInstance) j (show j < n by omega)
  · refine iSup₂_le fun j hj => ?_
    exact le_iSup₂ (f := fun j (_ : j ≤ n) => MeasurableSpace.comap (U j) inferInstance) (j + 1)
      (show j + 1 ≤ n from hj)

section Measurability

variable (r : ℝ → ℝ) (hr : Measurable r) (x0 : Bool)
include hr

theorem reinfStep_measurable : Measurable (fun z : (Bool × ℝ × ℝ) × I => reinfStep r z.1 z.2) := by
  unfold reinfStep
  refine Measurable.ite ?_ ?_ ?_
  · exact measurableSet_le (measurable_subtype_coe.comp measurable_snd)
      ((measurable_fst.comp (measurable_snd.comp measurable_fst)).div
        ((measurable_fst.comp (measurable_snd.comp measurable_fst)).add
          (measurable_snd.comp (measurable_snd.comp measurable_fst))))
  · exact measurable_const.prodMk ((hr.comp (measurable_fst.comp (measurable_snd.comp measurable_fst))).prodMk
      (measurable_snd.comp (measurable_snd.comp measurable_fst)))
  · exact measurable_const.prodMk ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
      (hr.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))))

/-- The state at time `n` is `ℱ_n`-measurable. -/
theorem reinfPath_adapted (U : ℕ → Ω → I) (hU : ∀ n, Measurable (U n)) (n : ℕ) :
    Measurable[reinfFiltration U hU n] (fun ω => reinfPath r x0 (fun k => U k ω) n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have h1 : Measurable[reinfFiltration U hU (n + 1)]
        (fun ω => reinfPath r x0 (fun k => U k ω) n) :=
      ih.mono ((reinfFiltration U hU).mono (Nat.le_succ n)) le_rfl
    exact (reinfStep_measurable r hr).comp (h1.prodMk (reinfFiltration_U_measurable U hU n))

theorem reinfPath_measurable (U : ℕ → Ω → I) (hU : ∀ n, Measurable (U n)) (n : ℕ) :
    Measurable (fun ω => reinfPath r x0 (fun k => U k ω) n) :=
  (reinfPath_adapted r hr x0 U hU n).mono ((reinfFiltration U hU).le n) le_rfl

theorem reinfSα_adapted (U : ℕ → Ω → I) (hU : ∀ n, Measurable (U n)) (n : ℕ) :
    Measurable[reinfFiltration U hU n] (fun ω => reinfSα (reinfPath r x0 (fun k => U k ω)) n) := by
  unfold reinfSα
  refine Finset.measurable_sum _ fun k hk => ?_
  have hk' : k + 1 ≤ n := Finset.mem_range.mp hk
  have h := (reinfPath_adapted r hr x0 U hU (k + 1)).mono ((reinfFiltration U hU).mono hk') le_rfl
  exact (measurable_of_countable (fun b : Bool => if b = true then (1 : ℕ) else 0)).comp
    (measurable_fst.comp h)

theorem reinfSβ_adapted (U : ℕ → Ω → I) (hU : ∀ n, Measurable (U n)) (n : ℕ) :
    Measurable[reinfFiltration U hU n] (fun ω => reinfSβ (reinfPath r x0 (fun k => U k ω)) n) := by
  unfold reinfSβ
  refine Finset.measurable_sum _ fun k hk => ?_
  have hk' : k + 1 ≤ n := Finset.mem_range.mp hk
  have h := (reinfPath_adapted r hr x0 U hU (k + 1)).mono ((reinfFiltration U hU).mono hk') le_rfl
  exact (measurable_of_countable (fun b : Bool => if b = false then (1 : ℕ) else 0)).comp
    (measurable_fst.comp h)

end Measurability

section Independence

variable (P : Measure Ω) [IsProbabilityMeasure P] (U : ℕ → Ω → I) (hU : ∀ n, Measurable (U n))
  (hind : iIndepFun (fun n => U (n + 1)) P)

omit [IsProbabilityMeasure P] in
include hind in
/-- The past `ℱ_n` is independent of the next uniform `U_{n+1}`. -/
theorem reinfFiltration_indep_next (n : ℕ) :
    Indep (reinfFiltration U hU n) (MeasurableSpace.comap (U (n + 1)) inferInstance) P := by
  have h := indep_iSup_of_disjoint (m := fun j => MeasurableSpace.comap (U (j + 1)) inferInstance)
    (fun j => (hU (j + 1)).comap_le) hind (S := Iio n) (T := {n})
    (Set.disjoint_singleton_right.mpr (lt_irrefl n))
  simp only [mem_singleton_iff, iSup_iSup_eq_left] at h
  exact h

include hind in
/-- Key computation: for an `ℱ_n`-measurable `Y` with values in `[0,1]` and
`A ∈ ℱ_n`, `ℙ(A ∩ {U_{n+1} ≤ Y}) = 𝔼(1_A Y)`. -/
theorem reinf_measure_inter_le (hlaw : ∀ n, HasLaw (U (n + 1)) volume P) (n : ℕ)
    (Y : Ω → ℝ) (hY : Measurable[reinfFiltration U hU n] Y) (h01 : ∀ ω, Y ω ∈ Icc (0 : ℝ) 1)
    (s : Set Ω) (hs : MeasurableSet[reinfFiltration U hU n] s) :
    P (s ∩ {ω | (U (n + 1) ω : ℝ) ≤ Y ω}) = ∫⁻ ω in s, ENNReal.ofReal (Y ω) ∂P := by
  classical
  set ℱ := reinfFiltration U hU
  let Z : Ω → ℝ × ℝ := fun ω => (Y ω, s.indicator (fun _ => (1 : ℝ)) ω)
  have hZF : Measurable[ℱ n] Z := hY.prodMk (measurable_const.indicator hs)
  have hZ : Measurable Z := hZF.mono (ℱ.le n) le_rfl
  have hI : IndepFun Z (U (n + 1)) P :=
    indep_of_indep_of_le_left (reinfFiltration_indep_next P U hU hind n) hZF.comap_le
  have hjoint := (indepFun_iff_map_prod_eq_prod_map_map hZ.aemeasurable
    (hU (n + 1)).aemeasurable).mp hI
  rw [(hlaw n).map_eq] at hjoint
  let T : Set ((ℝ × ℝ) × I) := {p | p.1.2 = 1 ∧ (p.2 : ℝ) ≤ p.1.1}
  have hT : MeasurableSet T :=
    (measurableSet_eq_fun (measurable_snd.comp measurable_fst) measurable_const).inter
      (measurableSet_le (measurable_subtype_coe.comp measurable_snd)
        (measurable_fst.comp measurable_fst))
  have hpre : s ∩ {ω | (U (n + 1) ω : ℝ) ≤ Y ω} = (fun ω => (Z ω, U (n + 1) ω)) ⁻¹' T := by
    ext ω
    by_cases h : ω ∈ s <;> simp [T, Z, h]
  have hslice (z : ℝ × ℝ) (hz : z.1 ∈ Icc (0 : ℝ) 1) :
      volume (Prod.mk z ⁻¹' T) = if z.2 = 1 then ENNReal.ofReal z.1 else 0 := by
    by_cases h2 : z.2 = 1
    · have : Prod.mk z ⁻¹' T = Iic (⟨z.1, hz⟩ : I) := by
        ext u; simp [T, h2, ← Subtype.coe_le_coe]
      rw [this, unitInterval.volume_Iic]; simp [h2]
    · have : Prod.mk z ⁻¹' T = ∅ := by ext u; simp [T, h2]
      rw [this, measure_empty]; simp [h2]
  rw [hpre, ← Measure.map_apply (hZ.prodMk (hU (n + 1))) hT, hjoint,
    Measure.prod_apply hT, lintegral_map (measurable_measure_prodMk_left hT) hZ,
    ← lintegral_indicator (ℱ.le n s hs)]
  refine lintegral_congr fun ω => ?_
  rw [hslice (Z ω) (h01 ω)]
  by_cases h : ω ∈ s <;> simp [Z, h]

include hind in
/-- Conditional probability of the next choice: if `Y` is `ℱ_n`-measurable
with values in `[0,1]`, then `ℙ(U_{n+1} ≤ Y | ℱ_n) = Y` almost surely. -/
theorem reinf_condExp_indicator_le (hlaw : ∀ n, HasLaw (U (n + 1)) volume P) (n : ℕ)
    (Y : Ω → ℝ) (hY : Measurable[reinfFiltration U hU n] Y) (h01 : ∀ ω, Y ω ∈ Icc (0 : ℝ) 1) :
    P[(fun ω => if (U (n + 1) ω : ℝ) ≤ Y ω then (1 : ℝ) else 0) | reinfFiltration U hU n]
      =ᵐ[P] Y := by
  set ℱ := reinfFiltration U hU
  have hYm : Measurable Y := hY.mono (ℱ.le n) le_rfl
  have hYb : Integrable Y P :=
    (integrable_const (1 : ℝ)).mono' hYm.aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (h01 ω).1]; exact (h01 ω).2)
  have hset : MeasurableSet {ω | (U (n + 1) ω : ℝ) ≤ Y ω} :=
    measurableSet_le (measurable_subtype_coe.comp (hU (n + 1))) hYm
  have hfun : (fun ω => if (U (n + 1) ω : ℝ) ≤ Y ω then (1 : ℝ) else 0) =
      {ω | (U (n + 1) ω : ℝ) ≤ Y ω}.indicator (fun _ => 1) := by
    funext ω; simp [Set.indicator_apply]
  have hint : Integrable (fun ω => if (U (n + 1) ω : ℝ) ≤ Y ω then (1 : ℝ) else 0) P := by
    rw [hfun]; exact (integrable_const 1).indicator hset
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le n) hint
    (fun s _ _ => hYb.integrableOn) (fun s hs _ => ?_) hY.stronglyMeasurable.aestronglyMeasurable).symm
  rw [hfun, integral_indicator_const _ hset, smul_eq_mul, mul_one,
    measureReal_restrict_apply hset, Set.inter_comm, measureReal_def,
    reinf_measure_inter_le P U hU hind hlaw n Y hY h01 s hs,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => (h01 ω).1)
      hYm.aestronglyMeasurable]

end Independence

/-- The hypotheses are satisfiable: on the infinite product of uniform laws,
the coordinates are measurable, `(U_{n+1})` is i.i.d. uniform on `[0,1]`. -/
theorem reinf_canonical_model :
    IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => (volume : Measure I))) ∧
      (∀ n, Measurable (fun ω : ℕ → I => ω n)) ∧
      iIndepFun (fun n (ω : ℕ → I) => ω (n + 1))
        (Measure.infinitePi (fun _ : ℕ => (volume : Measure I))) ∧
      ∀ n, HasLaw (fun ω : ℕ → I => ω (n + 1)) volume
        (Measure.infinitePi (fun _ : ℕ => (volume : Measure I))) := by
  refine ⟨inferInstance, fun n => measurable_pi_apply n, ?_, fun n =>
    (measurePreserving_eval_infinitePi (fun _ : ℕ => (volume : Measure I)) (n + 1)).hasLaw⟩
  have hi : iIndepFun (fun n (ω : ℕ → I) => ω n)
      (Measure.infinitePi (fun _ : ℕ => (volume : Measure I))) :=
    iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)
  exact hi.precomp (g := fun n => n + 1) (fun a b h => by simpa using h)

/-- The model of lines 344–373: for every reinforcement function `r`, every
starting path `X_0` and every sequence of uniforms, the trajectory starts at
`(X_0, 1, 1)` and follows the displayed recursion (lines 355–362);
`S_n(α)`, `S_n(β)` are the passage counts (lines 367–371) with
`S_0(α) = S_0(β) = 0` and `S_n(α) + S_n(β) = n` (lines 372–373). The
hypotheses on the uniforms (`(U_{n+1})` i.i.d. uniform on `[0,1]`,
lines 363–364) are satisfiable on the canonical product space. -/
theorem source_exam2425_reinforcement_model :
    (∀ (r : ℝ → ℝ) (x0 : Bool) (u : ℕ → I),
      reinfPath r x0 u 0 = (x0, 1, 1) ∧
      (∀ n, reinfPath r x0 u (n + 1) =
        if (u (n + 1) : ℝ) ≤ (reinfPath r x0 u n).2.1 /
            ((reinfPath r x0 u n).2.1 + (reinfPath r x0 u n).2.2)
        then (true, r (reinfPath r x0 u n).2.1, (reinfPath r x0 u n).2.2)
        else (false, (reinfPath r x0 u n).2.1, r (reinfPath r x0 u n).2.2)) ∧
      (∀ n, reinfSα (reinfPath r x0 u) n =
          ∑ k ∈ Finset.Icc 1 n, (if (reinfPath r x0 u k).1 = true then 1 else 0) ∧
        reinfSβ (reinfPath r x0 u) n =
          ∑ k ∈ Finset.Icc 1 n, (if (reinfPath r x0 u k).1 = false then 1 else 0)) ∧
      reinfSα (reinfPath r x0 u) 0 = 0 ∧ reinfSβ (reinfPath r x0 u) 0 = 0 ∧
      ∀ n, reinfSα (reinfPath r x0 u) n + reinfSβ (reinfPath r x0 u) n = n) ∧
    (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => (volume : Measure I))) ∧
      (∀ n, Measurable (fun ω : ℕ → I => ω n)) ∧
      iIndepFun (fun n (ω : ℕ → I) => ω (n + 1))
        (Measure.infinitePi (fun _ : ℕ => (volume : Measure I))) ∧
      ∀ n, HasLaw (fun ω : ℕ → I => ω (n + 1)) volume
        (Measure.infinitePi (fun _ : ℕ => (volume : Measure I)))) := by
  refine ⟨fun r x0 u => ⟨rfl, fun n => rfl, fun n => ⟨?_, ?_⟩, rfl, rfl,
    fun n => (reinfS_zero_and_sum _ n).2.2⟩, reinf_canonical_model⟩
  · unfold reinfSα
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun k => if (reinfPath r x0 u k).1 = true then 1 else 0)]
    rfl
  · unfold reinfSβ
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun k => if (reinfPath r x0 u k).1 = false then 1 else 0)]
    rfl

end ProSto.Martingales
