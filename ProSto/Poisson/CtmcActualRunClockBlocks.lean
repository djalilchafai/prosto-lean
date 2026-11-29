import ProSto.Poisson.CtmcActualRunHistoryWeights

/-! Joint Gamma block laws for the original global-step array along a fixed
finite run history. Global indices keep distinct blocks independent even
when a state is revisited in a later run. -/
open MeasureTheory ProbabilityTheory Set Classical
open scoped ENNReal
set_option autoImplicit false
noncomputable section
namespace ProSto.Poisson

theorem sourceCtmc_finite_exp_sum_law (rate : ℝ) (hr : 0 < rate) (m : ℕ) :
    HasLaw (fun w : Fin (m+1) → ℝ => ∑ i, w i)
      (gammaMeasure ((m : ℝ)+1) rate) (Measure.pi (fun _ : Fin (m+1) => expMeasure rate)) := by
  letI := isProbabilityMeasure_expMeasure hr
  let W := sourcePoissonWaitLaw rate
  have hv : HasLaw (fun w : ℕ → ℝ => fun i : Fin (m+1) => w i.val)
      (Measure.pi (fun _ : Fin (m+1) => expMeasure rate)) W := by
    refine ⟨(measurable_pi_iff.mpr (fun i => measurable_pi_apply i.val)).aemeasurable,?_⟩
    exact (Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : ℕ => expMeasure rate) (f := fun i : Fin (m+1) => i.val)
      (by intro i j h; exact Fin.ext h)).trans (Measure.infinitePi_eq_pi _)
  letI := sourcePoissonWaitLaw_isProbability rate hr
  have hs := hasLaw_partialSum_exp_iid W (fun i w => w i) rate hr
    (sourcePoissonWaitLaw_independent rate hr) (sourcePoissonWaitLaw_coordinate_law rate hr) m
  have hm : Measurable (fun w : Fin (m+1) → ℝ => ∑ i, w i) := by fun_prop
  refine ⟨hm.aemeasurable,?_⟩
  rw [← hv.map_eq,Measure.map_map hm (measurable_pi_iff.mpr (fun i => measurable_pi_apply i.val))]
  have he : (fun w : Fin (m+1) → ℝ => ∑ i, w i) ∘
      (fun w : ℕ → ℝ => fun i : Fin (m+1) => w i.val) =
      fun w => ∑ i ∈ Finset.range (m+1), w i := by
    funext w
    exact Fin.sum_univ_eq_sum_range w (m+1)
  rw [he]
  exact hs.map_eq

/-- Actual state/global-step coordinate for a member of a fixed run block. -/
def sourceCtmcRunCoordinate {E : Type*} (x : ℕ → E) (m : ℕ → ℕ) (r : ℕ)
    (q : (j : Fin r) × Fin (m j.val+1)) : E × ℕ :=
  (x q.1.val,sourceCtmcRunBoundary m q.1.val+q.2.val)

theorem sourceCtmcRunCoordinate_injective {E : Type*} (x : ℕ → E) (m : ℕ → ℕ) (r : ℕ) :
    Function.Injective (sourceCtmcRunCoordinate x m r) := by
  intro p q he
  have hglobal : sourceCtmcRunBoundary m p.1.val+p.2.val =
      sourceCtmcRunBoundary m q.1.val+q.2.val := congrArg Prod.snd he
  have hj : p.1 = q.1 := by
    apply Fin.ext
    by_contra hn
    have hb := (sourceCtmcRunBoundary_strictMono m).monotone
    rcases lt_or_gt_of_ne hn with hpq | hqp
    · have hmono := hb (show p.1.val+1 ≤ q.1.val by omega)
      rw [sourceCtmcRunBoundary_succ] at hmono
      have hlt := p.2.isLt
      omega
    · have hmono := hb (show q.1.val+1 ≤ p.1.val by omega)
      rw [sourceCtmcRunBoundary_succ] at hmono
      have hlt := q.2.isLt
      omega
  cases p with
  | mk j i =>
    cases q with
    | mk k l =>
      dsimp only at hj hglobal
      subst k
      have hil : i = l := by apply Fin.ext; omega
      subst l
      rfl

def sourceCtmcFixedRunSums {Ω E : Type*} (A : E × ℕ → Ω → ℝ)
    (x : ℕ → E) (m : ℕ → ℕ) (r : ℕ) (ω : Ω) (j : Fin r) : ℝ :=
  ∑ i : Fin (m j.val+1), A (x j.val,sourceCtmcRunBoundary m j.val+i.val) ω

variable {Ω E : Type*} [MeasurableSpace Ω]

theorem sourceCtmcFixedRunSums_measurable (A : E × ℕ → Ω → ℝ)
    (hA : ∀ q, Measurable (A q)) (x : ℕ → E) (m : ℕ → ℕ) (r : ℕ) :
    Measurable (sourceCtmcFixedRunSums A x m r) := by
  apply measurable_pi_iff.mpr
  intro j
  exact Finset.measurable_sum _ (fun i _ => hA _)

/-- Product Gamma law of the actual disjoint blocks of the original array. -/
theorem sourceCtmcFixedRunSums_law (P : Measure Ω) [IsProbabilityMeasure P]
    (A : E × ℕ → Ω → ℝ) (hA : ∀ q, Measurable (A q)) (rate : E → ℝ)
    (hr : ∀ x, 0 < rate x)
    (hlaw : ∀ q, HasLaw (A q) (expMeasure (rate q.1)) P) (hi : iIndepFun A P)
    (x : ℕ → E) (m : ℕ → ℕ) (r : ℕ) :
    HasLaw (sourceCtmcFixedRunSums A x m r)
      (Measure.pi (fun j : Fin r => gammaMeasure ((m j.val : ℝ)+1) (rate (x j.val)))) P := by
  letI : ∀ q : E × ℕ, IsProbabilityMeasure (expMeasure (rate q.1)) := fun q => isProbabilityMeasure_expMeasure (hr q.1)
  letI : ∀ j : Fin r, ∀ _ : Fin (m j.val+1), IsProbabilityMeasure (expMeasure (rate (x j.val))) :=
    fun j _ => isProbabilityMeasure_expMeasure (hr (x j.val))
  let X : (j : Fin r) → Fin (m j.val+1) → Type := fun _ _ => ℝ
  let μ : (j : Fin r) → Fin (m j.val+1) → Measure ℝ := fun j _ => expMeasure (rate (x j.val))
  letI : ∀ (j : Fin r) (i : Fin (m j.val+1)), IsProbabilityMeasure (μ j i) :=
    fun j _ => isProbabilityMeasure_expMeasure (hr (x j.val))
  have hraw := (hi.precomp (sourceCtmcRunCoordinate_injective x m r)).hasLaw_infinitePi
    (fun q => hlaw (sourceCtmcRunCoordinate x m r q))
    ((measurable_pi_iff.mpr (fun q => hA _)).aemeasurable)
  have hcur : MeasurePreserving (MeasurableEquiv.piCurry X)
      (Measure.infinitePi (fun q : (j : Fin r) × Fin (m j.val+1) => μ q.1 q.2))
      (Measure.infinitePi (fun j : Fin r => Measure.infinitePi (μ j))) :=
    ⟨(MeasurableEquiv.piCurry X).measurable,Measure.infinitePi_map_piCurry μ (hμ := fun j _ => isProbabilityMeasure_expMeasure (hr (x j.val)))⟩
  have hv := hcur.hasLaw.fun_comp hraw
  change HasLaw (fun ω => (MeasurableEquiv.piCurry X) (fun q => A (sourceCtmcRunCoordinate x m r q) ω))
    (Measure.infinitePi (fun j : Fin r => Measure.infinitePi (μ j))) P at hv
  have hinner (j : Fin r) : Measure.infinitePi (μ j) = Measure.pi (μ j) :=
    Measure.infinitePi_eq_pi (μ j) (hμ := fun _ => isProbabilityMeasure_expMeasure (hr (x j.val)))
  letI : ∀ j : Fin r, IsProbabilityMeasure (Measure.infinitePi (μ j)) := fun j => by
    change IsProbabilityMeasure (Measure.infinitePi (fun _ : Fin (m j.val+1) => expMeasure (rate (x j.val))))
    letI := isProbabilityMeasure_expMeasure (hr (x j.val))
    infer_instance
  rw [Measure.infinitePi_eq_pi] at hv
  simp_rw [hinner] at hv
  have hsummeas : Measurable (fun v : (j : Fin r) → (Fin (m j.val+1) → ℝ) => fun j => ∑ i, v j i) := by fun_prop
  have hsumlaw : HasLaw (fun v : (j : Fin r) → (Fin (m j.val+1) → ℝ) => fun j => ∑ i, v j i)
      (Measure.pi (fun j : Fin r => gammaMeasure ((m j.val : ℝ)+1) (rate (x j.val))))
      (Measure.pi (fun j : Fin r => Measure.pi (μ j))) := by
    refine ⟨hsummeas.aemeasurable,?_⟩
    have hs (j : Fin r) := sourceCtmc_finite_exp_sum_law (rate (x j.val)) (hr (x j.val)) (m j.val)
    letI (j : Fin r) : IsFiniteMeasure ((Measure.pi (μ j)).map (fun v => ∑ i, v i)) := by
      rw [(hs j).map_eq]
      exact (hs j).isFiniteMeasure_iff.mp inferInstance
    rw [Measure.pi_map_pi (fun j => (show Measurable (fun v : Fin (m j.val+1) → ℝ => ∑ i, v i) by fun_prop).aemeasurable)]
    congr 1
    funext j
    exact (hs j).map_eq
  exact hsumlaw.fun_comp hv

end ProSto.Poisson
