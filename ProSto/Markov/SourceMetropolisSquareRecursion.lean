import ProSto.Markov.SourceMetropolisUniformUpdate
import ProSto.Markov.SourceMarkovProcessLawTransfer

/-! The archived two-uniform Metropolis recursion, with the original iid inputs. -/
open MeasureTheory ProbabilityTheory ProSto.Gaussian
open scoped ENNReal ProbabilityTheory
noncomputable section
namespace ProSto.Markov
variable {E Ω : Type*} [Countable E] [DecidableEq E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [MeasurableSpace Ω]

def metropolisSquarePath (f : (ℝ × ℝ) → E) (d : E → (ℝ × ℝ) → E) (w : ℕ → ℝ × ℝ) : ℕ → E
  | 0 => f (w 0)
  | k+1 => d (metropolisSquarePath f d w k) (w (k+1))

section
variable (f : (ℝ × ℝ) → E) (d : E → (ℝ × ℝ) → E) (mf : Measurable f)
  (md : Measurable fun p : E × (ℝ × ℝ) => d p.1 p.2)

include mf md in
private lemma pathMeasurable (V : ℕ → Ω → (ℝ × ℝ)) (hm : ∀ j, Measurable (V j)) (k : ℕ) :
    Measurable (fun ω => metropolisSquarePath f d (fun j => V j ω) k) := by
  induction k with
  | zero => exact mf.comp (hm 0)
  | succ k ih => exact md.comp (ih.prodMk (hm (k+1)))

private lemma pathCongr (v w : ℕ → (ℝ × ℝ)) (k : ℕ) (h : ∀ j ≤ k, v j = w j) :
    metropolisSquarePath f d v k = metropolisSquarePath f d w k := by
  induction k with
  | zero => exact congrArg f (h 0 le_rfl)
  | succ k ih => rw [metropolisSquarePath, metropolisSquarePath, ih (fun j hj => h j (by omega)), h (k+1) le_rfl]

include mf md in
private lemma historyIndep (P : Measure Ω) (V : ℕ → Ω → (ℝ × ℝ))
    (hm : ∀ j, Measurable (V j)) (hi : iIndepFun V P) (n : ℕ) :
    IndepFun (fun ω (i : Fin (n+1)) => metropolisSquarePath f d (fun j => V j ω) i.val) (V (n+1)) P := by
  let J : Finset ℕ := {n+1}
  let v (j : ℕ) (u : Finset.range (n+1) → (ℝ × ℝ)) :=
    if h : j ∈ Finset.range (n+1) then u ⟨j,h⟩ else 0
  have hv (j : ℕ) : Measurable (v j) := by
    by_cases h : j ∈ Finset.range (n+1)
    · simpa only [v, h, ↓reduceDIte] using
        (measurable_pi_apply (X := fun _ : Finset.range (n+1) => (ℝ × ℝ)) (⟨j,h⟩ : Finset.range (n+1)))
    · simp only [v,h,↓reduceDIte]; exact measurable_const
  let past := fun u (i : Fin (n+1)) => metropolisSquarePath f d (fun j => v j u) i.val
  let t : J := ⟨n+1, Finset.mem_singleton_self _⟩
  have hf : Measurable past := measurable_pi_iff.mpr (fun i => pathMeasurable f d mf md v hv i.val)
  have h := (hi.indepFun_finset (Finset.range (n+1)) J (by simp [J]) hm).comp hf (measurable_pi_apply t)
  have he (ω : Ω) (i : Fin (n+1)) :
      metropolisSquarePath f d (fun j => v j (fun l => V l ω)) i.val = metropolisSquarePath f d (fun j => V j ω) i.val :=
    pathCongr f d _ _ _ (fun j hj => by simp only [v, Finset.mem_range.mpr (by omega : j < n+1), ↓reduceDIte])
  simpa only [Function.comp_def, past, he] using h

include mf md in
private lemma historyProbability (P : Measure Ω) (W : Measure (ℝ × ℝ)) (K : E → E → ℝ≥0∞)
    (row : ∀ x, W.map (d x) = sourceKernelRowMeasure K x) (V : ℕ → Ω → (ℝ × ℝ))
    (hm : ∀ j, Measurable (V j)) (hi : iIndepFun V P)
    (hu : ∀ j : ℕ, HasLaw (V (j+1)) (W) P)
    (n : ℕ) (a : Fin (n+1) → E) (y : E) :
    let Z := fun k ω => metropolisSquarePath f d (fun j => V j ω) k
    P {ω | (∀ i : Fin (n+1), Z i.val ω = a i) ∧ Z (n+1) ω = y} =
      P {ω | ∀ i : Fin (n+1), Z i.val ω = a i} * sourceKernelRowMeasure K (a (Fin.last n)) {y} := by
  let Z := fun k ω => metropolisSquarePath f d (fun j => V j ω) k
  let z := a (Fin.last n)
  let B := d z ⁻¹' {y}
  have hB : MeasurableSet B := (md.comp (measurable_const.prodMk measurable_id) : Measurable (d z)) (measurableSet_singleton y)
  have h := (historyIndep f d mf md P V hm hi n).measure_inter_preimage_eq_mul {a} B (measurableSet_singleton a) hB
  have hnext : P (V (n+1) ⁻¹' B) = sourceKernelRowMeasure K z {y} := by
    rw [← Measure.map_apply (hm _) hB, (hu n).map_eq, ← row z]
    exact (Measure.map_apply (f := d z) (md.comp (measurable_const.prodMk measurable_id)) (measurableSet_singleton y)).symm
  rw [hnext] at h
  convert h using 2
  · ext ω
    change (_ ∧ Z (n+1) ω = y) ↔ (fun i : Fin (n+1) => Z i.val ω) = a ∧ d z (V (n+1) ω) = y
    rw [funext_iff]
    exact and_congr_right fun ha => by
      have he : Z n ω = z := ha (Fin.last n)
      change d (Z n ω) _ = y ↔ _
      rw [he]
  · congr 1
    ext ω
    exact funext_iff.symm

end

/-- A uniform square supplies the proposal seed and the independent acceptance
coin. Iterating this update gives the required chain on every original iid input space. -/
theorem metropolis_iid_square_recursion (m : E → ℝ) (R : E → E → ℝ)
    (positive : ∀ x, 0 < m x) (nr : ∀ x y, 0 ≤ R x y) (rows : ∀ x, ∑' y, R x y = 1)
    (g : E → ℝ → E) (mg : ∀ x, Measurable (g x)) (row : ∀ x, rejectionSamplerUniformLaw.map (g x) =
      sourceKernelRowMeasure (realKernelENN R) x) (f : (ℝ × ℝ) → E) (mf : Measurable f)
    (P : Measure Ω) [IsProbabilityMeasure P] (V : ℕ → Ω → ℝ × ℝ)
    (hm : ∀ j, Measurable (V j)) (hi : iIndepFun V P)
    (law : ∀ j, HasLaw (V j) (rejectionSamplerUniformLaw.prod rejectionSamplerUniformLaw) P) :
    let d := fun x (w : ℝ × ℝ) => if w.1 < metropolisCoinAcceptance m R x (g x w.2) then g x w.2 else x
    (∀ x, (rejectionSamplerUniformLaw.prod rejectionSamplerUniformLaw).map (d x) =
      sourceKernelRowMeasure (realKernelENN (mhHastingsEntry m R)) x) ∧
    (∀ j, HasLaw (fun ω => (V j ω).1) rejectionSamplerUniformLaw P ∧
      HasLaw (fun ω => (V j ω).2) rejectionSamplerUniformLaw P ∧
      IndepFun (fun ω => (V j ω).1) (fun ω => (V j ω).2) P) ∧
    ∃ S : SourceMarkovProcess Ω E, S.measure = P ∧ S.trajectory = (fun ω => metropolisSquarePath f d (fun j => V j ω)) ∧
      (∀ ω, S.trajectory ω 0 = f (V 0 ω)) ∧ (∀ n ω, S.trajectory ω (n+1) = d (S.trajectory ω n) (V (n+1) ω)) ∧
      S.transition = realKernelENN (mhHastingsEntry m R) := by
  classical
  intro d
  let uniformLaw := rejectionSamplerUniformLaw
  let W := uniformLaw.prod uniformLaw
  let K := realKernelENN (mhHastingsEntry m R)
  have md : Measurable fun p : E × (ℝ × ℝ) => d p.1 p.2 := measurable_from_prod_countable_right (fun x =>
    Measurable.ite (measurableSet_lt measurable_fst ((measurable_of_countable (metropolisCoinAcceptance m R x)).comp
      ((mg x).comp measurable_snd))) ((mg x).comp measurable_snd) measurable_const)
  have sampled (x : E) : W.map (d x) = sourceKernelRowMeasure K x := by
    have propLaw : W.map (fun w => g x w.2) = sourceKernelRowMeasure (realKernelENN R) x := by
      rw [←Function.comp_def,←Measure.map_map (mg x) measurable_snd,measurePreserving_snd.map_eq,row]
    have ind : IndepFun (fun w : ℝ × ℝ => g x w.2) Prod.fst W :=
      ((indepFun_prod (μ := uniformLaw) (ν := uniformLaw) measurable_id (mg x))).symm
    exact (metropolis_original_uniform_update m R positive nr rows x W _ _ ((mg x).comp measurable_snd)
      measurable_fst propLaw measurePreserving_fst.map_eq ind).2.2.2
  refine ⟨sampled,fun j => ?_,?_⟩
  · have hfst := (measurePreserving_fst (μ := uniformLaw) (ν := uniformLaw)).hasLaw.fun_comp (law j)
    have hsnd := (measurePreserving_snd (μ := uniformLaw) (ν := uniformLaw)).hasLaw.fun_comp (law j)
    refine ⟨hfst,hsnd,(indepFun_iff_map_prod_eq_prod_map_map hfst.aemeasurable hsnd.aemeasurable).mpr ?_⟩
    rw [hfst.map_eq,hsnd.map_eq];exact (law j).map_eq
  · let Z := fun k ω => metropolisSquarePath f d (fun j => V j ω) k
    let ν := P.map (Z 0)
    have hν : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
      (pathMeasurable f d mf md V hm 0).aemeasurable).mpr inferInstance
    have normal x : ∑' y, K x y = 1 := sourcePeriodENN_rows _ (fun i =>
      (mhHastingsEntry_stochastic_row m R positive nr rows i).1) (fun i =>
      (mhHastingsEntry_stochastic_row m R positive nr rows i).2.2) x
    let S := sourceMarkovProcess_of_markov_condition Z (pathMeasurable f d mf md V hm) P inferInstance
      (fun x => ν {x}) (probabilityMeasure_atom_sum _ hν) K normal
      (fun x => (Measure.map_apply (pathMeasurable f d mf md V hm 0) (measurableSet_singleton x)).symm)
      (fun n a y hpos => by
        rw [historyProbability f d mf md P W K sampled V hm hi (fun j => law (j+1)) n a y,
          sourceKernelRowMeasure_singleton,mul_comm,ENNReal.mul_div_cancel_right hpos (measure_ne_top _ _)])
    exact ⟨S,rfl,rfl,fun _ => rfl,fun _ _ => rfl,rfl⟩
end ProSto.Markov
