import ProSto.Markov.SourceDynkinFiberCriterion
import ProSto.Markov.ArchivedSumMarkovCounterexample

/-! Injective images preserve the original homogeneous Markov chain. A
many-to-one map of a finite deterministic chain need not be Markov. -/
open MeasureTheory ProbabilityTheory Set ProSto.Basics
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

theorem injective_image_original_chain {Ω E F : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [MeasurableSpace F] [MeasurableSingletonClass E]
    [MeasurableSingletonClass F] [Countable E] [Countable F]
    (S : SourceMarkovProcess Ω E) (f : E → F) (hf : Function.Injective f) :
    ∃ T : SourceMarkovProcess Ω F, T.measure = S.measure ∧
      T.trajectory = (fun ω n => f (S.trajectory ω n)) ∧
      ∀ x b, T.transition (f x) b = transitionRowMeasure S.transition x (f ⁻¹' {b}) :=
  dynkin_equal_rows_markov_image S f fun x y h => congrArg S.transition (hf h)

/-- The inverse used in the displayed formula is needed only on the image.
A left inverse extends arbitrarily to all the other states. -/
theorem injective_image_update {Ω E F U : Type*} [Nonempty E] (f : E → F)
    (hf : Function.Injective f) (X : ℕ → Ω → E) (ε : ℕ → Ω → U)
    (g : E → U → E) (h : ∀ n ω, X (n+1) ω = g (X n ω) (ε n ω)) :
    ∃ r : F → E, Function.LeftInverse r f ∧
      ∀ n ω, f (X (n+1) ω) = f (g (r (f (X n ω))) (ε n ω)) := by
  obtain ⟨r,hr⟩ := hf.hasLeftInverse
  exact ⟨r,hr,fun n ω => by rw [hr,h]⟩

private theorem sourceOfDeterministic {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSingletonClass E] [Countable E] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → E) (hm : ∀ n, Measurable (X n)) (g : E → E)
    (hs : ∀ n ω, X (n+1) ω = g (X n ω)) :
    ∃ S : SourceMarkovProcess Ω E, S.measure = P ∧ S.trajectory = fun ω n => X n ω := by
  classical
  let ν := P.map (X 0)
  have hν : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map_iff (hm 0).aemeasurable |>.2 inferInstance
  let K (z y : E) := if g z = y then (1:ℝ≥0∞) else 0
  let S := sourceMarkovProcess_of_markov_condition X hm P inferInstance (fun a => ν {a})
    (probabilityMeasure_atom_sum _ hν) K (fun z => by simp [K])
    (fun a => (Measure.map_apply (hm 0) (measurableSet_singleton a)).symm)
    (fun n a y hp => by
      let H := {ω | ∀ j : Fin (n+1), X j.val ω = a j}
      let J := {ω | (∀ j : Fin (n+1), X j.val ω = a j) ∧ X (n+1) ω = y}
      change P J / P H = K _ _
      by_cases hy : g (a (Fin.last n)) = y
      · have eqh : J = H := ext fun ω => ⟨fun h => h.1, fun h => ⟨h,
          (hs n ω).trans ((congrArg g (h (Fin.last n))).trans hy)⟩⟩
        rw [eqh,ENNReal.div_self hp (measure_ne_top _ _)]
        simp [K,hy]
      · have eqh : J = ∅ := eq_empty_iff_forall_notMem.mpr fun ω ⟨hH,hY⟩ =>
          hy (((congrArg g (hH (Fin.last n))).symm.trans (hs n ω).symm).trans hY)
        simp [eqh,K,hy])
  exact ⟨S,rfl,rfl⟩

/-- The phase and a stored fair bit evolve deterministically on four states.
Observing the sum example through this noninjective map hides the stored bit
at every odd time and fails the finite-history criterion. -/
theorem noninjective_observation_nonmarkov :
    ∃ (S : SourceMarkovProcess (Fin 2) (Bool × Fin 2)) (f : Bool × Fin 2 → ℝ),
      S.measure = fairBitLaw ∧ ¬ Function.Injective f ∧
      ¬ IsMarkovOnHistories S.measure (fun n ω => f (S.trajectory ω n)) := by
  classical
  obtain ⟨U,X,Y,hs,_,_,_,hXY,hn⟩ := archived_sum_markov_counterexample
  let W (n : ℕ) (ω : Fin 2) : Bool × Fin 2 := (decide (Even n),ω)
  let f (z : Bool × Fin 2) : ℝ := if z.1 then 2*U z.2 else 0
  have step (n : ℕ) (ω : Fin 2) : W (n+1) ω = (!(W n ω).1,(W n ω).2) := by
    by_cases h : Even n <;> simp [W,Nat.even_add_one,h]
  obtain ⟨S,hP,hS⟩ := sourceOfDeterministic fairBitLaw W (fun n => measurable_of_countable _)
    (fun z => (!z.1,z.2)) step
  refine ⟨S,f,hP,?_,?_⟩
  · intro inj
    exact (show (false,(0:Fin 2)) ≠ (false,1) by decide) (inj (by rfl))
  · rw [hP,hS]
    have he (n : ℕ) (ω : Fin 2) : f (W n ω) = X n ω + Y n ω := by simp [f,W,hXY]
    simpa only [he] using hn

end ProSto.Markov
