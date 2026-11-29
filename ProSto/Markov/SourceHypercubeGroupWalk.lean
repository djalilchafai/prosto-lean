import ProSto.Markov.SourceHypercubeCoordinateFlip
import Mathlib.Probability.Independence.InfinitePi

/-! The uniform-coordinate-flip chain as the additive random walk on
the product group (ℤ/2ℤ)ᵈ, `ch-markov.tex` lines 526–527. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProSto.Markov

variable {d : ℕ} [NeZero d]
local notation "Cube" => Fin d → ZMod 2

/-- All rows are translates of the single increment law at the origin. -/
theorem hypercubeFlipLaw_displacement (x y : Cube) :
    hypercubeFlipLaw d x {y} = hypercubeFlipLaw d 0 {y - x} := by
  unfold hypercubeFlipLaw
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
      Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  congr 1
  ext i
  have he : hypercubeFlip x i = x + hypercubeFlip 0 i := by
    funext j
    simp [hypercubeFlip]
  change hypercubeFlip x i = y ↔ hypercubeFlip 0 i = y - x
  rw [he]
  exact ⟨eq_sub_of_add_eq', add_eq_of_eq_sub'⟩

private abbrev cubeSum (n : ℕ) (ω : ℕ → Cube) := ∑ j ∈ Finset.range (n+1), ω j

private def prefixSum (n k : ℕ) (v : Finset.range (n+1) → Cube) :=
  ∑ j ∈ Finset.range (k+1), if h : j ∈ Finset.range (n+1) then v ⟨j, h⟩ else 0

omit [NeZero d] in
private theorem prefixSum_agrees (n k : ℕ) (hk : k ≤ n) (ω : ℕ → Cube) :
    prefixSum n k (fun j => ω j) = cubeSum k ω := by
  apply Finset.sum_congr rfl
  intro j hj
  simp [Finset.mem_range.mpr (show j < n+1 by have := Finset.mem_range.mp hj; omega)]

/-- The joint mass of a finite position history and its next value factors
because the next innovation is independent of every previous coordinate. -/
private theorem cubeSum_history (P : Measure (ℕ → Cube))
    (hind : iIndepFun (fun (j : ℕ) (ω : ℕ → Cube) => ω j) P)
    (hu : ∀ n : ℕ, HasLaw (fun ω : ℕ → Cube => ω (n+1)) (hypercubeFlipLaw d 0) P)
    (n : ℕ) (a : Fin (n+1) → Cube) (y : Cube) :
    P {ω | (∀ i : Fin (n+1), cubeSum i.val ω = a i) ∧ cubeSum (n+1) ω = y} =
      P {ω | ∀ i : Fin (n+1), cubeSum i.val ω = a i} * hypercubeFlipLaw d (a (Fin.last n)) {y} := by
  let J : Finset ℕ := {n+1}
  let past := fun (ω : ℕ → Cube) (j : Finset.range (n+1)) => ω j
  let next := fun (ω : ℕ → Cube) (j : J) => ω j
  let H := {v | ∀ i : Fin (n+1), prefixSum n i.val v = a i}
  let j : J := ⟨n+1, Finset.mem_singleton_self _⟩
  let A : Set Cube := {y - a (Fin.last n)}
  let T := {u : J → Cube | u j ∈ A}
  have hi : IndepFun past next P := hind.indepFun_finset _ _ (by simp [J]) measurable_pi_apply
  have h := hi.measure_inter_preimage_eq_mul H T (Set.to_countable _).measurableSet
    (Set.to_countable _).measurableSet
  have hH : past ⁻¹' H = {ω | ∀ i : Fin (n+1), cubeSum i.val ω = a i} := by
    ext ω
    change (∀ i : Fin (n+1), prefixSum n i.val (fun j => ω j) = a i) ↔ _
    exact forall_congr' fun i => by simp only [prefixSum_agrees n i.val (by omega)]
  have hT : next ⁻¹' T = (fun ω : ℕ → Cube => ω (n+1)) ⁻¹' A := rfl
  rw [hH, hT, ← Measure.map_apply (measurable_pi_apply _) (measurableSet_singleton _),
    (hu n).map_eq, ← hypercubeFlipLaw_displacement] at h
  rw [← h]
  congr 1
  ext ω
  change (_ ∧ cubeSum (n+1) ω = y) ↔ (_ ∧ ω (n+1) = y - a (Fin.last n))
  have hsucc : cubeSum (n+1) ω = cubeSum n ω + ω (n+1) := Finset.sum_range_succ _ _
  constructor
  · rintro ⟨ha, hnext⟩
    refine ⟨ha, eq_sub_of_add_eq' ?_⟩
    have hx : cubeSum n ω = a (Fin.last n) := ha (Fin.last n)
    rw [← hx]
    exact hsucc.symm.trans hnext
  · rintro ⟨ha, hnext⟩
    refine ⟨ha, ?_⟩
    have hx : cubeSum n ω = a (Fin.last n) := ha (Fin.last n)
    rw [hsucc, hx]
    exact add_eq_of_eq_sub' hnext

/-- The same process is both a primitive homogeneous Markov chain with
the flip rows and an additive walk with iid uniform unit-vector increments.
Coordinate zero is its initial position, independent of all the innovations. -/
theorem hypercube_additive_markov_walk (ν : Measure Cube) [IsProbabilityMeasure ν] :
    ∃ S : SourceMarkovProcess (ℕ → Cube) Cube,
      S.initialLaw = (fun x => ν {x}) ∧ S.transition = (fun x y => hypercubeFlipLaw d x {y}) ∧
      (∀ ω, S.trajectory ω 0 = ω 0) ∧ (∀ n ω, S.trajectory ω (n+1) = S.trajectory ω n + ω (n+1)) ∧
      iIndepFun (fun (j : ℕ) (ω : ℕ → Cube) => ω j) S.measure ∧
      (∀ n : ℕ, HasLaw (fun ω : ℕ → Cube => ω (n+1)) (hypercubeFlipLaw d 0) S.measure) := by
  have hrow (x : Cube) : IsProbabilityMeasure (hypercubeFlipLaw d x) := by
    constructor
    simp [hypercubeFlipLaw, Measure.map_apply (measurable_of_countable _)]
  let μ (j : ℕ) := if j = 0 then ν else hypercubeFlipLaw d 0
  have (j : ℕ) : IsProbabilityMeasure (μ j) := by
    by_cases hj : j = 0
    · simpa [μ, hj] using (inferInstance : IsProbabilityMeasure ν)
    · simpa [μ, hj] using hrow 0
  let P := Measure.infinitePi μ
  have hind : iIndepFun (fun (j : ℕ) (ω : ℕ → Cube) => ω j) P :=
    iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)
  have hu (n : ℕ) : HasLaw (fun ω : ℕ → Cube => ω (n+1)) (hypercubeFlipLaw d 0) P := by
    simpa [μ] using (measurePreserving_eval_infinitePi μ (n+1)).hasLaw
  have hzero (ω : ℕ → Cube) : cubeSum 0 ω = ω 0 := by simp [cubeSum]
  have hX (n : ℕ) : Measurable (cubeSum (d := d) n) := by
    unfold cubeSum
    fun_prop
  have hν (x : Cube) : P {ω | cubeSum 0 ω = x} = ν {x} := by
    simp only [hzero]
    change P ((fun ω : ℕ → Cube => ω 0) ⁻¹' {x}) = ν {x}
    rw [← Measure.map_apply (measurable_pi_apply _) (measurableSet_singleton _), Measure.infinitePi_map_eval]
    simp [μ]
  let S := sourceMarkovProcess_of_markov_condition (cubeSum (d := d)) hX P inferInstance
    (fun x => ν {x}) (probabilityMeasure_atom_sum ν inferInstance) (fun x y => hypercubeFlipLaw d x {y})
    (fun x => probabilityMeasure_atom_sum _ (hrow x)) hν (fun n a y hpos => by
      rw [cubeSum_history P hind hu n a y, mul_comm, ENNReal.mul_div_cancel_right hpos (measure_ne_top _ _)])
  exact ⟨S, rfl, rfl, hzero, fun n ω => Finset.sum_range_succ _ _, hind, hu⟩

end ProSto.Markov
