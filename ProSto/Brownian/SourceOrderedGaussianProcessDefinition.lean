import ProSto.Brownian.IncrementVectorGaussian
import ProSto.Brownian.SourceGaussianInitialBrownian
import Mathlib.Data.Finset.Sort

/-! Source Gaussian-process definition tested on increasing times, and the
joint initial-value/successive-increment formulation with an arbitrary start. -/
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace ProSto.Brownian
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (X : ℝ≥0 → Ω → ℝ)

theorem source_gaussian_values_at_finite_times {ι : Type*} [Fintype ι] (u : ι → ℝ≥0)
    (hg : IsGaussianProcess X P) : HasGaussianLaw (fun ω i => X (u i) ω) P := by
  classical
  let S := Finset.univ.image u
  let proj : (S → ℝ) →L[ℝ] (ι → ℝ) := ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.proj ⟨u i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  exact (hg.hasGaussianLaw S).map_fun proj

private theorem gaussian_process_of_positive_zero_grids
    (h : ∀ n : ℕ, 0<n → ∀ u : Fin (n+1) → ℝ≥0, u 0=0 → StrictMono u →
      HasGaussianLaw (fun ω i => X (u i) ω) P) : IsGaussianProcess X P := by
  classical
  constructor
  intro I
  let S : Finset ℝ≥0 := insert 0 (insert 1 I)
  have hz : (0:ℝ≥0) ∈ S := Finset.mem_insert_self _ _
  have ho : (1:ℝ≥0) ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hcard : 1<S.card := Finset.one_lt_card.mpr ⟨0,hz,1,ho,zero_ne_one⟩
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show S.card≠0 by omega)
  let e : Fin (n+1) ≃o S := S.orderIsoOfFin hn
  let u := fun i : Fin (n+1) => (e i).val
  have hu : StrictMono u := fun _ _ hij => e.strictMono hij
  have hu0 : u 0=0 := by
    have hh := hu.monotone (Fin.zero_le (e.symm ⟨0,hz⟩))
    simpa only [u,e.apply_symm_apply,nonpos_iff_eq_zero] using hh
  have hx := h n (by omega) u hu0 hu
  let proj : (Fin (n+1) → ℝ) →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.proj (e.symm ⟨i.1,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem i.2)⟩)
  apply (hx.map_fun proj).congr
  filter_upwards with ω
  funext i; simp [proj,u]

theorem gaussian_process_iff_strictly_ordered_values :
    IsGaussianProcess X P ↔ ∀ n : ℕ, 0<n → ∀ u : Fin n → ℝ≥0, StrictMono u →
      HasGaussianLaw (fun ω i => X (u i) ω) P :=
  ⟨fun h _ _ u _ => source_gaussian_values_at_finite_times X u h,
    fun h => gaussian_process_of_positive_zero_grids X (fun n _ u _ hu => h (n+1) (by omega) u hu)⟩

private def restoreInitialAndIncrements {n : ℕ} (i : Fin (n+1)) :
    (ℝ × (Fin n → ℝ)) →L[ℝ] ℝ :=
  Fin.inductionOn i (ContinuousLinearMap.fst ℝ _ _) fun j prev =>
    prev + (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ _ _)

private theorem restoreInitialAndIncrements_values {n : ℕ} (v : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    restoreInitialAndIncrements i (v 0,fun j => v j.succ-v j.castSucc) = v i := by
  induction i using Fin.inductionOn with
  | zero => rfl
  | succ j ih =>
    change restoreInitialAndIncrements j.castSucc _ + (v j.succ-v j.castSucc)=v j.succ
    rw [ih];ring

theorem gaussian_process_iff_joint_initial_increments :
    IsGaussianProcess X P ↔ ∀ n : ℕ, 0<n → ∀ u : Fin (n+1) → ℝ≥0, u 0=0 → StrictMono u →
      HasGaussianLaw (fun ω => (X 0 ω,fun j : Fin n => X (u j.succ) ω-X (u j.castSucc) ω)) P := by
  constructor
  · intro h n _ u hu _
    have hv := source_gaussian_values_at_finite_times X u h
    let L : (Fin (n+1) → ℝ) →L[ℝ] (ℝ × (Fin n → ℝ)) :=
      (ContinuousLinearMap.proj 0).prod differenceMap
    apply (hv.map_fun L).congr
    filter_upwards with ω
    ext j <;> simp [L,differenceMap,hu]
  · intro h
    apply gaussian_process_of_positive_zero_grids X
    intro n hn u h0 hu
    let R : (ℝ × (Fin n → ℝ)) →L[ℝ] (Fin (n+1) → ℝ) := ContinuousLinearMap.pi restoreInitialAndIncrements
    apply ((h n hn u h0 hu).map_fun R).congr
    filter_upwards with ω
    funext i
    simpa only [R,ContinuousLinearMap.pi_apply,h0] using restoreInitialAndIncrements_values (fun j => X (u j) ω) i

end ProSto.Brownian
