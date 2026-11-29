import ProSto.Poisson.CtmcActualDiscreteExitFactorization
import Mathlib.Probability.Independence.InfinitePi

/-! An original global-step array shifted by a chain-observed index retains
its iid row law and independence from the entire chain. This is proved by
partitioning the actual index, not assumed as a random-restart contract. -/
open MeasureTheory ProbabilityTheory Set Classical
open scoped ENNReal
set_option autoImplicit false
noncomputable section
namespace ProSto.Poisson

variable {Ω Ξ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

/-- Fixed global-offset row of the original independent array. -/
theorem sourceCtmc_array_fixed_row_shift_law (P : Measure Ω) [IsProbabilityMeasure P]
    (A : E × ℕ → Ω → ℝ) (hA : ∀ q, Measurable (A q)) (rate : E → ℝ)
    (hlaw : ∀ q, HasLaw (A q) (expMeasure (rate q.1)) P) (hi : iIndepFun A P)
    (x : E) (u : ℕ) :
    HasLaw (fun ω i => A (x,u+i) ω)
      (Measure.infinitePi (fun _ : ℕ => expMeasure (rate x))) P := by
  have hinj : Function.Injective (fun i : ℕ => (x,u+i)) := by
    intro i j he
    have hsum := congrArg Prod.snd he
    change u+i = u+j at hsum
    omega
  exact (hi.precomp hinj).hasLaw_infinitePi (fun i => hlaw (x,u+i))
    ((measurable_pi_iff.mpr (fun i => hA (x,u+i))).aemeasurable)

/-- The countable partition identity used for the actual random offset. -/
theorem sourceCtmc_random_row_shift_factorization (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → Ξ) (hZ : Measurable Z) (N : Ξ → ℕ) (hN : Measurable N)
    (A : E × ℕ → Ω → ℝ) (hA : ∀ q, Measurable (A q)) (rate : E → ℝ)
    (hlaw : ∀ q, HasLaw (A q) (expMeasure (rate q.1)) P) (hi : iIndepFun A P)
    (hZA : IndepFun Z (fun ω q => A q ω) P) (x : E)
    (C : Set Ξ) (hC : MeasurableSet C) (D : Set (ℕ → ℝ)) (hD : MeasurableSet D) :
    P (Z ⁻¹' C ∩ (fun ω i => A (x,N (Z ω)+i) ω) ⁻¹' D) =
      P (Z ⁻¹' C) * (Measure.infinitePi (fun _ : ℕ => expMeasure (rate x))) D := by
  let B (u : ℕ) : Set Ξ := C ∩ N ⁻¹' {u}
  have hB (u : ℕ) : MeasurableSet (B u) := hC.inter ((measurableSet_singleton u).preimage hN)
  let F (u : ℕ) : Set Ω := Z ⁻¹' B u ∩ (fun ω i => A (x,u+i) ω) ⁻¹' D
  have hF (u : ℕ) : MeasurableSet (F u) := (hB u |>.preimage hZ).inter
    (hD.preimage (measurable_pi_iff.mpr fun i => hA (x,u+i)))
  have hdisj : Pairwise (Function.onFun Disjoint F) := by
    intro u v huv
    change Disjoint (F u) (F v)
    rw [Set.disjoint_left]
    rintro ω ⟨⟨_,hu⟩,_⟩ ⟨⟨_,hv⟩,_⟩
    exact huv (hu.symm.trans hv)
  have hset : Z ⁻¹' C ∩ (fun ω i => A (x,N (Z ω)+i) ω) ⁻¹' D = ⋃ u, F u := by
    ext ω
    constructor
    · rintro ⟨hc,hd⟩
      exact mem_iUnion.mpr ⟨N (Z ω),⟨⟨hc,rfl⟩,hd⟩⟩
    · intro h
      obtain ⟨u,⟨hc,hu⟩,hd⟩ := mem_iUnion.mp h
      change N (Z ω) = u at hu
      exact ⟨hc,by simpa [hu] using hd⟩
  rw [hset, measure_iUnion hdisj hF]
  have hatom (u : ℕ) : P (F u) = P (Z ⁻¹' B u) *
      (Measure.infinitePi (fun _ : ℕ => expMeasure (rate x))) D := by
    have hind := hZA.comp measurable_id
      (show Measurable (fun a : E × ℕ → ℝ => fun i : ℕ => a (x,u+i)) by fun_prop)
    have hm := hind.measure_inter_preimage_eq_mul (B u) D (hB u) hD
    have hl := sourceCtmc_array_fixed_row_shift_law P A hA rate hlaw hi x u
    rw [← hl.map_eq, Measure.map_apply (measurable_pi_iff.mpr fun i => hA (x,u+i)) hD]
    exact hm
  simp_rw [hatom]
  rw [ENNReal.tsum_mul_right]
  congr 1
  have hdisj' : Pairwise (Function.onFun Disjoint (fun u => Z ⁻¹' B u)) := by
    intro u v huv
    change Disjoint (Z ⁻¹' B u) (Z ⁻¹' B v)
    rw [Set.disjoint_left]
    rintro ω ⟨_,hu⟩ ⟨_,hv⟩
    exact huv (hu.symm.trans hv)
  rw [← measure_iUnion hdisj' (fun u => (hB u).preimage hZ)]
  congr 1
  ext ω
  simp [B]

theorem sourceCtmc_random_row_shift_measurable
    (Z : Ω → Ξ) (hZ : Measurable Z) (N : Ξ → ℕ) (hN : Measurable N)
    (A : E × ℕ → Ω → ℝ) (hA : ∀ q, Measurable (A q)) (x : E) :
    Measurable (fun ω i => A (x,N (Z ω)+i) ω) := by
  have hev : Measurable (fun p : (ℕ → ℝ) × ℕ => p.1 p.2) :=
    measurable_from_prod_countable_left (fun i => measurable_pi_apply i)
  apply measurable_pi_iff.mpr
  intro i
  exact hev.comp ((measurable_pi_iff.mpr (fun j => hA (x,j))).prodMk
    ((hN.comp hZ).add_const i))

/-- Raw joint law under every event observed from the original chain. It
retains null events and the actual global offset; no restart law is an input. -/
theorem sourceCtmc_random_row_shift_restricted_joint
    {Υ : Type*} [MeasurableSpace Υ]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → Ξ) (hZ : Measurable Z) (N : Ξ → ℕ) (hN : Measurable N)
    (A : E × ℕ → Ω → ℝ) (hA : ∀ q, Measurable (A q)) (rate : E → ℝ)
    (hlaw : ∀ q, HasLaw (A q) (expMeasure (rate q.1)) P) (hi : iIndepFun A P)
    (hZA : IndepFun Z (fun ω q => A q ω) P) (x : E) (hr : 0 < rate x)
    (C : Set Ξ) (hC : MeasurableSet C) (F : Ξ → Υ) (hF : Measurable F) :
    (P.restrict (Z ⁻¹' C)).map (fun ω => (F (Z ω),fun i => A (x,N (Z ω)+i) ω)) =
      ((P.restrict (Z ⁻¹' C)).map (F ∘ Z)).prod
        (Measure.infinitePi (fun _ : ℕ => expMeasure (rate x))) := by
  let W := Measure.infinitePi (fun _ : ℕ => expMeasure (rate x))
  letI := isProbabilityMeasure_expMeasure hr
  have hB := sourceCtmc_random_row_shift_measurable Z hZ N hN A hA x
  have hFZ : Measurable (fun ω => F (Z ω)) := hF.comp hZ
  symm
  apply Measure.prod_eq
  intro s t hs ht
  simp only [Function.comp_def]
  rw [Measure.map_apply (hFZ.prodMk hB) (hs.prod ht),
    Measure.restrict_apply ((hs.prod ht).preimage (hFZ.prodMk hB)),
    Measure.map_apply hFZ hs, Measure.restrict_apply (hs.preimage hFZ)]
  have he : (fun ω => (F (Z ω), fun i => A (x,N (Z ω)+i) ω)) ⁻¹' (s ×ˢ t) ∩ Z ⁻¹' C =
      Z ⁻¹' (C ∩ F ⁻¹' s) ∩ (fun ω i => A (x,N (Z ω)+i) ω) ⁻¹' t := by
    ext ω
    simp only [mem_inter_iff, mem_preimage, mem_prod]
    tauto
  rw [he, sourceCtmc_random_row_shift_factorization P Z hZ N hN A hA rate hlaw hi hZA x
    (C ∩ F ⁻¹' s) (hC.inter (hs.preimage hF)) t ht]
  congr 1
  congr 1
  ext ω
  simp only [mem_inter_iff, mem_preimage, Function.comp_apply]
  tauto

end ProSto.Poisson
