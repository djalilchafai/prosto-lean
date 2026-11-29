import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.HasLaw

/-! Mutual independence of disjoint groups of actual independent real
variables with heterogeneous laws. Empty groups are included. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology BigOperators
noncomputable section
namespace ProSto.Basics

theorem stableLevy_independence_pullback {Ω A J : Type*} {E : J → Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] [∀ j, MeasurableSpace (E j)] [Fintype J]
    (P : Measure Ω) (Q : Measure A) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (T : Ω → A) (hT : MeasurePreserving T P Q) (g : (j : J) → A → E j)
    (hg : ∀ j, Measurable (g j)) (hi : iIndepFun g Q) :
    iIndepFun (fun j ω => g j (T ω)) P := by
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun j => ((hg j).comp hT.measurable).aemeasurable)).mpr
  change P.map ((fun z j => g j z) ∘ T) = _
  rw [← Measure.map_map (measurable_pi_iff.mpr hg) hT.measurable,hT.map_eq,
    (iIndepFun_iff_map_fun_eq_pi_map (fun j => (hg j).aemeasurable)).mp hi]
  congr 1
  funext j
  change Q.map (g j) = P.map (g j ∘ T)
  rw [← Measure.map_map (hg j) hT.measurable,hT.map_eq]

theorem stableLevy_disjoint_sums_independent {Ω J ι : Type*} [MeasurableSpace Ω]
    [Fintype J] [DecidableEq ι] (P : Measure Ω) [IsProbabilityMeasure P] (X : ι → Ω → ℝ)
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (s : J → Finset ι) (hd : Pairwise (fun j k => Disjoint (s j) (s k))) :
    iIndepFun (fun j ω => ∑ i ∈ s j, X i ω) P := by
  classical
  let ν := fun i => P.map (X i)
  let μ := fun j => Measure.infinitePi (fun i : s j => ν i.val)
  haveI : ∀ j, IsProbabilityMeasure (μ j) := fun j => by dsimp [μ,ν]; infer_instance
  have hl (i : ι) : HasLaw (X i) (ν i) P := ⟨(hm i).aemeasurable,rfl⟩
  have hinj : Function.Injective (fun u : (j : J) × s j => u.2.val) := by
    rintro ⟨j,a⟩ ⟨k,b⟩ hab
    change a.val = b.val at hab
    have hjk : j = k := by
      by_contra hn
      exact Finset.disjoint_left.mp (hd hn) a.property (hab ▸ b.property)
    subst k
    congr 1
    exact Subtype.ext hab
  have hseq : HasLaw (fun ω (u : (j : J) × s j) => X u.2.val ω)
      (Measure.infinitePi (fun u : (j : J) × s j => ν u.2.val)) P :=
    (hi.precomp hinj).hasLaw_infinitePi (fun u => hl u.2.val) (by fun_prop)
  have hgroup : HasLaw (fun ω j (i : s j) => X i.val ω) (Measure.infinitePi μ) P := by
    refine ⟨by fun_prop,?_⟩
    change P.map ((MeasurableEquiv.piCurry (fun j (_ : s j) => ℝ)) ∘
      (fun ω (u : (j : J) × s j) => X u.2.val ω)) = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop),hseq.map_eq]
    exact Measure.infinitePi_map_piCurry (fun j (i : s j) => ν i.val)
  have hg : iIndepFun (fun j ω => (ω j : s j → ℝ)) (Measure.infinitePi μ) :=
    iIndepFun_infinitePi (fun _ => measurable_id)
  have hh := stableLevy_independence_pullback P (Measure.infinitePi μ) _
    (hgroup.measurePreserving (by fun_prop)) _ (fun j => measurable_pi_apply j) hg
  have hsum := hh.comp (fun j z => ∑ i : s j, z i) (fun j => by fun_prop)
  convert hsum using 1
  funext j ω
  exact (Finset.sum_coe_sort (s j) (fun i => X i ω)).symm

end ProSto.Basics
