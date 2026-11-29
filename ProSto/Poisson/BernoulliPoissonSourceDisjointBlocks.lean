import ProSto.Poisson.BernoulliPoissonSourceBinomialSum
import Mathlib.Probability.Independence.InfinitePi

/-! Derive the full joint product law of disjoint iid Bernoulli blocks.
The input is only the original iid sequence, not an increment-law or
independence contract for its block sums. -/
open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
set_option linter.style.haveILetI false
noncomputable section
namespace ProSto.Poisson

theorem sourceDisjointBlock_index_injective {J : Type*} (s : J → Finset ℕ)
    (hd : Pairwise (fun i j => Disjoint (s i) (s j))) :
    Function.Injective (fun u : (j : J) × s j => (u.2.val : ℕ)) := by
  intro a b he
  rcases a with ⟨i,a⟩
  rcases b with ⟨j,b⟩
  dsimp only at he
  have hij : i=j := by
    by_contra hn
    exact Finset.disjoint_left.mp (hd hn) a.property (he ▸ b.property)
  subst j
  congr 1
  exact Subtype.ext he

theorem sourceIidBernoulli_disjoint_blocks_law
    {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℕ) (hX : ∀ i, Measurable (X i)) (p : unitInterval)
    (hlaw : ∀ i, HasLaw (X i) (Ber(1, 0, p)) P) (hind : iIndepFun X P)
    (s : J → Finset ℕ) (hd : Pairwise (fun i j => Disjoint (s i) (s j))) :
    HasLaw (fun ω j => ∑ i ∈ s j, X i ω)
      (Measure.pi (fun j => Bin((s j).card, p))) P := by
  classical
  let μ : (j : J) → Measure (s j → ℕ) := fun j => Measure.infinitePi (fun _ : s j => Ber(1, 0, p))
  haveI : ∀ j, IsProbabilityMeasure (μ j) := fun j => by dsimp [μ]; infer_instance
  have hseq : HasLaw (fun ω (u : (j : J) × s j) => X u.2.val ω)
      (Measure.infinitePi (fun _ : (j : J) × s j => Ber((1 : ℕ), 0, p))) P :=
    (hind.precomp (sourceDisjointBlock_index_injective s hd)).hasLaw_infinitePi
      (fun u => hlaw u.2.val) (by fun_prop)
  have hgroup : HasLaw (fun ω j (i : s j) => X i.val ω) (Measure.infinitePi μ) P := by
    refine ⟨(by fun_prop), ?_⟩
    change P.map ((MeasurableEquiv.piCurry (fun j (_ : s j) => ℕ)) ∘
      (fun ω (u : (j : J) × s j) => X u.2.val ω)) = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop), hseq.map_eq]
    exact Measure.infinitePi_map_piCurry (fun j (_ : s j) => Ber((1 : ℕ), 0, p))
  have hinner (j : J) : HasLaw (fun w : s j → ℕ => ∑ i, w i) (Bin((s j).card, p)) (μ j) := by
    haveI : IsProbabilityMeasure (μ j) := by dsimp [μ]; infer_instance
    simpa only [Fintype.card_coe] using sourceIidBernoulli_sum_hasLaw (μ j)
      (fun i w => w i) (fun i => measurable_pi_apply i) p
      (fun i => (measurePreserving_eval_infinitePi (fun _ : s j => Ber((1 : ℕ), 0, p)) i).hasLaw)
      (iIndepFun_infinitePi (X := fun _ : s j => id) (fun _ => measurable_id))
  refine ⟨(by fun_prop), ?_⟩
  have hmap : P.map (fun ω j => ∑ i : s j, X i.val ω) =
      (Measure.infinitePi μ).map (fun w j => ∑ i : s j, w j i) := by
    rw [← hgroup.map_eq, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have he : (fun ω j => ∑ i ∈ s j, X i ω) = fun ω j => ∑ i : s j, X i.val ω := by
    funext ω j
    exact (Finset.sum_attach _ _).symm
  rw [he, hmap, Measure.infinitePi_map_pi (μ := μ)
    (f := fun j (w : s j → ℕ) => ∑ i, w i) (by intro j; fun_prop)]
  simp_rw [(hinner _).map_eq]
  exact Measure.infinitePi_eq_pi _

end ProSto.Poisson
