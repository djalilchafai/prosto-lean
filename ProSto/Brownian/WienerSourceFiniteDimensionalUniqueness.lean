import ProSto.Brownian.WienerSourceOrderedPositionLaw
import Mathlib.Data.Finset.Sort

/-! All zero-start source Brownian models have identical finite-dimensional
laws, including arbitrary/repeated/unordered times and dimension zero. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem sourceBrownian_finite_positions_identDistrib
    {Ω Ω' ι : Type*} [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω'] [Fintype ι] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (F : Filtration ℝ≥0 mΩ) (G : Filtration ℝ≥0 mΩ')
    (B : ℝ≥0 → Ω → Fin d → ℝ) (C : ℝ≥0 → Ω' → Fin d → ℝ)
    (hB : IsSourceFilteredBrownian d P F B) (hC : IsSourceFilteredBrownian d Q G C)
    (v : ι → ℝ≥0) : IdentDistrib (fun ω i => B (v i) ω) (fun ω i => C (v i) ω) P Q := by
  classical
  let S : Finset ℝ≥0 := insert 0 (Finset.univ.image v)
  have hcard : S.card≠0 := Finset.card_ne_zero.mpr ⟨0,Finset.mem_insert_self _ _⟩
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hcard
  let e : Fin (n+1) ≃o S := S.orderIsoOfFin hn
  let u : Fin (n+1) → ℝ≥0 := fun i => (e i).val
  have hu : Monotone u := fun i j hij => e.monotone hij
  have hu0 : u 0=0 := by
    have hh := hu (Fin.zero_le (e.symm ⟨0,Finset.mem_insert_self _ _⟩))
    simpa only [u,e.apply_symm_apply,zero_le,nonpos_iff_eq_zero] using hh
  have hv (i : ι) : v i∈S := Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩)
  let R : (Fin (n+1) → Fin d → ℝ) → ι → Fin d → ℝ := fun x i => x (e.symm ⟨v i,hv i⟩)
  have hR : Measurable R := Measurable.of_eval (fun i => measurable_pi_apply _)
  have h := (sourceBrownian_ordered_positions_identDistrib P Q F G B C hB hC u hu hu0).comp hR
  have heB : R ∘ (fun ω (i : Fin (n+1)) => B (u i) ω)=(fun ω i => B (v i) ω) := by
    funext ω i
    simp only [R,Function.comp_def,u,e.apply_symm_apply]
  have heC : R ∘ (fun ω (i : Fin (n+1)) => C (u i) ω)=(fun ω i => C (v i) ω) := by
    funext ω i
    simp only [R,Function.comp_def,u,e.apply_symm_apply]
  simpa only [heB,heC] using h

end ProSto.Brownian
