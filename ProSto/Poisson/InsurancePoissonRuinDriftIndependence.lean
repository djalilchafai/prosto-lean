import ProSto.Poisson.InsurancePoissonRuinFullSourceTheorem
import Mathlib.Probability.Independence.Process.Basic

/-! Actual first-arrival restart independence used by the positive-safety
argument in examen-prosto-2025-2026.tex:134–135. These are general independence
lemmas; no safety probability or drift/oscillation conclusion is assumed. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace ProSto.Poisson

/-- An iid waiting clock's first wait is independent of the actual remaining
sequence; only independence, not exponential memorylessness, is needed here. -/
theorem insuranceRuinDrift_head_independent_tail
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (E n)) (hi : iIndepFun E P) :
    IndepFun (E 0) (fun ω n => E (n+1) ω) P := by
  let m (n : ℕ) := MeasurableSpace.comap (E n) inferInstance
  let head := ⨆ n ∈ ({0} : Set ℕ), m n
  let tail := ⨆ n ∈ Set.Ioi (0 : ℕ), m n
  have hs : Indep head tail P := indep_iSup_of_disjoint
    (fun n => (hm n).comap_le) ((iIndepFun_iff_iIndep _ E P).mp hi) (by simp)
  have hh : m 0 ≤ head := le_iSup_of_le 0 (le_iSup_of_le (by simp) le_rfl)
  have ht : Measurable[tail] (fun ω n => E (n+1) ω) := by
    apply measurable_pi_iff.mpr
    intro n
    exact measurable_iff_comap_le.mpr
      (le_iSup_of_le (n+1) (le_iSup_of_le (by simp) le_rfl))
  change Indep (m 0) (MeasurableSpace.comap (fun ω n => E (n+1) ω) inferInstance) P
  rw [Indep_iff] at hs ⊢
  intro A B hA hB
  exact hs A B (hh A hA) (ht.comap_le B hB)

/-- Reorder a genuine independent restart: C⊥(Y,Z) and Y⊥Z imply
Y⊥(C,Z). All product laws are derived from the actual original joint law. -/
theorem insuranceRuinDrift_independent_regroup
    {Ω C Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace C]
    [MeasurableSpace Y] [MeasurableSpace Z]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (f : Ω → C) (g : Ω → Y) (h : Ω → Z)
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hfg : IndepFun f (fun ω => (g ω,h ω)) P) (hgh : IndepFun g h P) :
    IndepFun g (fun ω => (f ω,h ω)) P := by
  let perm : C × Y × Z → Y × C × Z := fun u => (u.2.1,(u.1,u.2.2))
  have hperm : ((P.map f).prod ((P.map g).prod (P.map h))).map perm =
      (P.map g).prod ((P.map f).prod (P.map h)) := by
    apply Measure.ext_prod₃
    intro A B D hA hB hD
    rw [Measure.map_apply (by fun_prop) (hA.prod (hB.prod hD))]
    have he : perm ⁻¹' (A ×ˢ B ×ˢ D) = B ×ˢ A ×ˢ D := by
      ext u
      simp [perm, and_left_comm]
    rw [he]
    simp only [Measure.prod_prod]
    ring
  have hfh := hfg.comp measurable_id measurable_snd
  apply (indepFun_iff_map_prod_eq_prod_map_map hg.aemeasurable
    (hf.prodMk hh).aemeasurable).mpr
  rw [hfh.map_prod_eq_prod_map_map hf.aemeasurable hh.aemeasurable]
  calc
    P.map (fun ω => (g ω,(f ω,h ω))) =
        (P.map (fun ω => (f ω,(g ω,h ω)))).map perm := by
      rw [Measure.map_map (by fun_prop) (hf.prodMk (hg.prodMk hh))]
      rfl
    _ = _ := by
      rw [hfg.map_prod_eq_prod_map_map hf.aemeasurable (hg.prodMk hh).aemeasurable,
        hgh.map_prod_eq_prod_map_map hg.aemeasurable hh.aemeasurable]
      exact hperm

end ProSto.Poisson
