import ProSto.Basics.StableLevyCanonicalProcessModel

/-! Derived Lévy-process properties of the actual canonical measurable
càdlàg construction. No target process law/regularity/independence premise
is used. This does not yet assert a trajectory scaling limit. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyCanonicalProcess_increment_independent (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {k : ℕ}
    (v : Fin (k+1) → ℝ≥0) (hv : Monotone v) :
    iIndepFun (fun j : Fin k => fun z : ℕ → ℝ => stableLevyCanonicalProcess α p hα hα2 hp0 hp1 (v j.succ) z-
      stableLevyCanonicalProcess α p hα hα2 hp0 hp1 (v j.castSucc) z)
      (stableLevyCanonicalLaw α p hα hα2 hp0 hp1) :=
  stableLevyCadlagProcess_increment_independent α p hα hα2 hp0 hp1 _ stableLevyCanonicalDenseTimes_zero stableLevyCanonicalDenseTimes_dense v hv

theorem stableLevyCanonicalProcess_sub_hasLaw (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (s t : ℝ≥0) (hst : s ≤ t) :
    HasLaw (fun z : ℕ → ℝ => stableLevyCanonicalProcess α p hα hα2 hp0 hp1 t z-
      stableLevyCanonicalProcess α p hα hα2 hp0 hp1 s z)
      (stableLevyProcessMarginal α p hα hα2 hp0 hp1 (t-s)) (stableLevyCanonicalLaw α p hα hα2 hp0 hp1) :=
  stableLevyCadlagProcess_sub_hasLaw α p hα hα2 hp0 hp1 _ stableLevyCanonicalDenseTimes_zero stableLevyCanonicalDenseTimes_dense s t hst

theorem stableLevyCanonicalProcess_stochastic_continuity (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (v : ℕ → ℝ≥0) (t : ℝ≥0) (hv : Tendsto v atTop (𝓝 t)) :
    TendstoInMeasure (stableLevyCanonicalLaw α p hα hα2 hp0 hp1)
      (fun n => stableLevyCanonicalProcess α p hα hα2 hp0 hp1 (v n)) atTop
      (stableLevyCanonicalProcess α p hα hα2 hp0 hp1 t) :=
  stableLevyCadlagProcess_stochastic_continuity α p hα hα2 hp0 hp1 _ stableLevyCanonicalDenseTimes_zero stableLevyCanonicalDenseTimes_dense v t hv

theorem stableLevy_canonical_cadlag_levy_process (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let B := stableLevyCanonicalProcess α p hα hα2 hp0 hp1
    let P := stableLevyCanonicalLaw α p hα hα2 hp0 hp1
    (∀ t, Measurable (B t)) ∧
    (B 0 =ᵐ[P] (fun _ => 0)) ∧
    (∀ z, IsCadlag (fun t => B t z)) ∧
    (∀ (k : ℕ) (v : Fin (k+1) → ℝ≥0), Monotone v →
      iIndepFun (fun j : Fin k => fun z => B (v j.succ) z-B (v j.castSucc) z) P) ∧
    (∀ s t : ℝ≥0, s ≤ t → HasLaw (fun z => B t z-B s z)
      (stableLevyProcessMarginal α p hα hα2 hp0 hp1 (t-s)) P) ∧
    (∀ (v : ℕ → ℝ≥0) (t : ℝ≥0), Tendsto v atTop (𝓝 t) →
      TendstoInMeasure P (fun n => B (v n)) atTop (B t)) := by
  exact ⟨stableLevyCanonicalProcess_measurable α p hα hα2 hp0 hp1,
    stableLevyCanonicalProcess_zero_ae α p hα hα2 hp0 hp1,
    stableLevyCanonicalProcess_isCadlag α p hα hα2 hp0 hp1,
    fun k v hv => stableLevyCanonicalProcess_increment_independent α p hα hα2 hp0 hp1 v hv,
    stableLevyCanonicalProcess_sub_hasLaw α p hα hα2 hp0 hp1,
    stableLevyCanonicalProcess_stochastic_continuity α p hα hα2 hp0 hp1⟩

end ProSto.Basics
