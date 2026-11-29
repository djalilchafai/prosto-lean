import Mathlib

/-! Actual piecewise-constant continuous-time embedding of discrete
martingales, ch-martingales1430–1432. No usualness or supplied continuous-time
martingale/path contract is assumed. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Martingales
noncomputable section

 def sourceDiscreteFloorIndex (t : ℝ≥0) : ℕ := ⌊(t : ℝ)⌋₊

 def sourceDiscreteFloorProcess {Ω E : Type*} (M : ℕ → Ω → E) (t : ℝ≥0) (ω : Ω) : E :=
  M (sourceDiscreteFloorIndex t) ω

 def sourceDiscreteFloorFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) : Filtration ℝ≥0 mΩ where
  seq t := F (sourceDiscreteFloorIndex t)
  mono' := fun s t hst => F.mono (Nat.floor_mono (by exact_mod_cast hst))
  le' := fun t => F.le _

 theorem sourceDiscreteFloorIndex_nat (n : ℕ) : sourceDiscreteFloorIndex (n : ℝ≥0)=n := by
  simp [sourceDiscreteFloorIndex]

 theorem sourceDiscreteFloorIndex_right_eventually (t : ℝ≥0) :
    ∀ᶠ r in 𝓝[>] t, sourceDiscreteFloorIndex r=sourceDiscreteFloorIndex t := by
  let n := sourceDiscreteFloorIndex t
  have hlt : t<(n : ℝ≥0)+1 := by
    exact_mod_cast (Nat.lt_floor_add_one (t : ℝ))
  have hle : (n : ℝ≥0)≤t := by
    exact_mod_cast Nat.floor_le (NNReal.coe_nonneg t)
  filter_upwards [self_mem_nhdsWithin,
    (show ∀ᶠ r in 𝓝 t, r<(n : ℝ≥0)+1 from Iio_mem_nhds hlt).filter_mono nhdsWithin_le_nhds] with r hrt hrn
  apply (Nat.floor_eq_iff (NNReal.coe_nonneg r)).mpr
  constructor
  · exact_mod_cast hle.trans (le_of_lt hrt)
  · exact_mod_cast hrn

 theorem sourceDiscreteFloorIndex_left_eventually (t : ℝ≥0) (ht : t≠0) :
    ∃ n : ℕ, ∀ᶠ r in 𝓝[<] t, sourceDiscreteFloorIndex r=n := by
  let n : ℕ := ⌈(t : ℝ)⌉₊
  have htpos : 0<(t : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr ht)
  have hn : 0<n := Nat.ceil_pos.mpr htpos
  have hsub : n-1+1=n := Nat.sub_add_cancel hn
  have hceil : (n : ℝ)<(t : ℝ)+1 := Nat.ceil_lt_add_one (NNReal.coe_nonneg t)
  have htop : (t : ℝ)≤n := Nat.le_ceil (t : ℝ)
  have hcast : ((n-1 : ℕ) : ℝ)+1=(n : ℝ) := by exact_mod_cast hsub
  have hlo : ((n-1 : ℕ) : ℝ≥0)<t := by exact_mod_cast (show ((n-1 : ℕ) : ℝ)<(t : ℝ) by linarith)
  refine ⟨n-1,?_⟩
  filter_upwards [self_mem_nhdsWithin,
    (show ∀ᶠ r in 𝓝 t, ((n-1 : ℕ) : ℝ≥0)<r from Ioi_mem_nhds hlo).filter_mono nhdsWithin_le_nhds] with r hrt hrn
  apply (Nat.floor_eq_iff (NNReal.coe_nonneg r)).mpr
  constructor
  · exact_mod_cast hrn.le
  · have hrtR : (r : ℝ)<(t : ℝ) := by exact_mod_cast hrt
    linarith

 theorem sourceDiscreteFloorProcess_cadlag {Ω E : Type*} [TopologicalSpace E]
    (M : ℕ → Ω → E) (ω : Ω) : IsCadlag (fun t => sourceDiscreteFloorProcess M t ω) := by
  constructor
  · intro t
    exact tendsto_const_nhds.congr' ((sourceDiscreteFloorIndex_right_eventually t).mono
      (fun r hr => congrArg (fun n => M n ω) hr.symm))
  · intro t
    by_cases ht : t=0
    · subst t
      refine ⟨M 0 ω,?_⟩
      simp
    · obtain ⟨n,hn⟩ := sourceDiscreteFloorIndex_left_eventually t ht
      exact ⟨M n ω,tendsto_const_nhds.congr' (hn.mono (fun r hr => congrArg (fun n => M n ω) hr.symm))⟩

 theorem sourceDiscreteFloorProcess_martingale {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (F : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M F P) :
    Martingale (sourceDiscreteFloorProcess M) (sourceDiscreteFloorFiltration F) P := by
  refine ⟨fun t => hM.stronglyMeasurable _,?_⟩
  intro s t hst
  exact hM.condExp_ae_eq (Nat.floor_mono (by exact_mod_cast hst))

 theorem sourceDiscreteFloorProcess_at_nat {Ω E : Type*} (M : ℕ → Ω → E) (n : ℕ) :
    sourceDiscreteFloorProcess M (n : ℝ≥0)=M n := by
  funext ω
  simp only [sourceDiscreteFloorProcess,sourceDiscreteFloorIndex_nat]

end
end ProSto.Martingales
