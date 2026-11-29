import ProSto.Brownian.ItoSourceAtomCompensatedSquare

/-! Products of disjoint elementary Brownian atoms are actual L1
martingales. A past L2 random variable may weight a future L2 atom without
requiring their product coefficient to be in L2 or assuming fourth moments. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}

lemma itoSource_past_weighted_atom_martingale
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    {s v : ℝ≥0} (hsv : s ≤ v) {U V : Ω → ℝ}
    (hU : Measurable[F s] U) (hU2 : MemLp U 2 P)
    (hV : Measurable[F s] V) (hV2 : MemLp V 2 P) :
    Martingale (fun t ω => V ω*itoSourceAtomProcess (fun r ω => B r ω j) s v U t ω) F P := by
  let M := itoSourceAtomProcess (fun r ω => B r ω j) s v U
  have hM := itoSourceAtomProcess_martingale hB j hsv hU hU2
  have hi (t : ℝ≥0) : Integrable (fun ω => V ω*M t ω) P :=
    hV2.integrable_mul (itoSourceAtomProcess_memLp hB j hsv hU hU2 t)
  have hm (t : ℝ≥0) : Measurable[F t] (fun ω => V ω*M t ω) := by
    by_cases hts : t ≤ s
    · have hz : M t=0 := itoSourceAtomProcess_before (fun r ω => B r ω j) hsv hts U
      simp only [hz,Pi.zero_apply,mul_zero]
      exact measurable_const
    · exact (hV.mono (F.mono (lt_of_not_ge hts).le) le_rfl).mul
        (itoSourceAtomProcess_adapted hB j hsv hU t)
  refine ⟨fun t => (hm t).stronglyMeasurable,?_⟩
  intro u t hut
  by_cases hsu : s ≤ u
  · have hVu := (hV.mono (F.mono hsu) le_rfl).stronglyMeasurable
    have hp := condExp_mul_of_stronglyMeasurable_left hVu (hi t) (hM.integrable t)
    have hc := hM.2 u t hut
    filter_upwards [hp,hc] with ω hpω hcω
    change P[(fun ω => V ω*M t ω) | F u] ω=V ω*M u ω
    change P[(fun ω => V ω*M t ω) | F u] ω=V ω*P[M t | F u] ω at hpω
    rw [hcω] at hpω
    exact hpω
  · have hus : u ≤ s := (lt_of_not_ge hsu).le
    have hzero : M u=0 := itoSourceAtomProcess_before (fun r ω => B r ω j) hsv hus U
    have hprod0 : P[(fun ω => V ω*M t ω) | F s] =ᵐ[P] 0 := by
      have hp := condExp_mul_of_stronglyMeasurable_left hV.stronglyMeasurable (hi t) (hM.integrable t)
      have hz : P[M t | F s] =ᵐ[P] 0 := itoSourceAtomProcess_condExp_start_zero hB j hsv hU hU2 t
      filter_upwards [hp,hz] with ω hpω hzω
      change P[(fun ω => V ω*M t ω) | F s] ω=0
      change P[(fun ω => V ω*M t ω) | F s] ω=V ω*P[M t | F s] ω at hpω
      change P[M t | F s] ω=0 at hzω
      rw [hzω,mul_zero] at hpω
      exact hpω
    have htower := condExp_condExp_of_le (μ := P) (f := fun ω => V ω*M t ω) (F.mono hus) (F.le s)
    have hh : P[(fun ω => V ω*M t ω) | F u] =ᵐ[P] 0 :=
      htower.symm.trans ((condExp_congr_ae hprod0).trans (by simp))
    change P[(fun ω => V ω*M t ω) | F u] =ᵐ[P] (fun ω => V ω*M u ω)
    filter_upwards [hh] with ω hω
    change P[(fun ω => V ω*M t ω) | F u] ω=V ω*M u ω
    rw [show M u ω=0 from congrFun hzero ω,mul_zero]
    exact hω

lemma itoSource_disjoint_atom_product_martingale
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    {s v r w : ℝ≥0} (hsv : s ≤ v) (hvr : v ≤ r) (hrw : r ≤ w)
    {U V : Ω → ℝ} (hU : Measurable[F s] U) (hU2 : MemLp U 2 P)
    (hV : Measurable[F r] V) (hV2 : MemLp V 2 P) :
    Martingale (fun t ω => itoSourceAtomProcess (fun a ω => B a ω j) s v U t ω*
      itoSourceAtomProcess (fun a ω => B a ω j) r w V t ω) F P := by
  let M := itoSourceAtomProcess (fun a ω => B a ω j) s v U
  have hMv : Measurable[F r] (M v) := (itoSourceAtomProcess_adapted hB j hsv hU v).mono
    (F.mono hvr) le_rfl
  have hM2 : MemLp (M v) 2 P := itoSourceAtomProcess_memLp hB j hsv hU hU2 v
  have hh := itoSource_past_weighted_atom_martingale hB j hrw hV hV2 hMv hM2
  convert hh using 1
  funext t ω
  by_cases htr : t ≤ r
  · have hz := congrFun (itoSourceAtomProcess_before (fun a ω => B a ω j) hrw htr V) ω
    rw [hz]
    simp only [Pi.zero_apply,mul_zero]
  · have hvt : v ≤ t := hvr.trans (lt_of_not_ge htr).le
    have he : M t=M v := (itoSourceAtomProcess_after (fun a ω => B a ω j) hsv hvt U).trans
      (itoSourceAtomProcess_after (fun a ω => B a ω j) hsv le_rfl U).symm
    rw [show itoSourceAtomProcess (fun a ω => B a ω j) s v U t ω=M v ω from congrFun he ω]

end
end ProSto.Brownian
