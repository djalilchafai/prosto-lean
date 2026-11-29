import ProSto.Martingales.MandelbrotCascadeFiltration

/-! The alternate literal reading of exam2025:201 with the depth-zero random
weight included in the cumulative history. Energies are the unchanged actual
functions; they never multiply the root-coordinate weight. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace ProSto.Martingales

def mandelbrotCascadeRootFiltration {Ω : Type*} [m : MeasurableSpace Ω]
    (W : List Bool → Ω → ℝ) (hm : ∀ v, Measurable (W v)) : Filtration ℕ m where
  seq k := ⨆ v : List Bool, ⨆ (_ : v.length ≤ k),
    MeasurableSpace.comap (W v) inferInstance
  mono' := by
    intro k n hkn
    exact iSup_le fun v => iSup_le fun hv =>
      le_iSup_of_le v (le_iSup_of_le (hv.trans hkn) le_rfl)
  le' := fun k => iSup_le fun v => iSup_le fun _ => (hm v).comap_le

theorem mandelbrotCascadeFiltration_le_root_history
    {Ω : Type*} [MeasurableSpace Ω] (W : List Bool → Ω → ℝ)
    (hm : ∀ v, Measurable (W v)) (k : ℕ) :
    mandelbrotCascadeFiltration W hm k ≤ mandelbrotCascadeRootFiltration W hm k := by
  exact iSup_le fun v => iSup_le fun hv => le_iSup_of_le v (le_iSup_of_le hv.2 le_rfl)

theorem mandelbrotCascadeRootFiltration_zero
    {Ω : Type*} [MeasurableSpace Ω] (W : List Bool → Ω → ℝ)
    (hm : ∀ v, Measurable (W v)) :
    mandelbrotCascadeRootFiltration W hm 0 = MeasurableSpace.comap (W []) inferInstance := by
  apply le_antisymm
  · apply iSup_le
    intro v
    apply iSup_le
    intro hv
    cases v with
    | nil => exact le_rfl
    | cons b v => simp at hv
  · exact le_iSup_of_le [] (le_iSup_of_le (by simp : ([] : List Bool).length ≤ 0) le_rfl)

theorem mandelbrotCascadeTotalEnergy_root_history_adapted
    {Ω : Type*} [MeasurableSpace Ω] (W : List Bool → Ω → ℝ)
    (hm : ∀ v, Measurable (W v)) (root : ℝ) :
    Adapted (mandelbrotCascadeRootFiltration W hm) (mandelbrotCascadeTotalEnergy W root) := by
  intro k
  exact (mandelbrotCascadeTotalEnergy_adapted W hm root k).mono
    (mandelbrotCascadeFiltration_le_root_history W hm k) le_rfl

theorem mandelbrotCascade_fresh_weight_independent_root_history
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : List Bool → Ω → ℝ) (hm : ∀ v, Measurable (W v)) (hi : iIndepFun W P)
    (k : ℕ) (v : List Bool) (hv : v.length = k+1) :
    Indep (MeasurableSpace.comap (W v) inferInstance) (mandelbrotCascadeRootFiltration W hm k) P := by
  let S : Set (List Bool) := {u | u.length ≤ k}
  have hd : Disjoint S {v} := by
    apply disjoint_left.mpr
    intro u hu huv
    have he : u=v := huv
    subst u
    change v.length ≤ k at hu
    rw [hv] at hu
    omega
  have hh := indep_iSup_of_disjoint (fun u => (hm u).comap_le) hi hd
  simpa [S,mandelbrotCascadeRootFiltration] using hh.symm

theorem mandelbrotCascadeVertexEnergy_child_condExp_root_history
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : List Bool → Ω → ℝ) (hm : ∀ v, Measurable (W v)) (hi : iIndepFun W P)
    (hint : ∀ v, Integrable (W v) P) (hmean : ∀ v, (∫ ω, W v ω ∂P) = 1)
    (root : ℝ) (k : ℕ) (a : mandelbrotCascadeLevel k) (b : Bool) :
    P[mandelbrotCascadeVertexEnergy W root (Fin.snoc a b) |
      mandelbrotCascadeRootFiltration W hm k] =ᵐ[P]
      (fun ω => mandelbrotCascadeVertexEnergy W root a ω / 2) := by
  let v := List.ofFn (Fin.snoc a b)
  let f := fun ω => mandelbrotCascadeVertexEnergy W root a ω / 2
  have he : mandelbrotCascadeVertexEnergy W root (Fin.snoc a b) = f * W v := by
    funext ω
    rw [mandelbrotCascadeVertexEnergy_snoc]
    dsimp [f,v]
    ring
  have hfi : Integrable (f * W v) P := by
    rw [← he]
    exact mandelbrotCascadeVertexEnergy_integrable P W hm hi hint root _
  have hf : StronglyMeasurable[mandelbrotCascadeRootFiltration W hm k] f :=
    (((mandelbrotCascadeVertexEnergy_measurable_past W hm root k a).mono
        (mandelbrotCascadeFiltration_le_root_history W hm k) le_rfl).div_const 2).stronglyMeasurable
  have hcw := condExp_indep_eq (hm v).comap_le ((mandelbrotCascadeRootFiltration W hm).le k)
    (show StronglyMeasurable[MeasurableSpace.comap (W v) inferInstance] (W v) from
      (comap_measurable (W v)).stronglyMeasurable)
    (mandelbrotCascade_fresh_weight_independent_root_history P W hm hi k v (by simp [v]))
  rw [hmean] at hcw
  rw [he]
  refine (condExp_mul_of_stronglyMeasurable_left hf hfi (hint v)).trans ?_
  filter_upwards [hcw] with ω hω
  simp only [Pi.mul_apply,hω,mul_one]
  rfl

theorem mandelbrotCascadeTotalEnergy_root_history_martingale
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : List Bool → Ω → ℝ) (hm : ∀ v, Measurable (W v)) (hi : iIndepFun W P)
    (hint : ∀ v, Integrable (W v) P) (hmean : ∀ v, (∫ ω, W v ω ∂P) = 1)
    (root : ℝ) :
    Martingale (mandelbrotCascadeTotalEnergy W root) (mandelbrotCascadeRootFiltration W hm) P := by
  have hg (k : ℕ) (a : mandelbrotCascadeLevel k) :=
    mandelbrotCascadeVertexEnergy_integrable P W hm hi hint root a
  apply martingale_nat (mandelbrotCascadeTotalEnergy_root_history_adapted W hm root).stronglyAdapted
    (fun k => (mandelbrotCascadeTotalEnergy_expectation P W hm hi hint hmean root k).1)
  intro k
  let F := mandelbrotCascadeRootFiltration W hm
  have hid : mandelbrotCascadeTotalEnergy W root (k+1) =
      fun ω => ∑ a : mandelbrotCascadeLevel k, ∑ b : Bool,
        mandelbrotCascadeVertexEnergy W root (Fin.snoc a b) ω := by
    funext ω
    rw [mandelbrotCascadeTotalEnergy_succ]
    simp_rw [← mandelbrotCascadeVertexEnergy_snoc]
  have hirow (a : mandelbrotCascadeLevel k) : Integrable
      (fun ω => ∑ b : Bool, mandelbrotCascadeVertexEnergy W root (Fin.snoc a b) ω) P :=
    integrable_finsetSum _ (fun b _ => hg _ _)
  have hrow (a : mandelbrotCascadeLevel k) :
      P[(fun ω => ∑ b : Bool, mandelbrotCascadeVertexEnergy W root (Fin.snoc a b) ω) | F k]
      =ᵐ[P] mandelbrotCascadeVertexEnergy W root a := by
    have hh := condExp_finsetSum (fun b (_ : b ∈ (Finset.univ : Finset Bool)) => hg (k+1) (Fin.snoc a b)) (F k)
    have hsumfun : (∑ b : Bool, mandelbrotCascadeVertexEnergy W root (Fin.snoc a b)) =
        (fun ω => ∑ b : Bool, mandelbrotCascadeVertexEnergy W root (Fin.snoc a b) ω) := by
      funext ω
      simp only [Finset.sum_apply]
    rw [hsumfun] at hh
    have hc (b : Bool) := mandelbrotCascadeVertexEnergy_child_condExp_root_history P W hm hi hint hmean root k a b
    filter_upwards [hh,ae_all_iff.mpr hc] with ω hω hcω
    simp only [Finset.sum_apply] at hω
    rw [hω]
    calc
      _ = ∑ _b : Bool, mandelbrotCascadeVertexEnergy W root a ω / 2 := by
        apply Finset.sum_congr rfl
        intro b hb
        exact hcω b
      _ = _ := by simp; ring
  rw [hid]
  have hh := condExp_finsetSum (fun a (_ : a ∈ (Finset.univ : Finset (mandelbrotCascadeLevel k))) => hirow a) (F k)
  have hsumfun : (∑ a : mandelbrotCascadeLevel k,
      (fun ω => ∑ b : Bool, mandelbrotCascadeVertexEnergy W root (Fin.snoc a b) ω)) =
      (fun ω => ∑ a : mandelbrotCascadeLevel k, ∑ b : Bool,
        mandelbrotCascadeVertexEnergy W root (Fin.snoc a b) ω) := by
    funext ω
    simp only [Finset.sum_apply]
  rw [hsumfun] at hh
  filter_upwards [hh,ae_all_iff.mpr hrow] with ω hω hrω
  simp only [Finset.sum_apply] at hω
  rw [hω]
  simp_rw [hrω]
  rfl

end ProSto.Martingales
