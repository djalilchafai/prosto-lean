import ProSto.Martingales.MandelbrotCascadeLevelExpectations
import ProSto.Martingales.DoobKrickebergConvergence
import Mathlib.Probability.Martingale.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! Actual generation history and propagation identities for the Mandelbrot
cascade, exam2025:174–201,474–485. No martingale property is a premise. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace ProSto.Martingales

theorem mandelbrotCascadeWord_snoc {k : ℕ} (a : mandelbrotCascadeLevel k) (b : Bool) :
    List.ofFn (Fin.snoc a b) = List.ofFn a ++ [b] := by
  rw [List.ofFn_succ']
  simp

theorem mandelbrotCascadePrefix_snoc {k : ℕ} (a : mandelbrotCascadeLevel k)
    (b : Bool) (j : Fin k) :
    mandelbrotCascadePrefix (Fin.snoc a b) j.castSucc = mandelbrotCascadePrefix a j := by
  unfold mandelbrotCascadePrefix
  rw [mandelbrotCascadeWord_snoc]
  exact List.take_append_of_le_length (by simp)

theorem mandelbrotCascadePrefix_last {k : ℕ} (a : mandelbrotCascadeLevel (k+1)) :
    mandelbrotCascadePrefix a (Fin.last k) = List.ofFn a := by
  simp [mandelbrotCascadePrefix]

theorem mandelbrotCascadeVertexEnergy_snoc {Ω : Type*} (W : List Bool → Ω → ℝ)
    (root : ℝ) {k : ℕ} (a : mandelbrotCascadeLevel k) (b : Bool) (ω : Ω) :
    mandelbrotCascadeVertexEnergy W root (Fin.snoc a b) ω =
      W (List.ofFn (Fin.snoc a b)) ω / 2 * mandelbrotCascadeVertexEnergy W root a ω := by
  unfold mandelbrotCascadeVertexEnergy
  rw [Fin.prod_univ_castSucc]
  simp_rw [mandelbrotCascadePrefix_snoc,mandelbrotCascadePrefix_last]
  rw [pow_succ]
  field_simp

theorem mandelbrotCascadeTotalEnergy_succ {Ω : Type*} (W : List Bool → Ω → ℝ)
    (root : ℝ) (k : ℕ) (ω : Ω) :
    mandelbrotCascadeTotalEnergy W root (k+1) ω =
      ∑ a : mandelbrotCascadeLevel k, ∑ b : Bool,
        W (List.ofFn (Fin.snoc a b)) ω / 2 * mandelbrotCascadeVertexEnergy W root a ω := by
  calc
    _ = ∑ z : Bool × mandelbrotCascadeLevel k,
        mandelbrotCascadeVertexEnergy W root (Fin.snoc z.2 z.1) ω := by
      exact (Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (k+1) => Bool))
        (fun a => mandelbrotCascadeVertexEnergy W root a ω)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type,Finset.sum_comm]
      simp_rw [mandelbrotCascadeVertexEnergy_snoc]

def mandelbrotCascadeFiltration {Ω : Type*} [m : MeasurableSpace Ω]
    (W : List Bool → Ω → ℝ) (hm : ∀ v, Measurable (W v)) : Filtration ℕ m where
  seq k := ⨆ v : List Bool, ⨆ (_ : v ≠ [] ∧ v.length ≤ k),
    MeasurableSpace.comap (W v) inferInstance
  mono' := by
    intro k n hkn
    exact iSup_le fun v => iSup_le fun hv =>
      le_iSup_of_le v (le_iSup_of_le ⟨hv.1,hv.2.trans hkn⟩ le_rfl)
  le' := fun k => iSup_le fun v => iSup_le fun _ => (hm v).comap_le

theorem mandelbrotCascade_weight_measurable_past
    {Ω : Type*} [MeasurableSpace Ω] (W : List Bool → Ω → ℝ)
    (hm : ∀ v, Measurable (W v)) (k : ℕ) (v : List Bool)
    (hv : v ≠ [] ∧ v.length ≤ k) :
    Measurable[mandelbrotCascadeFiltration W hm k] (W v) :=
  Measurable.of_comap_le (le_iSup_of_le v (le_iSup_of_le hv le_rfl))

theorem mandelbrotCascadeVertexEnergy_measurable_past
    {Ω : Type*} [MeasurableSpace Ω] (W : List Bool → Ω → ℝ)
    (hm : ∀ v, Measurable (W v)) (root : ℝ) (k : ℕ) (a : mandelbrotCascadeLevel k) :
    Measurable[mandelbrotCascadeFiltration W hm k] (mandelbrotCascadeVertexEnergy W root a) := by
  change Measurable[mandelbrotCascadeFiltration W hm k]
    (fun ω => root / (2:ℝ)^k * ∏ j : Fin k, W (mandelbrotCascadePrefix a j) ω)
  suffices hp : Measurable[mandelbrotCascadeFiltration W hm k]
      (fun ω => ∏ j : Fin k, W (mandelbrotCascadePrefix a j) ω) from hp.const_mul _
  refine Finset.measurable_prod _ fun j hj => ?_
  apply mandelbrotCascade_weight_measurable_past W hm k
  constructor
  · intro he
    have hh := mandelbrotCascadePrefix_length a j
    rw [he] at hh
    simp only [List.length_nil] at hh
    omega
  · rw [mandelbrotCascadePrefix_length]
    omega

theorem mandelbrotCascadeTotalEnergy_adapted
    {Ω : Type*} [MeasurableSpace Ω] (W : List Bool → Ω → ℝ)
    (hm : ∀ v, Measurable (W v)) (root : ℝ) :
    Adapted (mandelbrotCascadeFiltration W hm) (mandelbrotCascadeTotalEnergy W root) := by
  intro k
  unfold mandelbrotCascadeTotalEnergy
  exact Finset.measurable_sum _ (fun a _ =>
    mandelbrotCascadeVertexEnergy_measurable_past W hm root k a)

theorem mandelbrotCascade_fresh_weight_independent_past
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : List Bool → Ω → ℝ) (hm : ∀ v, Measurable (W v)) (hi : iIndepFun W P)
    (k : ℕ) (v : List Bool) (hv : v.length = k+1) :
    Indep (MeasurableSpace.comap (W v) inferInstance) (mandelbrotCascadeFiltration W hm k) P := by
  let S : Set (List Bool) := {u | u ≠ [] ∧ u.length ≤ k}
  have hd : Disjoint S {v} := by
    apply disjoint_left.mpr
    intro u hu hu'
    have he : u=v := hu'
    subst u
    have hh := hu.2
    rw [hv] at hh
    omega
  have hh := indep_iSup_of_disjoint (fun u => (hm u).comap_le) hi hd
  simpa [S,mandelbrotCascadeFiltration] using hh.symm

theorem mandelbrotCascadeVertexEnergy_child_condExp
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : List Bool → Ω → ℝ) (hm : ∀ v, Measurable (W v)) (hi : iIndepFun W P)
    (hint : ∀ v, Integrable (W v) P) (hmean : ∀ v, (∫ ω, W v ω ∂P) = 1)
    (root : ℝ) (k : ℕ) (a : mandelbrotCascadeLevel k) (b : Bool) :
    P[mandelbrotCascadeVertexEnergy W root (Fin.snoc a b) |
      mandelbrotCascadeFiltration W hm k] =ᵐ[P]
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
  have hf : StronglyMeasurable[mandelbrotCascadeFiltration W hm k] f :=
    ((mandelbrotCascadeVertexEnergy_measurable_past W hm root k a).div_const 2).stronglyMeasurable
  have hcw := condExp_indep_eq (hm v).comap_le ((mandelbrotCascadeFiltration W hm).le k)
    (show StronglyMeasurable[MeasurableSpace.comap (W v) inferInstance] (W v) from
      (comap_measurable (W v)).stronglyMeasurable)
    (mandelbrotCascade_fresh_weight_independent_past P W hm hi k v (by simp [v]))
  rw [hmean] at hcw
  rw [he]
  refine (condExp_mul_of_stronglyMeasurable_left hf hfi (hint v)).trans ?_
  filter_upwards [hcw] with ω hω
  simp only [Pi.mul_apply,hω,mul_one]
  rfl

theorem mandelbrotCascadeTotalEnergy_martingale
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : List Bool → Ω → ℝ) (hm : ∀ v, Measurable (W v)) (hi : iIndepFun W P)
    (hint : ∀ v, Integrable (W v) P) (hmean : ∀ v, (∫ ω, W v ω ∂P) = 1)
    (root : ℝ) :
    Martingale (mandelbrotCascadeTotalEnergy W root) (mandelbrotCascadeFiltration W hm) P := by
  have hg (k : ℕ) (a : mandelbrotCascadeLevel k) :=
    mandelbrotCascadeVertexEnergy_integrable P W hm hi hint root a
  apply martingale_nat (mandelbrotCascadeTotalEnergy_adapted W hm root).stronglyAdapted
    (fun k => (mandelbrotCascadeTotalEnergy_expectation P W hm hi hint hmean root k).1)
  intro k
  let F := mandelbrotCascadeFiltration W hm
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
    have hc (b : Bool) := mandelbrotCascadeVertexEnergy_child_condExp P W hm hi hint hmean root k a b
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

theorem mandelbrotCascadeTotalEnergy_nonnegative
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : List Bool → Ω → ℝ)
    (hW : ∀ v, 0 ≤ᵐ[P] W v) (root : ℝ) (hroot : 0 ≤ root) (k : ℕ) :
    0 ≤ᵐ[P] mandelbrotCascadeTotalEnergy W root k := by
  filter_upwards [ae_all_iff.mpr hW] with ω hω
  unfold mandelbrotCascadeTotalEnergy mandelbrotCascadeVertexEnergy
  apply Finset.sum_nonneg
  intro a ha
  exact mul_nonneg (div_nonneg hroot (by positivity))
    (Finset.prod_nonneg (fun j hj => hω _))

/-- The printed nonnegative-martingale / L1-bounded submartingale argument
applied to the actual cascade. The limit is integrable, without an L2 input. -/
theorem mandelbrotCascadeTotalEnergy_ae_convergence
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : List Bool → Ω → ℝ) (hm : ∀ v, Measurable (W v)) (hi : iIndepFun W P)
    (hint : ∀ v, Integrable (W v) P) (hmean : ∀ v, (∫ ω, W v ω ∂P) = 1)
    (hW : ∀ v, 0 ≤ᵐ[P] W v) (root : ℝ) (hroot : 0 ≤ root) :
    ∃ L : Ω → ℝ, Integrable L P ∧
      (∀ᵐ ω ∂P, Tendsto (fun k => mandelbrotCascadeTotalEnergy W root k ω) atTop (𝓝 (L ω))) ∧
      0 ≤ᵐ[P] L := by
  have hmart := mandelbrotCascadeTotalEnergy_martingale P W hm hi hint hmean root
  have hpos (k : ℕ) := mandelbrotCascadeTotalEnergy_nonnegative P W hW root hroot k
  have hb : BddAbove (range (fun k => ∫ ω, |mandelbrotCascadeTotalEnergy W root k ω| ∂P)) := by
    refine ⟨root,?_⟩
    rintro _ ⟨k,rfl⟩
    have he : (∫ ω, |mandelbrotCascadeTotalEnergy W root k ω| ∂P) = root := by
      calc
        _ = ∫ ω, mandelbrotCascadeTotalEnergy W root k ω ∂P :=
          integral_congr_ae ((hpos k).mono fun ω hω => abs_of_nonneg hω)
        _ = root := (mandelbrotCascadeTotalEnergy_expectation P W hm hi hint hmean root k).2
    exact he.le
  obtain ⟨L,hL,hconv,_⟩ := submartingale_L1_bounded_source_convergence
    (mandelbrotCascadeFiltration W hm) (mandelbrotCascadeTotalEnergy W root) hmart.submartingale hb
  refine ⟨L,hL,hconv,?_⟩
  filter_upwards [hconv,ae_all_iff.mpr hpos] with ω hω hp
  exact ge_of_tendsto hω (Filter.Eventually.of_forall hp)

end ProSto.Martingales
