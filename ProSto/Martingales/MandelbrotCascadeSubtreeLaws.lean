import ProSto.Martingales.MandelbrotCascadeLevelLaws
import Mathlib.Data.Fin.Tuple.Basic

/-! Actual left/right subtree energies for exam2025:205–207 and489–496.
The concrete subtree laws and joint independence are derived from the original
weights. Second-moment recurrence, L2 convergence and limit positivity remain separate. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace ProSto.Martingales

def mandelbrotCascadeShiftWeights {Ω : Type*} (W : List Bool → Ω → ℝ)
    (b : Bool) (v : List Bool) : Ω → ℝ := W (b::v)

theorem mandelbrotCascadeWord_cons {k : ℕ} (b : Bool) (a : mandelbrotCascadeLevel k) :
    List.ofFn (Fin.cons b a) = b :: List.ofFn a := by
  rw [List.ofFn_succ]
  simp

theorem mandelbrotCascadePrefix_cons_zero {k : ℕ} (b : Bool) (a : mandelbrotCascadeLevel k) :
    mandelbrotCascadePrefix (Fin.cons b a) 0 = [b] := by
  simp [mandelbrotCascadePrefix]

theorem mandelbrotCascadePrefix_cons_succ {k : ℕ} (b : Bool)
    (a : mandelbrotCascadeLevel k) (j : Fin k) :
    mandelbrotCascadePrefix (Fin.cons b a) j.succ = b :: mandelbrotCascadePrefix a j := by
  simp [mandelbrotCascadePrefix]

theorem mandelbrotCascadeVertexEnergy_cons {Ω : Type*} (W : List Bool → Ω → ℝ)
    (root : ℝ) {k : ℕ} (b : Bool) (a : mandelbrotCascadeLevel k) (ω : Ω) :
    mandelbrotCascadeVertexEnergy W root (Fin.cons b a) ω =
      W [b] ω / 2 * mandelbrotCascadeVertexEnergy (mandelbrotCascadeShiftWeights W b) root a ω := by
  unfold mandelbrotCascadeVertexEnergy
  rw [Fin.prod_univ_succ]
  simp_rw [mandelbrotCascadePrefix_cons_zero,mandelbrotCascadePrefix_cons_succ]
  unfold mandelbrotCascadeShiftWeights
  rw [pow_succ]
  field_simp

theorem mandelbrotCascadeTotalEnergy_subtree_identity {Ω : Type*}
    (W : List Bool → Ω → ℝ) (root : ℝ) (k : ℕ) (ω : Ω) :
    mandelbrotCascadeTotalEnergy W root (k+1) ω =
      ∑ b : Bool, W [b] ω / 2 *
        mandelbrotCascadeTotalEnergy (mandelbrotCascadeShiftWeights W b) root k ω := by
  calc
    _ = ∑ z : Bool × mandelbrotCascadeLevel k,
        mandelbrotCascadeVertexEnergy W root (Fin.cons z.1 z.2) ω :=
      (Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => Bool))
        (fun a => mandelbrotCascadeVertexEnergy W root a ω)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro b hb
      simp_rw [mandelbrotCascadeVertexEnergy_cons]
      rw [← Finset.mul_sum]
      rfl

abbrev MandelbrotCascadeNonemptyWord := {v : List Bool // v ≠ []}

theorem mandelbrotCascadeShiftWeights_independent
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : List Bool → Ω → ℝ) (hi : iIndepFun W P) (b : Bool) :
    iIndepFun (mandelbrotCascadeShiftWeights W b) P := by
  exact hi.precomp (g := fun v : List Bool => b::v) (by
    intro v w he
    exact (List.cons.inj he).2)

theorem mandelbrotCascadeSubtreeTotal_identDistrib
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : List Bool → Ω → ℝ) (hi : iIndepFun W P)
    (heq : ∀ v w, v ≠ [] → w ≠ [] → IdentDistrib (W v) (W w) P P)
    (root : ℝ) (k : ℕ) (b : Bool) :
    IdentDistrib (mandelbrotCascadeTotalEnergy (mandelbrotCascadeShiftWeights W b) root k)
      (mandelbrotCascadeTotalEnergy W root k) P P := by
  have hvec : IdentDistrib
      (fun ω (v : MandelbrotCascadeNonemptyWord) => W (b::v.val) ω)
      (fun ω (v : MandelbrotCascadeNonemptyWord) => W v.val ω) P P := by
    apply IdentDistrib.pi
    · intro v
      exact heq _ _ (by simp) v.property
    · exact hi.precomp (g := fun v : MandelbrotCascadeNonemptyWord => b::v.val) (by
        intro v w h
        exact Subtype.ext (List.cons.inj h).2)
    · exact hi.precomp Subtype.val_injective
  let F := fun u : MandelbrotCascadeNonemptyWord → ℝ =>
    ∑ a : mandelbrotCascadeLevel k, root/(2:ℝ)^k *
      ∏ j : Fin k, u ⟨mandelbrotCascadePrefix a j,mandelbrotCascadePrefix_ne_nil a j⟩
  have hmF : Measurable F := by dsimp [F]; fun_prop
  exact hvec.comp hmF

abbrev mandelbrotCascadeGeneratedSigma {Ω : Type*} (W : List Bool → Ω → ℝ)
    (S : Set (List Bool)) : MeasurableSpace Ω :=
  ⨆ v : List Bool, ⨆ (_ : v ∈ S), MeasurableSpace.comap (W v) inferInstance

theorem mandelbrotCascadeSubtreeTotal_measurable_generated
    {Ω : Type*} (W : List Bool → Ω → ℝ) (root : ℝ) (k : ℕ) (b : Bool)
    (S : Set (List Bool)) (hS : ∀ v, v ≠ [] → b::v ∈ S) :
    Measurable[mandelbrotCascadeGeneratedSigma W S]
      (mandelbrotCascadeTotalEnergy (mandelbrotCascadeShiftWeights W b) root k) := by
  unfold mandelbrotCascadeTotalEnergy mandelbrotCascadeVertexEnergy mandelbrotCascadeShiftWeights
  apply Finset.measurable_sum
  intro a ha
  apply measurable_const.mul
  apply Finset.measurable_prod
  intro j hj
  exact Measurable.of_comap_le (le_iSup_of_le (b::mandelbrotCascadePrefix a j)
    (le_iSup_of_le (hS _ (mandelbrotCascadePrefix_ne_nil a j)) le_rfl))

theorem mandelbrotCascade_independent_generated_functionals
    {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    (P : Measure Ω) (W : List Bool → Ω → ℝ) (hm : ∀ v, Measurable (W v))
    (hi : iIndepFun W P) (S T : Set (List Bool)) (hd : Disjoint S T)
    (f : Ω → A) (g : Ω → B)
    (hf : Measurable[mandelbrotCascadeGeneratedSigma W S] f)
    (hg : Measurable[mandelbrotCascadeGeneratedSigma W T] g) : IndepFun f g P := by
  have hh := indep_iSup_of_disjoint (fun v => (hm v).comap_le) hi hd
  exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hh hf.comap_le) hg.comap_le

theorem mandelbrotCascadeSubtreeTotal_independent
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : List Bool → Ω → ℝ) (hm : ∀ v, Measurable (W v)) (hi : iIndepFun W P)
    (root : ℝ) (k : ℕ) (b c : Bool) (hbc : b ≠ c) :
    IndepFun (mandelbrotCascadeTotalEnergy (mandelbrotCascadeShiftWeights W b) root k)
      (mandelbrotCascadeTotalEnergy (mandelbrotCascadeShiftWeights W c) root k) P := by
  let S := fun b : Bool => {v : List Bool | ∃ u, u ≠ [] ∧ v=b::u}
  have hd : Disjoint (S b) (S c) := by
    apply disjoint_left.mpr
    rintro v ⟨u,hu,hvu⟩ ⟨w,hw,hvw⟩
    exact hbc (List.cons.inj (hvu.symm.trans hvw)).1
  apply mandelbrotCascade_independent_generated_functionals P W hm hi (S b) (S c) hd
  · exact mandelbrotCascadeSubtreeTotal_measurable_generated W root k b (S b)
      (fun v hv => ⟨v,hv,rfl⟩)
  · exact mandelbrotCascadeSubtreeTotal_measurable_generated W root k c (S c)
      (fun v hv => ⟨v,hv,rfl⟩)

theorem mandelbrotCascadeSubtreeTotals_independent_top_weights
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : List Bool → Ω → ℝ) (hm : ∀ v, Measurable (W v)) (hi : iIndepFun W P)
    (root : ℝ) (k : ℕ) :
    IndepFun (fun ω =>
      (mandelbrotCascadeTotalEnergy (mandelbrotCascadeShiftWeights W false) root k ω,
       mandelbrotCascadeTotalEnergy (mandelbrotCascadeShiftWeights W true) root k ω))
      (fun ω => (W [false] ω,W [true] ω)) P := by
  let D : Set (List Bool) := {v | 2 ≤ v.length}
  let R : Set (List Bool) := {[false],[true]}
  have hd : Disjoint D R := by
    apply disjoint_left.mpr
    intro v hv hr
    rcases hr with hr | hr
    · subst v; simp [D] at hv
    · subst v; simp [D] at hv
  have hS (b : Bool) (v : List Bool) (hv : v ≠ []) : b::v ∈ D := by
    change 2 ≤ (b::v).length
    simp only [List.length_cons]
    cases v with
    | nil => exact (hv rfl).elim
    | cons c cs => simp only [List.length_cons]; omega
  have hA := mandelbrotCascadeSubtreeTotal_measurable_generated W root k false D (hS false)
  have hB := mandelbrotCascadeSubtreeTotal_measurable_generated W root k true D (hS true)
  have hW (b : Bool) : Measurable[mandelbrotCascadeGeneratedSigma W R] (W [b]) := by
    apply Measurable.of_comap_le
    apply le_iSup_of_le [b]
    apply le_iSup_of_le (show [b] ∈ R by cases b <;> simp [R])
    exact le_rfl
  exact mandelbrotCascade_independent_generated_functionals P W hm hi D R hd _ _
    (hA.prodMk hB) ((hW false).prodMk (hW true))

/-- The actual original-space subtree decomposition: the two concrete subtree
energies have the original level law and are jointly independent of the two
first-generation weights. No auxiliary independence/law contract is supplied. -/
theorem mandelbrotCascadeSubtree_source
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : List Bool → Ω → ℝ) (hm : ∀ v, Measurable (W v)) (hi : iIndepFun W P)
    (heq : ∀ v w, v ≠ [] → w ≠ [] → IdentDistrib (W v) (W w) P P)
    (root : ℝ) (k : ℕ) :
    ∃ A B : Ω → ℝ,
      (∀ ω, mandelbrotCascadeTotalEnergy W root (k+1) ω =
        W [false] ω / 2 * A ω + W [true] ω / 2 * B ω) ∧
      IdentDistrib A (mandelbrotCascadeTotalEnergy W root k) P P ∧
      IdentDistrib B (mandelbrotCascadeTotalEnergy W root k) P P ∧
      IndepFun A B P ∧ IndepFun (fun ω => (A ω,B ω))
        (fun ω => (W [false] ω,W [true] ω)) P := by
  refine ⟨mandelbrotCascadeTotalEnergy (mandelbrotCascadeShiftWeights W false) root k,
    mandelbrotCascadeTotalEnergy (mandelbrotCascadeShiftWeights W true) root k,?_,
    mandelbrotCascadeSubtreeTotal_identDistrib P W hi heq root k false,
    mandelbrotCascadeSubtreeTotal_identDistrib P W hi heq root k true,
    mandelbrotCascadeSubtreeTotal_independent P W hm hi root k false true (by decide),
    mandelbrotCascadeSubtreeTotals_independent_top_weights P W hm hi root k⟩
  intro ω
  simpa [Fintype.univ_bool,add_comm] using mandelbrotCascadeTotalEnergy_subtree_identity W root k ω

end ProSto.Martingales
