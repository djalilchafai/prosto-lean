import ProSto.Brownian.BmdmFullSourceTheorem

/-! Original-space conditional expectation identities and intermediate polynomial
expansions in the coordinate martingale proof. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
namespace ProSto.Brownian
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}

theorem brownian_coordinate_increment_conditional_display
    (hB : IsSourceFilteredBrownianFromStart d P F B) (s t : ℝ≥0) (hst : s ≤ t) (j : Fin d) :
    let D := fun ω => B t ω j-B s ω j
    (∫ ω,D ω ∂P)=0 ∧ P[D | F s] =ᵐ[P] (fun _ => ∫ ω,D ω ∂P) ∧
      (Integrable (fun ω => B 0 ω j) P → P[(fun ω => B t ω j) | F s] =ᵐ[P]
        P[(fun ω => D ω+B s ω j) | F s] ∧ P[(fun ω => D ω+B s ω j) | F s] =ᵐ[P] fun ω => B s ω j) := by
  let D := fun ω => B t ω-B s ω
  have hm := ((hB.adapted t).mono (F.le t) le_rfl).sub ((hB.adapted s).mono (F.le s) le_rfl)
  have hj := ((measurable_pi_apply j).comp (comap_measurable D)).stronglyMeasurable
  refine ⟨(hB.coordinate_increment_law s t hst j).integral_eq.trans integral_id_gaussianReal,
    condExp_indep_eq hm.comap_le (F.le s) hj (hB.increment_indep_le s t hst),?_⟩
  intro h0
  simpa only [sub_add_cancel] using And.intro
    (Filter.EventuallyEq.rfl : P[(fun ω => B t ω j) | F s] =ᵐ[P] _) (hB.coordinate_conditional_mean j h0 s t hst)

theorem brownian_coordinate_product_conditional_display
    (hB : IsSourceFilteredBrownianFromStart d P F B) (s t : ℝ≥0) (hst : s ≤ t) (j k : Fin d)
    (hj : MemLp (fun ω => B 0 ω j) 2 P) (hk : MemLp (fun ω => B 0 ω k) 2 P) :
    let D := fun i ω => B t ω i-B s ω i
    let e : ℝ := if j=k then 1 else 0
    let Z := fun r ω => B r ω j*B r ω k-(r:ℝ)*e
    let L := fun ω => D j ω*D k ω + B t ω j*B s ω k + B s ω j*B t ω k - B s ω j*B s ω k - (t:ℝ)*e
    (P[(fun ω => D j ω*D k ω) | F s] =ᵐ[P] (fun _ => ∫ ω,D j ω*D k ω ∂P)) ∧
      (∫ ω,D j ω*D k ω ∂P) = ((t:ℝ)-s)*e ∧
      (P[Z t | F s] =ᵐ[P] P[L | F s]) ∧
      (P[L | F s] =ᵐ[P] Z s) ∧ P[Z s | F s] = Z s := by
  let Z := fun (r : ℝ≥0) ω => B r ω j*B r ω k-(r:ℝ)*(if j=k then 1 else 0)
  let L := fun ω => (B t ω j - B s ω j)*(B t ω k-B s ω k) + B t ω j*B s ω k +
    B s ω j*B t ω k - B s ω j*B s ω k - (t:ℝ)*(if j=k then 1 else 0)
  have he : L = Z t := by funext ω; dsimp [L,Z]; ring
  have hM := hB.compensated_product_martingale j k hj hk
  have hx := hB.increment_product_mean s t hst j k
  refine ⟨hx.symm ▸ hB.increment_product_conditional s t hst j k,hx,?_,?_,?_⟩
  · change P[Z t | F s] =ᵐ[P] P[L | F s]; rw [he]
  · change P[L | F s] =ᵐ[P] Z s; rw [he]; exact hM.2 s t hst
  · exact condExp_of_stronglyMeasurable (F.le s) (hM.1 s) (hM.integrable s)

theorem brownian_coordinate_square_conditional_display
    (hB : IsSourceFilteredBrownianFromStart d P F B) (s t : ℝ≥0) (hst : s ≤ t) (j : Fin d)
    (hj : MemLp (fun ω => B 0 ω j) 2 P) :
    let X := fun r ω => B r ω j
    let D := fun ω => X t ω-X s ω
    let E := fun ω => D ω^2+2*X s ω*X t ω-(X s ω)^2
    let m := ∫ ω,D ω^2 ∂P
    m = (t:ℝ)-s ∧
      (P[(fun ω => (X t ω)^2-(t:ℝ)) | F s] =ᵐ[P] (fun ω => P[E | F s] ω-(t:ℝ))) ∧
      ((fun ω => P[E | F s] ω-(t:ℝ)) =ᵐ[P] (fun ω => m+2*(X s ω)^2-(X s ω)^2-(t:ℝ))) ∧
      (∀ ω, m+2*(X s ω)^2-(X s ω)^2-(t:ℝ) = ((t:ℝ)-s)+(X s ω)^2-(t:ℝ)) ∧
      (∀ ω, ((t:ℝ)-s)+(X s ω)^2-(t:ℝ) = (X s ω)^2-(s:ℝ)) := by
  let X := fun r ω => B r ω j
  have hE : (fun ω => (X t ω-X s ω)^2+2*X s ω*X t ω-(X s ω)^2) = (fun ω => (X t ω)^2) := by
    funext ω;ring
  have hm : (∫ ω, (X t ω-X s ω)^2 ∂P) = (t:ℝ)-s := by
    simpa only [X,pow_two,ite_true,mul_one] using hB.increment_product_mean s t hst j j
  have hmodel := (hB.compensated_product_martingale j j hj hj).2 s t hst
  have hz : P[(fun ω => (X t ω)^2-(t:ℝ)) | F s] =ᵐ[P] (fun ω => (X s ω)^2-(s:ℝ)) := by
    simpa only [X,pow_two,ite_true,mul_one] using hmodel
  have same : ((fun ω => (X t ω)^2) - fun _ : Ω => (t:ℝ)) = (fun ω => (X t ω)^2-(t:ℝ)) := rfl
  have he' := condExp_sub (hB.coordinate_memLp_of_initial j hj t).integrable_sq
    (integrable_const (μ := P) (t:ℝ)) (F s)
  have hconst := condExp_const (μ := P) (F.le s) (t:ℝ)
  change _ ∧ (P[(fun ω => (X t ω)^2-(t:ℝ)) | F s] =ᵐ[P] _) ∧ _ ∧ _ ∧ _
  dsimp only
  change _ ∧ (P[(fun ω => (X t ω)^2-(t:ℝ)) | F s] =ᵐ[P] (fun ω => P[(fun ω => (X t ω-X s ω)^2+2*X s ω*X t ω-(X s ω)^2) | F s] ω-(t:ℝ))) ∧ _ ∧ _ ∧ _
  rw [hE]
  refine ⟨hm,?_,?_,?_,?_⟩
  · filter_upwards [he'] with ω hh
    change P[(fun ω => (X t ω)^2) - fun _ : Ω => (t:ℝ) | F s] ω =
      P[(fun ω => (X t ω)^2) | F s] ω-P[fun _ : Ω => (t:ℝ) | F s] ω at hh
    rw [same,hconst] at hh
    exact hh
  · filter_upwards [he',hz] with ω hh hzω
    change P[(fun ω => (X t ω)^2) - fun _ => (t:ℝ) | F s] ω =
      P[(fun ω => (X t ω)^2) | F s] ω-P[fun _ : Ω => (t:ℝ) | F s] ω at hh
    rw [same,hconst] at hh
    rw [← hh,hzω]
    change (X s ω)^2-(s:ℝ) = (∫ ω,(X t ω-X s ω)^2 ∂P)+2*(X s ω)^2-(X s ω)^2-(t:ℝ)
    rw [hm];ring
  · intro ω; rw [hm];ring
  · intro ω;ring

end ProSto.Brownian
