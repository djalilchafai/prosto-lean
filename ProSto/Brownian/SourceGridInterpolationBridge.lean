import ProSto.Brownian.SourceGaussianRandomWalkGrid
import ProSto.Brownian.SourceDyadicBridgeMidpoint

/-! Linear plotting between grid observations and exact Gaussian midpoint refinement. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology
noncomputable section
namespace ProSto.Brownian

/-- Simultaneously on each compact time interval the error of linear
interpolation goes to zero uniformly as the mesh tends to zero. The endpoints
themselves are recovered exactly. -/
theorem source_brownian_grid_interpolation {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω)) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      let line := fun (a b t : ℝ≥0) =>
        let weight := ((t : ℝ)-(a : ℝ))/((b : ℝ)-(a : ℝ))
        (1-weight)*B a ω + weight*B b ω
      (∀ a b : ℝ≥0, a < b → line a b a = B a ω ∧ line a b b = B b ω) ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ a b t : ℝ≥0,
        a < b → a ≤ t → t ≤ b → b ≤ T → (b : ℝ)-(a : ℝ) < δ →
        |line a b t-B t ω| < ε := by
  filter_upwards [hc] with ω hω
  intro T
  dsimp only
  constructor
  · intro a b hab
    have h : (b : ℝ)-(a : ℝ) ≠ 0 := (sub_pos.mpr (show (a : ℝ) < b from hab)).ne'
    simp [h]
  · intro ε hε
    have hU := isCompact_Icc.uniformContinuousOn_of_continuous
      (s := Icc (0 : ℝ≥0) T) hω.continuousOn
    obtain ⟨δ,hδ,hD⟩ := Metric.uniformContinuousOn_iff.mp hU ε hε
    refine ⟨δ,hδ,?_⟩
    intro a b t hab hat htb hbT hmesh
    have ha : dist a t < δ := by
      rw [NNReal.dist_eq,abs_of_nonpos (sub_nonpos.mpr (show (a : ℝ) ≤ t from hat))]
      linarith [show (t : ℝ) ≤ b from htb]
    have hb : dist b t < δ := by
      rw [NNReal.dist_eq,abs_of_nonneg (sub_nonneg.mpr (show (t : ℝ) ≤ b from htb))]
      linarith [show (a : ℝ) ≤ t from hat]
    have hA := hD a ⟨zero_le,hab.le.trans hbT⟩ t ⟨zero_le,htb.trans hbT⟩ ha
    have hB := hD b ⟨zero_le,hbT⟩ t ⟨zero_le,htb.trans hbT⟩ hb
    rw [Real.dist_eq] at hA hB
    let weight := ((t : ℝ)-(a : ℝ))/((b : ℝ)-(a : ℝ))
    have hden := sub_pos.mpr (show (a : ℝ) < b from hab)
    have hl : 0 ≤ weight := div_nonneg (sub_nonneg.mpr (show (a : ℝ) ≤ t from hat)) hden.le
    have hu : weight ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right (show (t : ℝ) ≤ b from htb) _)
    change |(1-weight)*B a ω + weight*B b ω - B t ω| < ε
    rw [show (1-weight)*B a ω + weight*B b ω - B t ω =
      (1-weight)*(B a ω-B t ω)+weight*(B b ω-B t ω) by ring]
    apply (abs_add_le _ _).trans_lt
    rw [abs_mul,abs_mul,abs_of_nonneg hl,abs_of_nonneg (sub_nonneg.mpr hu)]
    have h := max_lt hA hB
    calc
      _ ≤ (1-weight) * max |B a ω-B t ω| |B b ω-B t ω| + weight * max |B a ω-B t ω| |B b ω-B t ω| :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hu))
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hl)
      _ = max |B a ω-B t ω| |B b ω-B t ω| := by ring
      _ < ε := h

/-- The conditional midpoint draw is exact jointly with any finite list
of already observed times outside the interval interior. -/
theorem source_brownian_grid_midpoint_refinement {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsPreBrownianReal B P) (a h : ℝ≥0) {n : ℕ}
    (u : Fin n → ℝ≥0) (hu : ∀ i, u i ≤ a ∨ a+h+h ≤ u i) :
    let R := bridgeMidpointInnovation B a h
    (∀ ω, B (a+h) ω = (B a ω+B (a+h+h) ω)/2 + R ω) ∧
      HasLaw R (gaussianReal 0 (h/2)) P ∧ IndepFun R (fun ω i => B (u i) ω) P := by
  obtain ⟨he,hL,hind⟩ := brownian_bridge_midpoint_innovation hB a h
  let T := {v : ℝ≥0 // v ≤ a ∨ a+h+h ≤ v}
  let coordinates := fun (f : T → ℝ) (i : Fin n) => f ⟨u i,hu i⟩
  have hm : Measurable coordinates := Measurable.of_eval (fun i => measurable_pi_apply _)
  exact ⟨he,hL,hind.comp measurable_id hm⟩

/-- Drawing a fresh independent normal with variance h/2 gives the correct
joint law of the midpoint and the entire previously observed exterior path. -/
theorem source_brownian_exact_bridge_draw {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsPreBrownianReal B P) (hm : ∀ t, Measurable (B t)) (a h : ℝ≥0) :
    let T := {v : ℝ≥0 // v ≤ a ∨ a+h+h ≤ v}
    let X := fun ω (t : T) => B t ω
    IdentDistrib (fun ω => (X ω,B (a+h) ω))
      (fun p : Ω × ℝ => (X p.1,(B a p.1+B (a+h+h) p.1)/2+p.2))
      P (P.prod (gaussianReal 0 (h/2))) := by
  let T := {v : ℝ≥0 // v ≤ a ∨ a+h+h ≤ v}
  let X := fun ω (t : T) => B t ω
  let R := bridgeMidpointInnovation B a h
  let μ := gaussianReal 0 (h/2)
  obtain ⟨he,hL,hind⟩ := brownian_bridge_midpoint_innovation hB a h
  have hX : Measurable X := Measurable.of_eval fun i => hm i.val
  have hR : Measurable R := (hm _).sub (((hm _).add (hm _)).const_mul _)
  have hJ := IndepFun.map_prod_eq_prod_map_map hX.aemeasurable hR.aemeasurable hind.symm
  rw [hL.map_eq] at hJ
  have hJ' : IdentDistrib (fun ω => (X ω,R ω)) (Prod.map X (id : ℝ → ℝ)) P (P.prod μ) := by
    refine ⟨(hX.prodMk hR).aemeasurable,(hX.prodMap measurable_id).aemeasurable,?_⟩
    rw [hJ,← Measure.map_prod_map _ _ hX measurable_id,Measure.map_id]
  let i : T := ⟨a,Or.inl le_rfl⟩
  let j : T := ⟨a+h+h,Or.inr le_rfl⟩
  let G := fun p : (T → ℝ) × ℝ => (p.1,(p.1 i+p.1 j)/2+p.2)
  have hG : Measurable G := measurable_fst.prodMk <|
    (((measurable_pi_apply i).comp measurable_fst).add
      ((measurable_pi_apply j).comp measurable_fst)).div_const _ |>.add measurable_snd
  have hpair := hJ'.comp hG
  have hsame : G ∘ (fun ω => (X ω,R ω)) = (fun ω => (X ω,B (a+h) ω)) := by
    funext ω
    exact congrArg (Prod.mk (X ω)) (he ω).symm
  rw [hsame] at hpair
  exact hpair

end ProSto.Brownian
