import ProSto.Martingales.SimpleWalkFullSourceTheorem
import ProSto.Martingales.SimpleWalkTwoPointInterpolation

/-! The finite Borel history, the two interpolation displays and their conditional
average on the natural filtration of the realized fair walk. -/
open MeasureTheory ProbabilityTheory Filter
noncomputable section
namespace ProSto.Martingales

theorem source_fair_walk_two_point_proof {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℕ → Ω → ℝ)
    (hz : ∀ k, Measurable (Z k)) (hind : iIndepFun Z P)
    (hl : ∀ k, HasLaw (Z k) simpleWalkSymmetricIncrementLaw P) (M : ℕ → Ω → ℝ)
    (hm : Martingale M
      (Filtration.natural (simpleWalkPath Z) (fun k => (simpleWalkPath_measurable Z hz k).stronglyMeasurable)) P)
    (n : ℕ) :
    let F := simpleWalkIncrementFiltration Z hz
    let past := simpleWalkIncrementHistory Z n
    Filtration.natural (simpleWalkPath Z) (fun k => (simpleWalkPath_measurable Z hz k).stronglyMeasurable) = F ∧
    P[M (n+1) | F n] =ᵐ[P] M n ∧ Indep ((borel ℝ).comap (Z n)) (F n) P ∧
    (∫ ω, Z n ω ∂P) = 0 ∧
    ∃ f : (Fin n → ℝ) × ℝ → ℝ, Measurable[borel ((Fin n → ℝ) × ℝ)] f ∧
      M (n+1) = (fun ω => f (past ω, Z n ω)) ∧
      let U := fun ω => f (past ω, (1:ℝ))
      let L := fun ω => f (past ω, (-1:ℝ))
      let H := fun ω => (U ω-L ω)/2
      StronglyMeasurable[F n] H ∧ ∀ᵐ ω ∂P,
        M (n+1) ω = L ω*((1-Z n ω)/2) + U ω*((1+Z n ω)/2) ∧
        M (n+1) ω = (U ω+L ω)/2 + H ω*Z n ω ∧
        M n ω = (U ω+L ω)/2 ∧ M (n+1) ω-M n ω = H ω*Z n ω := by
  intro F past
  have hF := simpleWalk_naturalFiltration_eq_incrementFiltration Z hz
  rw [hF] at hm
  have hstep := hm.condExp_ae_eq (Nat.le_succ n)
  have hi := simpleWalkIncrement_independent_past P Z hz hind n
  have hsign (k : ℕ) := (simpleWalk_increment_law_properties _ (hl k)).1
  have hmean := (simpleWalk_increment_law_properties _ (hl n)).2
  have hpair : Measurable[(inferInstance : MeasurableSpace ((Fin n → ℝ) × ℝ)).comap
      (fun ω => (past ω,Z n ω))] (M (n+1)) := by
    rw [← simpleWalkIncrementFiltration_succ Z hz n]
    exact (hm.stronglyAdapted (n+1)).measurable
  let f := simpleWalkDoobDynkinFactor past (Z n) (M (n+1)) hpair
  obtain ⟨hf,he,_,_⟩ := simpleWalkDoobDynkinFactor_spec past (Z n) (M (n+1)) hpair
  have hs : ∀ᵐ ω ∂P, ∀ i : Fin n, past ω i = -1 ∨ past ω i = 1 := by
    filter_upwards [ae_all_iff.mpr hsign] with ω h using fun i => h (i : ℕ)
  obtain ⟨hH,hinc⟩ := simpleWalk_ae_one_step_representation P past (Z n) (M (n+1)) (M n)
    (measurable_pi_iff.mpr fun i => hz i.val) hpair hs (hsign n) (hz n) hmean hi hstep (hm.integrable (n+1))
  refine ⟨hF,hstep,hi,hmean,f,hf,he,hH,?_⟩
  filter_upwards [hsign n,hinc] with ω hω hdiff
  have h1 := simple_walk_two_point_decomposition (fun z => f (past ω,z)) (Z n ω) hω
  have h2 := simple_walk_two_point_affine_decomposition (fun z => f (past ω,z)) (Z n ω) hω
  have hfac : M (n+1) ω = f (past ω,Z n ω) := congrFun he ω
  change M (n+1) ω-M n ω = (f (past ω,1)-f (past ω,-1))/2 * Z n ω at hdiff
  exact ⟨hfac.trans h1,hfac.trans h2,by linarith [hfac.trans h2],hdiff⟩

end ProSto.Martingales
