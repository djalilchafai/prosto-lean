import ProSto.Brownian.SourceFrenchBrownianIncrementLaw
import ProSto.Brownian.SourceGridInterpolationBridge
import ProSto.Brownian.SourcePlanarSimulationTranslation

/-! Cumulative sums of iid standard Gaussian vector draws give the complete
unit-time Brownian grid. The piecewise linear interpolants of Brownian observations
approximate each continuous path uniformly on compact intervals. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem source_gaussian_walk_plot_grid {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    {d n : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ} (hB : IsEnglishSourceBrownian d P B)
    (h0 : ∀ᵐ ω ∂P, B 0 ω=0)
    (Z : Fin n → Ω' → Fin d → ℝ) (hZ : ∀ j,HasLaw (Z j) (sourceBrownianGaussian d 1) Q)
    (hi : iIndepFun Z Q) :
    IdentDistrib
      (fun ω (i : Fin n) => ∑ j : Fin (i.val+1), Z (j.castLE i.isLt) ω)
      (fun ω (i : Fin n) => B ((i.val+1 : ℕ) : ℝ≥0) ω) Q P := by
  let u := fun i : Fin (n+1) => (i.val : ℝ≥0)
  have hu : Monotone u := fun i j hij => by
    change (i.val : ℝ≥0) ≤ (j.val : ℝ≥0)
    exact_mod_cast (show i.val ≤ j.val from hij)
  let Δ := fun i : Fin n => fun ω => B (u i.succ) ω-B (u i.castSucc) ω
  have hl (i : Fin n) : HasLaw (Δ i) (sourceBrownianGaussian d 1) P := by
    have hgap : u i.succ-u i.castSucc=1 := by simp [u,Fin.val_succ]
    simpa only [Δ,hgap] using hB.increment_law _ _ (hu (Fin.castSucc_le_succ i))
  have hid := (hi.hasLaw_pi hZ).identDistrib ((hB.hasIndepIncrements n u hu).hasLaw_pi hl)
  let F := fun (z : Fin n → Fin d → ℝ) (i : Fin n) => ∑ j : Fin (i.val+1), z (j.castLE i.isLt)
  have hf : Measurable F := Measurable.of_eval fun i => Finset.measurable_sum _ (fun _ _ => measurable_pi_apply _)
  have h := hid.comp hf
  refine h.trans (IdentDistrib.of_ae_eq h.aemeasurable_snd ?_)
  filter_upwards [h0] with ω hω
  funext i
  change (∑ j : Fin (i.val+1), (B (↑(j.val+1) : ℝ≥0) ω-B (j.val : ℝ≥0) ω)) = _
  rw [Finset.sum_fin_eq_sum_range]
  convert Finset.sum_range_sub (fun k : ℕ => B (k : ℝ≥0) ω) (i.val+1) using 1
  · apply Finset.sum_congr rfl
    intro k hk
    simp [Finset.mem_range.mp hk]
  · simp [hω]

theorem source_finite_coordinate_plot_interpolation
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsEnglishSourceBrownian d P B) :
    ∀ᵐ ω ∂P, ∀ i : Fin d, ∀ T : ℝ≥0,
      let line := fun (a b t : ℝ≥0) =>
        let w := ((t : ℝ)-(a : ℝ))/((b : ℝ)-(a : ℝ))
        (1-w)*B a ω i+w*B b ω i
      (∀ a b : ℝ≥0, a<b → line a b a=B a ω i ∧ line a b b=B b ω i) ∧
      ∀ ε : ℝ, 0<ε → ∃ δ : ℝ, 0<δ ∧ ∀ a b t : ℝ≥0,
        a<b → a≤t → t≤b → b≤T → (b : ℝ)-(a : ℝ)<δ → |line a b t-B t ω i|<ε := by
  apply ae_all_iff.mpr
  intro i
  exact source_brownian_grid_interpolation P (fun t ω => B t ω i)
    (hB.continuous_ae.mono fun _ hc => (continuous_apply i).comp hc)

/-- The ten independent lines of a thousand consecutive cumulative draws in
the Python and Julia listings, in the ideal iid-normal input model. -/
theorem source_gaussian_plot_ten_rows {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ) (hB : IsPreBrownianReal B P) :
    let draws := Measure.pi (fun _ : Fin 1000 => gaussianReal 0 1)
    let grid := P.map (fun ω (i : Fin 1000) => B ((i.val+1 : ℕ) : ℝ≥0) ω)
    HasLaw (fun (z : Fin 10 → Fin 1000 → ℝ) (k : Fin 10) (i : Fin 1000) =>
      ∑ j : Fin (i.val+1), z k (j.castLE i.isLt)) (Measure.pi fun _ : Fin 10 => grid)
      (Measure.pi fun _ : Fin 10 => draws) := by
  intro draws grid
  let f := fun (z : Fin 1000 → ℝ) (i : Fin 1000) => ∑ j : Fin (i.val+1), z (j.castLE i.isLt)
  have hf : Measurable f := Measurable.of_eval fun i => Finset.measurable_sum _ (fun _ _ => measurable_pi_apply _)
  have he := source_gaussian_random_walk_grid P draws B hB 1000 (fun i z => z i)
    (fun i => (measurePreserving_eval (fun _ : Fin 1000 => gaussianReal 0 1) i).hasLaw)
    (iIndepFun_pi fun _ => aemeasurable_id) 1000
  have law : HasLaw f grid draws := by
    refine ⟨hf.aemeasurable,?_⟩
    simpa [grid,f] using he.map_eq
  have row (k : Fin 10) : HasLaw (fun z : Fin 10 → Fin 1000 → ℝ => f (z k)) grid
      (Measure.pi (fun _ : Fin 10 => draws)) := law.fun_comp
        (measurePreserving_eval (fun _ : Fin 10 => draws) k).hasLaw
  exact (iIndepFun_pi (μ := fun _ : Fin 10 => draws) fun _ => hf.aemeasurable).hasLaw_pi row

end ProSto.Brownian
