import ProSto.Basics.StableLevyM1TimeWarpGraph

/-! The genuine ordered M1 metric is bounded by the genuine J1 metric.
Actual simultaneous graph parametrizations and exact time-warp transport
derive the comparison, hence the continuous J1-to-M1 identity. -/
open Set Filter Function TopologicalSpace
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

def StableLevyM1Parametrization.unwarp {x : StableLevyJ1Path} {σ : StableLevyJ1TimeChange}
    (p : StableLevyM1Parametrization (stableLevyM1TimeWarp x σ)) : StableLevyM1Parametrization x where
  curve := stableLevyM1GraphTimeWarp x σ ∘ p.curve
  continuous := (σ.continuous.comp p.continuous.fst).prodMk p.continuous.snd
  monotone := (stableLevyM1GraphTimeWarp_mono x σ).comp p.monotone
  surjective := (stableLevyM1GraphTimeWarp_surjective x σ).comp p.surjective

theorem stableLevyM1EDist_time_warp_bound (x y : StableLevyJ1Path) (σ : StableLevyJ1TimeChange) (R : ℝ)
    (hTime : ∀ t,dist (σ t) t ≤ R) (hSpace : ∀ t,dist (x.val (σ t)) (y.val t) ≤ R) :
    stableLevyM1EDist x y ≤ ENNReal.ofReal R := by
  let w := stableLevyM1TimeWarp x σ
  obtain ⟨d⟩ := stableLevyM1ApproximationData_nonempty w
  obtain ⟨e⟩ := stableLevyM1ApproximationData_nonempty y
  obtain ⟨u,hu0,hu1,hcoverX,hcoverY⟩ := stableLevyM1_joint_approximation_clock d e
  let p := d.parametrization u hu0 hu1 hcoverX
  let q := e.parametrization u hu0 hu1 hcoverY
  apply (stableLevyM1EDist_le_cost p.unwarp q).trans
  apply iSup_le
  intro t
  change edist (stableLevyM1GraphTimeWarp x σ (stableLevyM1GraphCurve w u t)).val
    (stableLevyM1GraphCurve y u t).val ≤ _
  rw [Prod.edist_eq]
  apply max_le
  · change edist (σ (stableLevyM1GraphClock u t)) (stableLevyM1GraphClock u t) ≤ _
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (hTime _)
  · change edist (stableLevyM1GraphFiberPoint w _ _).val.2 (stableLevyM1GraphFiberPoint y _ _).val.2 ≤ _
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (stableLevyM1GraphFiberPoint_dist_bound w y R hSpace _ _)

theorem stableLevyM1EDist_le_J1Cost (x y : StableLevyJ1Path) (σ : StableLevyJ1TimeChange) :
    stableLevyM1EDist x y ≤ stableLevyJ1Cost x.val y.val σ := by
  by_cases htop : stableLevyJ1Cost x.val y.val σ = ⊤
  · rw [htop]
    exact le_top
  · let R := (stableLevyJ1Cost x.val y.val σ).toReal
    have hTime (t : StableLevyJ1Time) : dist (σ t) t ≤ R := by
      have hh := ENNReal.toReal_mono htop (stableLevyJ1Cost_time_le x.val y.val σ t)
      simpa only [edist_dist,ENNReal.toReal_ofReal dist_nonneg] using hh
    have hSpace (t : StableLevyJ1Time) : dist (x.val (σ t)) (y.val t) ≤ R := by
      have hh := ENNReal.toReal_mono htop (stableLevyJ1Cost_space_le x.val y.val σ t)
      simpa only [edist_dist,ENNReal.toReal_ofReal dist_nonneg] using hh
    exact (stableLevyM1EDist_time_warp_bound x y σ R hTime hSpace).trans_eq (ENNReal.ofReal_toReal htop)

theorem stableLevyM1EDist_le_J1EDist (x y : StableLevyJ1Path) : stableLevyM1EDist x y ≤ edist x y := by
  apply le_iInf
  intro σ
  exact stableLevyM1EDist_le_J1Cost x y σ

theorem stableLevyM1_dist_le_J1dist (x y : StableLevyJ1Path) :
    dist (stableLevyM1PathOfJ1 x) (stableLevyM1PathOfJ1 y) ≤ dist x y := by
  change (stableLevyM1EDist x y).toReal ≤ (edist x y).toReal
  exact ENNReal.toReal_mono (edist_ne_top x y) (stableLevyM1EDist_le_J1EDist x y)

theorem stableLevyM1PathOfJ1_lipschitz : LipschitzWith 1 stableLevyM1PathOfJ1 := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [NNReal.coe_one,one_mul] using stableLevyM1_dist_le_J1dist x y

theorem stableLevyM1PathOfJ1_continuous : Continuous stableLevyM1PathOfJ1 := stableLevyM1PathOfJ1_lipschitz.continuous

instance stableLevyM1Path_separableSpace : SeparableSpace StableLevyM1Path :=
  (show Surjective stableLevyM1PathOfJ1 from fun x => ⟨x.path,rfl⟩).denseRange.separableSpace stableLevyM1PathOfJ1_continuous

end ProSto.Basics
