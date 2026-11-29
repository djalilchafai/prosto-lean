import ProSto.Basics.StableLevyJ1SupportedClockComparison

/-! A real metric version of the supported-clock comparison. Active
marks need no size bound; the number of active jumps, their time errors,
and the common deterministic drift give the explicit bound. -/
open Set Filter
open scoped Topology ENNReal BigOperators
noncomputable section
namespace ProSto.Basics

theorem stableLevyJ1_supported_clock_distance (k : ℕ) (u v z : Fin k → ℝ)
    (A : Finset (Fin k)) (hz : ∀ i,i ∉ A → z i = 0) (hu : StrictMono u) (hv : StrictMono v)
    (hui : ∀ i,i ∈ A → 0 < u i ∧ u i < 1) (hvi : ∀ i,i ∈ A → 0 < v i ∧ v i < 1)
    (δ : ℝ) (hδ : 0 ≤ δ) (hclose : ∀ i,i ∈ A → |u i-v i| ≤ δ) (c : ℝ) :
    dist (stableLevyJ1AddLinearDrift c (stableLevyJ1RealFiniteJumpPath v z))
      (stableLevyJ1AddLinearDrift c (stableLevyJ1RealFiniteJumpPath u z)) ≤
        (1+|c|)*(3 : ℝ)^A.card*(A.card : ℝ)*δ := by
  classical
  let O := A.orderIsoOfFin rfl
  let U := fun j : Fin A.card => stableLevyJ1ClippedTime (u (O j).val)
  let V := fun j : Fin A.card => stableLevyJ1ClippedTime (v (O j).val)
  have hvalU (j : Fin A.card) : (U j).val = u (O j).val :=
    congrArg Subtype.val (Set.projIcc_of_mem (by norm_num) ⟨(hui _ (O j).property).1.le,(hui _ (O j).property).2.le⟩)
  have hvalV (j : Fin A.card) : (V j).val = v (O j).val :=
    congrArg Subtype.val (Set.projIcc_of_mem (by norm_num) ⟨(hvi _ (O j).property).1.le,(hvi _ (O j).property).2.le⟩)
  have hpoint (j : Fin A.card) : edist (U j) (V j) ≤ ENNReal.ofReal δ := by
    rw [Subtype.edist_eq,edist_dist,Real.dist_eq]
    rw [hvalU,hvalV]
    exact ENNReal.ofReal_le_ofReal (hclose _ (O j).property)
  have hsum : (∑ j : Fin A.card,edist (U j) (V j)) ≤ ENNReal.ofReal ((A.card : ℝ)*δ) := by
    calc
      _ ≤ ∑ _j : Fin A.card,ENNReal.ofReal δ := Finset.sum_le_sum (fun j _ => hpoint j)
      _ = (A.card : ℝ≥0∞)*ENNReal.ofReal δ := by simp
      _ = _ := by rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  let B := (3 : ℝ≥0∞)^A.card*∑ j : Fin A.card,edist (U j) (V j)
  let D := (3 : ℝ)^A.card*(A.card : ℝ)*δ
  have hB : B ≤ ENNReal.ofReal D := by
    calc
      _ ≤ (3 : ℝ≥0∞)^A.card*ENNReal.ofReal ((A.card : ℝ)*δ) := by
        dsimp only [B]
        gcongr
      _ = _ := by
        dsimp only [D]
        rw [mul_assoc,ENNReal.ofReal_mul (pow_nonneg (by norm_num) _),ENNReal.ofReal_pow (by norm_num)]
        norm_num
  have hh := stableLevyJ1_supported_clock_comparison k u v z A hz hu hv hui hvi c
  change edist _ _ ≤ B+ENNReal.ofReal |c| * B at hh
  have hD : 0 ≤ D := by dsimp only [D];positivity
  have hb : B+ENNReal.ofReal |c| * B ≤ ENNReal.ofReal ((1+|c|)*D) := by
    calc
      _ ≤ ENNReal.ofReal D+ENNReal.ofReal |c| * ENNReal.ofReal D := by
        dsimp only [B]
        gcongr
      _ = _ := by
        rw [← ENNReal.ofReal_mul (abs_nonneg c),← ENNReal.ofReal_add hD (mul_nonneg (abs_nonneg _) hD)]
        congr 1
        ring
  have hend := hh.trans hb
  rw [edist_dist] at hend
  have hr := (ENNReal.ofReal_le_ofReal_iff (show 0 ≤ (1+|c|)*D by positivity)).mp hend
  simpa only [D,mul_assoc] using hr

end ProSto.Basics
