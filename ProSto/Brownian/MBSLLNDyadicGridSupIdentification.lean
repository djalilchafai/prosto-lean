import ProSto.Brownian.MBSLLNDyadicGridAEAgreement
import ProSto.Brownian.MBSLLNDyadicBlockDensity
import ProSto.Brownian.MBSLLNDyadicGridSupSequence
import ProSto.Brownian.MBSLLNDyadicSupPathControl

/-!
# Identify the increasing dyadic supremum with the rational-time supremum

Source: `ch-brownien.tex:868–879`. On one event, the measurable coordinate
modification agrees with the Brownian path at every grid and rational time.
The original path is continuous there. The floor approximants make the union
of the dyadic grids dense in the block; continuity then identifies the two
suprema. No continuity of the measurable modification is assumed.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
set_option maxHeartbeats 500000

namespace ProSto.Brownian

theorem dyadicRationalBlockSup_ae_eq_iSup_grid
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (n : ℕ) :
    dyadicRationalBlockSup B n =ᵐ[P]
      fun ω => ⨆ m : ℕ,
        dyadicGridBlockSup hB.toIsPreBrownianReal n m ω := by
  filter_upwards [hB.cont,
    brownianMeasurableModification_ae_eq_at_all_dyadic_grid_times hB n,
    brownianMeasurableModification_ae_eq_at_all_rational_block_times hB n]
    with ω hPath hGrid hRat
  let Bm := brownianMeasurableModification hB.toIsPreBrownianReal
  let F : Set.Icc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)) → ℝ≥0∞ := fun x =>
    ENNReal.ofReal ((dyadicBlockRatioPath B n ω x.1) ^ 2)
  let G : ℝ≥0∞ := ⨆ m : ℕ,
    dyadicGridBlockSup hB.toIsPreBrownianReal n m ω
  let g : Set.Icc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)) × ℕ →
      Set.Icc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)) :=
    fun p => dyadicBlockGridApproxPoint n p.1 p.2
  have hFcont : Continuous F := by
    dsimp [F]
    have hratio : Continuous (fun x : Set.Icc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)) =>
        dyadicBlockRatioPath B n ω x.1) :=
      (continuous_dyadicBlockRatioPath B n ω hPath).comp continuous_subtype_val
    exact ENNReal.continuous_ofReal.comp (hratio.pow 2)
  have hGrid_le : ∀ m,
      dyadicGridBlockSup hB.toIsPreBrownianReal n m ω ≤
        dyadicRationalBlockSup B n ω := by
    intro m
    unfold dyadicGridBlockSup
    apply iSup_le
    intro k
    by_cases hk : k ≤ 2 ^ m
    · rw [ite_eq_left hk]
      by_cases hblock : 2 ^ (m - 1) ≤ k
      · have htmem : (2 : ℝ≥0) ^ n ≤ dyadicBlockGridTime n m k ∧
            dyadicBlockGridTime n m k ≤ (2 : ℝ≥0) ^ (n + 1) := by
          constructor
          · by_cases hm : m = 0
            · subst m
              have hkone : k = 1 := by norm_num at hblock hk; omega
              subst k
              have hterm : dyadicBlockGridTime n 0 1 =
                  (2 : ℝ≥0) ^ (n + 1) := by
                simpa using dyadicBlockGridTime_terminal n 0
              rw [hterm]
              rw [pow_succ]
              exact le_mul_of_one_le_right (by positivity) (by norm_num)
            · exact dyadicBlockGridTime_lower_on_block n m k hblock (by omega)
          · exact dyadicBlockGridTime_le_terminal n m k
        have hle := dyadicRationalBlockSup_controls_path
          B n ω hPath (dyadicBlockGridTime n m k) htmem
        have hmod := hGrid m k
        rw [← hmod] at hle
        simpa [dyadicGridBlockValue, hblock, Bm] using hle
      · simp [dyadicGridBlockValue, hblock]
    · rw [ite_eq_right hk]
      exact bot_le
  have hG_le : G ≤ dyadicRationalBlockSup B n ω := by
    dsimp [G]
    exact iSup_le hGrid_le
  have hRange_le : ∀ p : Set.Icc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)) × ℕ,
      F (dyadicBlockGridApproxPoint n p.1 p.2) ≤ G := by
    intro p
    let x := p.1
    let m := p.2
    let u := (x.1 - (2 : ℝ) ^ n) / (2 : ℝ) ^ n
    let k := dyadicBlockFloorIndex u m
    have hklo : 2 ^ m ≤ k := by dsimp [k, dyadicBlockFloorIndex]; omega
    have hkhigh : k ≤ 2 ^ (m + 1) :=
      dyadicBlockFloorIndex_le u m (by
        dsimp [u]
        exact div_nonneg (sub_nonneg.mpr x.2.1) (by positivity)) (by
        dsimp [u]
        have ha : 0 < (2 : ℝ) ^ n := by positivity
        have hpow : (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ n * 2 := by rw [pow_succ]
        have hnum : x.1 - (2 : ℝ) ^ n ≤ (2 : ℝ) ^ n := by
          nlinarith [x.2.2, hpow]
        exact (div_le_one ha).2 hnum)
    have hmod := hGrid (m + 1) k
    have hpoint : (g (x, m)).1 =
        (dyadicBlockGridTime n (m + 1) k : ℝ) := rfl
    have hclip : dyadicBlockClip n
        ((dyadicBlockGridTime n (m + 1) k : ℝ)) =
        dyadicBlockGridTime n (m + 1) k := by
      apply Subtype.ext
      simp only [dyadicBlockClip]
      have htmem := dyadicBlockGridFloorTime_mem n m u (by
        dsimp [u]
        exact div_nonneg (sub_nonneg.mpr x.2.1) (by positivity)) (by
        dsimp [u]
        have ha : 0 < (2 : ℝ) ^ n := by positivity
        have hpow : (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ n * 2 := by rw [pow_succ]
        have hnum : x.1 - (2 : ℝ) ^ n ≤ (2 : ℝ) ^ n := by
          nlinarith [x.2.2, hpow]
        exact (div_le_one ha).2 hnum)
      change min ((2 : ℝ) ^ (n + 1))
          (max ((2 : ℝ) ^ n) (dyadicBlockGridTime n (m + 1) k : ℝ)) =
        (dyadicBlockGridTime n (m + 1) k : ℝ)
      have htl : (2 : ℝ) ^ n ≤ (dyadicBlockGridTime n (m + 1) k : ℝ) := by
        exact_mod_cast htmem.1
      have htu : (dyadicBlockGridTime n (m + 1) k : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
        exact_mod_cast htmem.2
      rw [max_eq_right htl, min_eq_right htu]
    have hvalue : F (g (x, m)) =
        dyadicGridBlockValue hB.toIsPreBrownianReal n (m + 1) k ω := by
      change ENNReal.ofReal ((dyadicBlockRatioPath B n ω (g (x, m)).1) ^ 2) = _
      rw [hpoint]
      dsimp only [dyadicBlockRatioPath]
      rw [hclip]
      rw [← hmod]
      have hblock : 2 ^ ((m + 1) - 1) ≤ k := by
        have hindex : (m + 1) - 1 = m := by omega
        rw [hindex]
        exact hklo
      unfold dyadicGridBlockValue
      rw [ite_eq_left hblock]
    have hvalue_le : dyadicGridBlockValue hB.toIsPreBrownianReal n (m + 1) k ω ≤ G := by
      have hInLevel : dyadicGridBlockValue hB.toIsPreBrownianReal n (m + 1) k ω ≤
          dyadicGridBlockSup hB.toIsPreBrownianReal n (m + 1) ω := by
        unfold dyadicGridBlockSup
        apply le_iSup_of_le k
        simp [hkhigh]
      exact le_trans hInLevel (le_iSup (fun j =>
        dyadicGridBlockSup hB.toIsPreBrownianReal n j ω) (m + 1))
    rw [hvalue]
    exact hvalue_le
  have hDense : DenseRange g := denseRange_dyadicBlockGridApproxPoint n
  have hSupDense :
      (⨆ p : Set.Icc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)) × ℕ,
        F (g p)) =
      ⨆ x : Set.Icc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)), F x := by
    calc
      (⨆ p, F (g p)) = ⨆ y : Set.range g, F y :=
              (iSup_range' F g).symm
      _ = ⨆ x : Set.Icc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)), F x := hDense.ciSup' hFcont
  have hBlock_le_G : (⨆ x : Set.Icc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)), F x) ≤ G := by
    rw [← hSupDense]
    exact iSup_le hRange_le
  have hRat_le_G : dyadicRationalBlockSup B n ω ≤ G := by
    unfold dyadicRationalBlockSup
    apply iSup_le
    intro q
    let t := dyadicRationalBlockTime n q
    let x : Set.Icc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)) :=
      ⟨(t : ℝ), by
        have ht := dyadicRationalBlockTime_mem n q
        exact ⟨by exact_mod_cast ht.1, by exact_mod_cast ht.2⟩⟩
    have hq := hRat q
    have hclip : dyadicBlockClip n (t : ℝ) = t := by
      apply Subtype.ext
      simp only [dyadicBlockClip]
      have ht := dyadicRationalBlockTime_mem n q
      have htl : (2 : ℝ) ^ n ≤ (t : ℝ) := by exact_mod_cast ht.1
      have htu : (t : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by exact_mod_cast ht.2
      change min ((2 : ℝ) ^ (n + 1)) (max ((2 : ℝ) ^ n) (t : ℝ)) = (t : ℝ)
      rw [max_eq_right htl, min_eq_right htu]
    have hval : dyadicRationalRatioSq B n q ω = F x := by
      simp [dyadicRationalRatioSq, F, x, t, dyadicBlockRatioPath, hclip]
    rw [hval]
    exact le_trans (le_iSup F x) hBlock_le_G
  exact le_antisymm hRat_le_G hG_le

end ProSto.Brownian
