import ProSto.Basics.StableLevyLocalJ1CadlagDiscontinuities
import ProSto.Basics.StableLevyJ1RealFiniteJumpPaths
import ProSto.Basics.StableLevyJ1FiniteHorizonPaths

/-! Actual half-line cadlag paths have countably many discontinuities
and are Borel measurable. Compact scaling and a continuous unit clamp
transfer the derived compact result; no completed filtration or random
path version is assumed. -/
open MeasureTheory Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

def stableLevyLocalJ1UnitClamp (H : ℝ≥0) (t : ℝ≥0) : StableLevyJ1Time :=
  stableLevyJ1ClippedTime ((t : ℝ)/(H : ℝ))

theorem stableLevyLocalJ1UnitClamp_continuous (H : ℝ≥0) : Continuous (stableLevyLocalJ1UnitClamp H) :=
  stableLevyJ1ClippedTime_continuous.comp (by fun_prop : Continuous (fun t : ℝ≥0 => (t : ℝ)/(H : ℝ)))

theorem stableLevyLocalJ1UnitClamp_scaled_eq (H : ℝ≥0) (hH : 0 < H) (t : ℝ≥0) (ht : t ≤ H) :
    stableLevyJ1ScaledTime H (stableLevyLocalJ1UnitClamp H t) = t := by
  have hdiv : (t : ℝ)/(H : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity,(div_le_one (show (0 : ℝ) < H from hH)).mpr ht⟩
  have he := congrArg Subtype.val (Set.projIcc_of_mem (by norm_num) hdiv)
  apply NNReal.eq
  change (H : ℝ)*(stableLevyLocalJ1UnitClamp H t).val = (t : ℝ)
  rw [show (stableLevyLocalJ1UnitClamp H t).val = (t : ℝ)/(H : ℝ) from he]
  exact mul_div_cancel₀ _ (ne_of_gt (show (0 : ℝ) < H from hH))

theorem stableLevy_cadlag_half_line_countable_discontinuities (f : ℝ≥0 → ℝ) (hf : IsCadlag f) :
    {t | ¬ContinuousAt f t}.Countable := by
  let H := fun m : ℕ => ((m : ℝ≥0)+1)
  have hH (m : ℕ) : 0 < H m := by dsimp only [H];positivity
  let g := fun m : ℕ => f ∘ stableLevyJ1ScaledTime (H m)
  let B := fun m : ℕ => {u : StableLevyJ1Time | ¬ContinuousAt (g m) u}
  have hB (m : ℕ) : (B m).Countable :=
    stableLevy_cadlag_unit_countable_discontinuities _ (stableLevy_isCadlag_scaled_time hf (H m))
  let C : Set ℝ≥0 := ⋃ m : ℕ,stableLevyJ1ScaledTime (H m) '' B m
  have hC : C.Countable := Set.countable_iUnion (fun m => (hB m).image _)
  apply hC.mono
  intro t ht
  by_contra hnot
  obtain ⟨m,hm⟩ := exists_nat_gt (t : ℝ)
  have htH : t < H m := by
    change (t : ℝ) < (H m : ℝ)
    dsimp only [H]
    push_cast
    linarith
  let u := stableLevyLocalJ1UnitClamp (H m) t
  have heq : stableLevyJ1ScaledTime (H m) u = t :=
    stableLevyLocalJ1UnitClamp_scaled_eq (H m) (hH m) t htH.le
  have hg : ContinuousAt (g m) u := by
    by_contra hh
    exact hnot (Set.mem_iUnion.mpr ⟨m,u,hh,heq⟩)
  have hcomp : ContinuousAt (fun x => f (stableLevyJ1ScaledTime (H m) (stableLevyLocalJ1UnitClamp (H m) x))) t := by
    change ContinuousAt (g m ∘ stableLevyLocalJ1UnitClamp (H m)) t
    exact hg.comp (stableLevyLocalJ1UnitClamp_continuous (H m)).continuousAt
  apply ht
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [eventually_lt_nhds htH] with x hx
  rw [stableLevyLocalJ1UnitClamp_scaled_eq (H m) (hH m) x hx.le]

theorem stableLevy_cadlag_half_line_measurable (f : ℝ≥0 → ℝ) (hf : IsCadlag f) : Measurable f :=
  measurable_of_countable_not_continuousAt (stableLevy_cadlag_half_line_countable_discontinuities f hf)

end ProSto.Basics
