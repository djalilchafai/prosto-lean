import Mathlib.Analysis.Convex.Approximation
import Mathlib.Analysis.Convex.Continuous

/-! The countable affine envelope asserted in the printed conditional Jensen
proof, ch-conditionnement.tex480–505. Finite convex functions on all of R
supply continuity and a countable supporting family; no envelope premise. -/
open Set
namespace ProSto.Conditioning

 theorem sourceJensen_countable_affine_envelope (φ : ℝ → ℝ)
    (hφ : ConvexOn ℝ Set.univ φ) :
    ∃ a b : ℕ → ℝ, (∀ n x, a n*x+b n ≤ φ x) ∧
      ∀ x, φ x=⨆ n, a n*x+b n := by
  have hc : Continuous φ := continuousOn_univ.mp (hφ.continuousOn isOpen_univ)
  obtain ⟨l,b,hl,hs⟩ := hφ.real_univ_sSup_of_nat_affine_eq hc.lowerSemicontinuous
  have he (n : ℕ) (x : ℝ) : l n x=l n 1*x := by
    calc
      l n x=l n (x • (1 : ℝ)) := by simp
      _ = x • l n 1 := map_smul (l n) x 1
      _ = _ := by simp [smul_eq_mul,mul_comm]
  refine ⟨fun n => l n 1,b,?_,?_⟩
  · intro n x
    have hh := hl n x
    change l n x+b n ≤ φ x at hh
    rw [he n x] at hh
    exact hh
  · intro x
    calc
      φ x=(⨆ n, l n x+b n) := by
        simpa only [iSup_apply,Pi.add_apply,Function.const_apply] using (congrFun hs x).symm
      _ = ⨆ n, l n 1*x+b n := congrArg (fun f : ℕ → ℝ => ⨆ n, f n)
        (funext fun n => congrArg (fun z : ℝ => z+b n) (he n x))

 theorem sourceJensen_countable_affine_set (φ : ℝ → ℝ)
    (hφ : ConvexOn ℝ Set.univ φ) :
    ∃ D : Set (ℝ × ℝ), D.Countable ∧ D.Nonempty ∧
      (∀ p ∈ D, ∀ x, p.1*x+p.2 ≤ φ x) ∧
      ∀ x, φ x=sSup ((fun p : ℝ × ℝ => p.1*x+p.2) '' D) := by
  obtain ⟨a,b,hle,hs⟩ := sourceJensen_countable_affine_envelope φ hφ
  refine ⟨Set.range (fun n => (a n,b n)),Set.countable_range _,⟨(a 0,b 0),⟨0,rfl⟩⟩,?_,?_⟩
  · rintro p ⟨n,rfl⟩ x
    exact hle n x
  · intro x
    have he : ((fun p : ℝ × ℝ => p.1*x+p.2) '' Set.range (fun n => (a n,b n))) =
        Set.range (fun n => a n*x+b n) := by
      ext y
      simp
    rw [he]
    exact hs x

end ProSto.Conditioning
