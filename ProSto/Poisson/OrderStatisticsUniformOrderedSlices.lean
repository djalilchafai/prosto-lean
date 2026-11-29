import ProSto.Poisson.OrderStatisticsUniformCoordinateSplit
import Mathlib.Order.Fin.Tuple

/-! Deterministic strict-order slice identities. These retain empty lower
and upper coordinate blocks, so both extreme adjacent pairs are covered. -/
open Set
noncomputable section
namespace ProSto.Poisson

theorem orderStatisticsUniform_strictMono_append {a b : ℕ}
    (u : Fin a → ℝ) (v : Fin b → ℝ) :
    StrictMono (Fin.append u v) ↔
      StrictMono u ∧ StrictMono v ∧ ∀ i j, u i < v j := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      simpa only [Fin.append_left] using h ((Fin.strictMono_castAdd b) hij)
    · intro i j hij
      simpa only [Fin.append_right] using h ((Fin.strictMono_natAdd a) hij)
    · intro i j
      have hh : Fin.castAdd b i < Fin.natAdd a j := by simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega
      simpa only [Fin.append_left, Fin.append_right] using h hh
  · rintro ⟨hu,hv,hcross⟩ i j hij
    revert hij
    refine Fin.addCases (fun ii => ?_) (fun ii => ?_) i
    · refine Fin.addCases (fun jj => ?_) (fun jj => ?_) j
      · intro h
        simpa only [Fin.append_left] using hu (show ii<jj from h)
      · intro _
        simpa only [Fin.append_left,Fin.append_right] using hcross ii jj
    · refine Fin.addCases (fun jj => ?_) (fun jj => ?_) j
      · intro h
        have hi := ii.isLt
        have hj := jj.isLt
        have hh : a + ii.val < jj.val := h
        omega
      · intro h
        simpa only [Fin.append_right] using hv (show ii<jj by have hh : a+ii.val<a+jj.val := h; omega)

theorem orderStatisticsUniform_cons_interval {b : ℕ} (l r x : ℝ) (v : Fin b → ℝ) :
    Fin.cons x v ∈ orderStatisticsUniformIntervalSimplex (b+1) l r ↔
      l < x ∧ x < r ∧ v ∈ orderStatisticsUniformIntervalSimplex b x r := by
  change (StrictMono (Fin.cons x v) ∧ ∀ (i : Fin (b+1)) (_ : i ∈ Set.univ), l < (Fin.cons x v : Fin (b+1) → ℝ) i ∧ (Fin.cons x v : Fin (b+1) → ℝ) i < r) ↔ _
  rw [Fin.strictMono_cons]
  constructor
  · rintro ⟨⟨hcross,hv⟩,hb⟩
    have hx := hb 0 (Set.mem_univ _)
    refine ⟨hx.1,hx.2,hv,?_⟩
    intro i _
    exact ⟨hcross i,(hb i.succ (Set.mem_univ _)).2⟩
  · rintro ⟨hlx,hxr,hv,hb⟩
    refine ⟨⟨fun j => (hb j (Set.mem_univ _)).1,hv⟩,?_⟩
    intro i _
    refine Fin.cases ⟨hlx,hxr⟩ (fun j => ?_) i
    exact ⟨lt_trans hlx (hb j (Set.mem_univ _)).1,(hb j (Set.mem_univ _)).2⟩


theorem orderStatisticsUniform_adjacent_slice {a b : ℕ} (u : Fin a → ℝ)
    (v : Fin b → ℝ) (x y : ℝ) :
    Fin.append u (Fin.cons x (Fin.cons y v)) ∈
        orderStatisticsUniformIntervalSimplex (a+(b+2)) 0 1 ↔
      0 < x ∧ x < y ∧ y < 1 ∧
        u ∈ orderStatisticsUniformIntervalSimplex a 0 x ∧
        v ∈ orderStatisticsUniformIntervalSimplex b y 1 := by
  let t : Fin (b+2) → ℝ := Fin.cons x (Fin.cons y v)
  constructor
  · rintro ⟨ho,hbox⟩
    obtain ⟨hu,ht,hcross⟩ := (orderStatisticsUniform_strictMono_append u t).mp ho
    have htb : t ∈ orderStatisticsUniformIntervalSimplex (b+2) 0 1 := by
      refine ⟨ht,?_⟩
      intro i _
      simpa only [Fin.append_right] using hbox (Fin.natAdd a i) (Set.mem_univ _)
    obtain ⟨hx,hx1,hrest⟩ := (orderStatisticsUniform_cons_interval 0 1 x (Fin.cons y v)).mp htb
    obtain ⟨hxy,hy1,hv⟩ := (orderStatisticsUniform_cons_interval x 1 y v).mp hrest
    refine ⟨hx,hxy,hy1,⟨hu,?_⟩,hv⟩
    intro i _
    refine ⟨?_,?_⟩
    · simpa only [Fin.append_left] using (hbox (Fin.castAdd (b+2) i) (Set.mem_univ _)).1
    · simpa only [t,Fin.cons_zero] using hcross i 0
  · rintro ⟨hx,hxy,hy1,⟨hu,hub⟩,hv⟩
    have hrest := (orderStatisticsUniform_cons_interval x 1 y v).mpr ⟨hxy,hy1,hv⟩
    have htail := (orderStatisticsUniform_cons_interval 0 1 x (Fin.cons y v)).mpr
      ⟨hx,lt_trans hxy hy1,hrest⟩
    refine ⟨(orderStatisticsUniform_strictMono_append u t).mpr ⟨hu,htail.1,?_⟩,?_⟩
    · intro i j
      have hux := (hub i (Set.mem_univ _)).2
      refine Fin.cases hux (fun k => ?_) j
      have hlow := (hrest.2 k (Set.mem_univ _)).1
      exact lt_trans hux hlow
    · intro i _
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa only [Fin.append_left, Set.mem_Ioo] using
          (show 0 < u j ∧ u j < 1 from ⟨(hub j (Set.mem_univ _)).1,
            lt_trans (hub j (Set.mem_univ _)).2 (lt_trans hxy hy1)⟩)
      · simpa only [Fin.append_right] using htail.2 j (Set.mem_univ _)

end ProSto.Poisson
