import ProSto.Martingales.DoobStoppingFullSourceTheorem

/-! Both stopped-increment sums and the original conditional-variation
expectation in the integrable-time proof of Doob's stopping theorem. -/
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Martingales

theorem source_stopped_increment_sums {Ω : Type*} (X : ℕ → Ω → ℝ) (T : Ω → WithTop ℕ) (n : ℕ) (ω : Ω) :
    ∃ q : ℕ, (q : WithTop ℕ) = min (n : WithTop ℕ) (T ω) ∧
      stoppedProcess X T n ω = X 0 ω + ∑ k ∈ Finset.range q, (X (k+1) ω-X k ω) ∧
      stoppedProcess X T n ω = X 0 ω + ∑' k : ℕ,
        (if ((k+1:ℕ) : WithTop ℕ) ≤ min (n : WithTop ℕ) (T ω) then X (k+1) ω-X k ω else 0) := by
  classical
  obtain ⟨q,hq⟩ := WithTop.ne_top_iff_exists.mp
    (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left (n : WithTop ℕ) (T ω)))
  have hv : stoppedProcess X T n ω = X q ω := by
    change X (min (n : WithTop ℕ) (T ω)).untopA ω = _
    rw [←hq]; rfl
  have hs (t : ℕ) : X t ω = X 0 ω + ∑ k ∈ Finset.range t, (X (k+1) ω-X k ω) := by
    induction t with
    | zero => simp
    | succ t ih => rw [Finset.sum_range_succ]; linarith
  refine ⟨q,hq,hv.trans (hs q),?_⟩
  rw [hv,hs q,←hq]
  congr 1
  rw [tsum_eq_sum (s:=Finset.range q) (fun k hk => by
    have hn : ¬k+1≤q := by simpa [Finset.mem_range] using hk
    simp only [Nat.cast_withTop,WithTop.coe_le_coe,hn,ite_false])]
  exact Finset.sum_congr rfl fun k hk => by
    have hy : k+1≤q := Finset.mem_range.mp hk
    simp only [Nat.cast_withTop,WithTop.coe_le_coe,hy,ite_true]

theorem source_stopped_value_le_extended_variation {Ω : Type*} (X : ℕ → Ω → ℝ)
    (T : Ω → WithTop ℕ) (n : ℕ) (ω : Ω) :
    ENNReal.ofReal |stoppedProcess X T n ω| ≤ sourceStoppingVariation X T ω := by
  classical
  obtain ⟨q,hq,he,_⟩ := source_stopped_increment_sums X T n ω
  rw [he]
  let d := fun k : ℕ => X (k+1) ω-X k ω
  have hv : |X 0 ω + ∑ k ∈ Finset.range q, d k| ≤ |X 0 ω| + ∑ k ∈ Finset.range q, |d k| :=
    (abs_add_le _ _).trans (add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _)
  refine (ENNReal.ofReal_le_ofReal hv).trans ?_
  rw [ENNReal.ofReal_add (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
  apply add_le_add_right
  let g := fun k : ℕ => {w | (k : WithTop ℕ) < T w}.indicator (fun w => ENNReal.ofReal |X (k+1) w-X k w|) ω
  change _ ≤ ∑' k, g k
  calc
    _ = ∑ k ∈ Finset.range q, g k := by
      apply Finset.sum_congr rfl
      intro k hk
      have hlt : (k : WithTop ℕ) < T ω := calc
        _ < (q : WithTop ℕ) := WithTop.coe_lt_coe.mpr (Finset.mem_range.mp hk)
        _ = _ := hq
        _ ≤ _ := min_le_right _ _
      simp [d,g,hlt]
    _ ≤ _ := ENNReal.sum_le_tsum _

theorem source_stopping_variation_conditional_series {Ω : Type*} {m : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℕ m) (X : ℕ → Ω → ℝ)
    (hi : ∀ n, Integrable (X n) P) (hm : ∀ n, Measurable (X n))
    (T : Ω → WithTop ℕ) (hT : IsStoppingTime F T) (C : ℝ) (hC : 0 ≤ C)
    (hosc : ∀ n, P[(fun w => |X (n+1) w-X n w|) | F n] ≤ᵐ[P] fun _ => C)
    (ht : (∫⁻ w, sourceStoppingTimeValue T w ∂P) < ⊤) :
    let A := fun k : ℕ => {w | (k : WithTop ℕ) < T w}
    let d := fun k w => |X (k+1) w-X k w|
    let base := ∫⁻ w, ENNReal.ofReal |X 0 w| ∂P
    let mid := base + ∑' k, ENNReal.ofReal (∫ w in A k, P[d k | F k] w ∂P)
    let bound := base + ENNReal.ofReal C * (∫⁻ w, sourceStoppingTimeValue T w ∂P)
    (∫⁻ w, sourceStoppingVariation X T w ∂P) = mid ∧ mid ≤ bound ∧ bound < ⊤ := by
  intro A d base mid bound
  have hA (k : ℕ) : MeasurableSet[F k] (A k) := hT.measurableSet_gt k
  have he : (∫⁻ w, sourceStoppingVariation X T w ∂P) = mid := by
    change (∫⁻ w, ENNReal.ofReal |X 0 w| + ∑' k, (A k).indicator (fun w => ENNReal.ofReal (d k w)) w ∂P) = _
    have hterm (k : ℕ) : AEMeasurable ((A k).indicator (fun w => ENNReal.ofReal (d k w))) P :=
      ((((hm (k+1)).sub (hm k)).abs.ennreal_ofReal).indicator ((F.le k) _ (hA k))).aemeasurable
    rw [lintegral_add_left' (hm 0).abs.ennreal_ofReal.aemeasurable,lintegral_tsum hterm]
    dsimp only [mid,base]
    congr 1
    apply tsum_congr
    intro k
    have hd : Integrable (d k) P := ((hi (k+1)).sub (hi k)).abs
    rw [lintegral_indicator ((F.le k) _ (hA k)),← ofReal_integral_eq_lintegral_ofReal hd.integrableOn
      (Eventually.of_forall (fun w => abs_nonneg _)),setIntegral_condExp (F.le k) hd (hA k)]
  refine ⟨he, he ▸ sourceStoppingVariation_lintegral_bound P F X hi hm T hT C hC hosc, ?_⟩
  exact ENNReal.add_lt_top.mpr ⟨((lintegral_ofReal_ne_top_iff_integrable (hm 0).abs.aestronglyMeasurable
    (Eventually.of_forall (fun w => abs_nonneg _))).mpr (hi 0).abs).lt_top,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top ht⟩

end ProSto.Martingales
