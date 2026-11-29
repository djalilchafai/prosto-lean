import ProSto.Brownian.SourceBrownianSharpIntervalHolder
import ProSto.Brownian.VectorTimeInversionSourceCoordinates
import ProSto.Brownian.WienerSourceCanonicalBrownian
import ProSto.Brownian.EnglishBrownianNaturalZeroStartCompanion
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Sharp positive Hölder exponents of vector-valued Wiener paths. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

private abbrev euc (d : ℕ) := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm

private theorem euclidean_holder_iff {d : ℕ} (w : SourceWienerPath d) (S : Set ℝ≥0) (r : ℝ≥0) :
    (∃ C : ℝ≥0, HolderOnWith C r (fun t => euc d (w t)) S) ↔
      ∃ C : ℝ≥0, HolderOnWith C r w S := by
  constructor
  · rintro ⟨C,hC⟩
    have h := (euc d).symm.toContinuousLinearMap.lipschitzWith.holderWith.comp_holderOnWith hC
    refine ⟨‖(euc d).symm.toContinuousLinearMap‖₊ * C, ?_⟩
    simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply, NNReal.coe_one, NNReal.rpow_one, one_mul] using h
  · rintro ⟨C,hC⟩
    have h := (euc d).toContinuousLinearMap.lipschitzWith.holderWith.comp_holderOnWith hC
    exact ⟨_, by simpa [Function.comp_def] using h⟩

/-- One event handles every positive exponent and every bounded nontrivial
interval for the genuine Euclidean norm. At d=0 every path is constant. -/
theorem source_vector_wiener_sharp_holder (d : ℕ) :
    ∀ᵐ w ∂sourceWienerMeasure d, ∀ S : Set ℝ≥0, S.OrdConnected → BddAbove S →
      (∃ a ∈ S, ∃ b ∈ S, a < b) → ∀ r : ℝ≥0, 0 < r →
      ((∃ C : ℝ≥0, HolderOnWith C r (fun t => WithLp.toLp 2 (w t)) S) ↔
        d = 0 ∨ r < 1/2) := by
  let hB := sourceWiener_canonical_Brownian d
  have each (i : Fin d) :
      ∀ᵐ w ∂sourceWienerMeasure d, ∀ S : Set ℝ≥0, S.OrdConnected → BddAbove S →
        (∃ a ∈ S, ∃ b ∈ S, a < b) → ∀ r : ℝ≥0, 0 < r →
        ((∃ C : ℝ≥0, HolderOnWith C r (fun t => w t i) S) ↔ r < 1/2) := by
    have h := hB.isEnglishSourceBrownian.zeroStart_coordinate_isBrownianReal hB.zero_ae i
    apply brownian_sharp_holder_every_bounded_interval (sourceWienerMeasure d) (fun t (w : SourceWienerPath d) => w t i)
      (fun t => (measurable_pi_apply i).comp (sourceWienerEvaluation_measurable d t))
      h.hasIndepIncrements _ h.cont
    intro s t hst
    exact (show IsSourceFilteredBrownianFromStart _ _ _ _ from
      ⟨hB.adapted,hB.continuous_ae,hB.increment_law,hB.increment_indep⟩).coordinate_increment_law s t hst i
  filter_upwards [ae_all_iff.mpr each] with w hw
  intro S hS hbounded hne r hr
  rw [show (∃ C : ℝ≥0, HolderOnWith C r (fun t => WithLp.toLp 2 (w t)) S) ↔
    ∃ C : ℝ≥0, HolderOnWith C r w S from euclidean_holder_iff w S r]
  constructor
  · rintro ⟨C,hC⟩
    by_cases hd : d = 0
    · exact Or.inl hd
    let i : Fin d := ⟨0,Nat.pos_of_ne_zero hd⟩
    exact Or.inr ((hw i S hS hbounded hne r hr).mp ⟨C, fun t ht s hs =>
      (edist_le_pi_edist (w t) (w s) i).trans (hC t ht s hs)⟩)
  · intro h
    have hi (i : Fin d) : ∃ C : ℝ≥0, HolderOnWith C r (fun t => w t i) S := by
      apply (hw i S hS hbounded hne r hr).mpr
      exact h.resolve_left (Nat.ne_of_gt (Nat.zero_le i.val |>.trans_lt i.isLt))
    choose C hC using hi
    refine ⟨∑ i, C i, ?_⟩
    intro t ht s hs
    apply edist_pi_le_iff.mpr
    intro i
    exact ((hC i).mono_const (Finset.single_le_sum (fun j _ => (zero_le : 0 ≤ C j))
      (Finset.mem_univ i))) t ht s hs

/-- For each fixed interval and exponent the path event itself is Borel,
so its exact Wiener probability can be stated using ordinary measure. -/
theorem source_vector_wiener_holder_probability (d : ℕ) (S : Set ℝ≥0) (hS : S.OrdConnected)
    (hbounded : BddAbove S) (hne : ∃ a ∈ S, ∃ b ∈ S, a < b) (r : ℝ≥0) (hr : 0 < r) :
    let A := {w : SourceWienerPath d | ∃ C : ℝ≥0, HolderOnWith C r (fun t => WithLp.toLp 2 (w t)) S}
    MeasurableSet A ∧ (sourceWienerMeasure d) A = if d = 0 ∨ r < 1/2 then 1 else 0 := by
  classical
  dsimp only
  let A := fun n : ℕ => {w : SourceWienerPath d | HolderOnWith n r (fun t => euc d (w t)) S}
  have hA (n : ℕ) : IsClosed (A n) := by
    have he : A n = ⋂ t : S, ⋂ s : S,
        {w : SourceWienerPath d | edist (euc d (w t)) (euc d (w s)) ≤
          (n : ℝ≥0∞) * edist t.val s.val ^ (r : ℝ)} := by
      ext w
      simp only [A, mem_ofPred_eq, mem_iInter, HolderOnWith, ENNReal.coe_natCast]
      exact ⟨fun h t s => h t t.property s s.property,
        fun h t ht s hs => h ⟨t, ht⟩ ⟨s, hs⟩⟩
    rw [he]
    exact isClosed_iInter fun t => isClosed_iInter fun s => isClosed_le
      (((euc d).continuous.comp (continuous_eval_const t.val)).edist
        ((euc d).continuous.comp (continuous_eval_const s.val))) continuous_const
  have he : {w : SourceWienerPath d | ∃ C : ℝ≥0, HolderOnWith C r (fun t => WithLp.toLp 2 (w t)) S}
      = ⋃ n : ℕ, A n := by
    ext w
    constructor
    · rintro ⟨C,hC⟩
      obtain ⟨n,hn⟩ := exists_nat_ge C
      exact mem_iUnion.mpr ⟨n,hC.mono_const hn⟩
    · intro h
      obtain ⟨n,hn⟩ := mem_iUnion.mp h
      exact ⟨n,hn⟩
  have hm := he ▸ MeasurableSet.iUnion (fun n => (hA n).measurableSet)
  refine ⟨hm, ?_⟩
  have ha := (source_vector_wiener_sharp_holder d).mono fun w hw => hw S hS hbounded hne r hr
  split_ifs with h
  · exact (mem_ae_iff_prob_eq_one hm).mp (ha.mono fun _ hw => hw.mpr h)
  · have hz : ∀ᵐ w ∂sourceWienerMeasure d, ¬ ∃ C : ℝ≥0,
        HolderOnWith C r (fun t => WithLp.toLp 2 (w t)) S :=
      ha.mono fun _ hw hc => h (hw.mp hc)
    simpa only [not_not] using ae_iff.mp hz

end ProSto.Brownian
