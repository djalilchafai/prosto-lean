import ProSto.Brownian.FilteredStationaryShiftOrderedLaw
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.Data.Finset.Sort

/-! Full deterministic weak Markov path law from original filtered independent
stationary increments. Sorted finite vectors and cumulative-sum reconstruction
supply every cylinder, and product-path uniqueness supplies the whole law. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Brownian

variable {Ω V : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup V]
  [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]

def sourceBrownianDeterministicShift (B : ℝ≥0 → Ω → V) (s : ℝ≥0)
    (ω : Ω) (t : ℝ≥0) : V := B (s+t) ω-B s ω

theorem filtered_stationary_shift_path_law
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (B : ℝ≥0 → Ω → V) (hadapt : ∀ t, Measurable[F t] (B t))
    (ν : ℝ≥0 → Measure V)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (F s) P)
    (hlaw : ∀ s t, s ≤ t → P.map (fun ω => B t ω - B s ω) = ν (t-s))
    (s : ℝ≥0) (A : Set Ω) (hA : MeasurableSet[F s] A) (hpos : P A ≠ 0) :
    (ProbabilityTheory.cond P A).map (sourceBrownianDeterministicShift B s) =
      P.map (sourceBrownianDeterministicShift B 0) := by
  classical
  have hf (r : ℝ≥0) : Measurable (sourceBrownianDeterministicShift B r) :=
    Measurable.of_eval fun t => ((hadapt _).mono (F.le _) le_rfl).sub
      ((hadapt _).mono (F.le _) le_rfl)
  apply IsProjectiveLimit.unique
    (P := fun I : Finset ℝ≥0 => ((ProbabilityTheory.cond P A).map
      (sourceBrownianDeterministicShift B s)).map I.restrict) (fun _ => rfl)
  intro I
  let S := insert (0 : ℝ≥0) I
  have hcard : S.card ≠ 0 := Finset.card_ne_zero.mpr ⟨0, Finset.mem_insert_self _ _⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hcard
  let e : Fin (n+1) ≃o S := S.orderIsoOfFin hn
  let u : Fin (n+1) → ℝ≥0 := fun i => (e i).val
  have hu : Monotone u := fun i j hij => e.monotone hij
  have hu0 : u 0 = 0 := by
    have hh := hu (Fin.zero_le (e.symm ⟨0, Finset.mem_insert_self _ _⟩))
    simpa only [u, e.apply_symm_apply, zero_le, nonpos_iff_eq_zero] using hh
  let R : (Fin (n+1) → V) → I → V := fun v i =>
    v (e.symm ⟨i.val, Finset.mem_insert_of_mem i.prop⟩)
  have hR : Measurable R := Measurable.of_eval fun i => measurable_pi_apply _
  have hsort (r : ℝ≥0) :
      (R ∘ (fun ω i => B (r+u i) ω-B r ω)) =
        I.restrict ∘ sourceBrownianDeterministicShift B r := by
    funext ω i
    change B (r+(e (e.symm ⟨i.val, Finset.mem_insert_of_mem i.prop⟩)).val) ω-B r ω = _
    simp only [e.apply_symm_apply]
    rfl
  have hh := filtered_stationary_shift_ordered_law P F B hadapt ν hind hlaw s A hA hpos u hu hu0
  have hordered (r : ℝ≥0) : Measurable (fun ω i => B (r+u i) ω-B r ω) :=
    Measurable.of_eval fun i => ((hadapt _).mono (F.le _) le_rfl).sub
      ((hadapt _).mono (F.le _) le_rfl)
  have he := congrArg (fun μ : Measure (Fin (n+1) → V) => μ.map R) hh
  rw [Measure.map_map hR (hordered s), Measure.map_map hR (by simpa using hordered 0)] at he
  have hrestrict : Measurable (I.restrict : (ℝ≥0 → V) → (I → V)) :=
    Measurable.of_eval fun i => measurable_pi_apply _
  change (P.map (sourceBrownianDeterministicShift B 0)).map I.restrict =
    ((ProbabilityTheory.cond P A).map (sourceBrownianDeterministicShift B s)).map I.restrict
  rw [Measure.map_map hrestrict (hf 0), Measure.map_map hrestrict (hf s)]
  simpa only [hsort s, show (fun ω i => B (u i) ω-B 0 ω) =
    (fun ω i => B (0+u i) ω-B 0 ω) by simp only [zero_add], hsort 0] using he.symm

end ProSto.Brownian
