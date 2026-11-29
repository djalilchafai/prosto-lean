import ProSto.Conditioning.SourceTrimmedRNConditionalExpectation
import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner

/-! The extensions of the finite Radon–Nikodým construction in
ch-conditionnement.tex, lines 1205–1208. -/
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Conditioning

/-- For a nonnegative input of arbitrary mean, the derivatives for X∧n
increase almost surely. Their measurable supremum represents the original
event integrals and equals the extended conditional expectation almost surely. -/
theorem source_rn_positive_truncation_extension
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ≥0∞) (hX : Measurable[mΩ] X) :
    let T := fun (n : ℕ) ω => min (X ω) (n : ℝ≥0∞)
    let Y := fun n => ((P.withDensity (T n)).trim hB).rnDeriv (P.trim hB)
    let S := fun ω => ⨆ n, Y n ω
    (∀ n, (∫⁻ ω, T n ω ∂P) < ∞) ∧ Measurable[B] S ∧
    (∀ᵐ ω ∂P, Monotone (fun n => Y n ω) ∧ Tendsto (fun n => Y n ω) atTop (𝓝 (S ω))) ∧
    (∀ A : Set Ω, MeasurableSet[B] A → ∫⁻ ω in A, S ω ∂P = ∫⁻ ω in A, X ω ∂P) ∧
    S =ᵐ[P] P⁻[X|B] := by
  intro T Y S
  let _ : MeasurableSpace Ω := mΩ
  have hm (n : ℕ) : Measurable[mΩ] (T n) := hX.min measurable_const
  have hi (n : ℕ) : (∫⁻ ω, T n ω ∂P) < ∞ := by
    calc
      _ ≤ ∫⁻ _ : Ω, (n : ℝ≥0∞) ∂P := lintegral_mono fun ω => min_le_right _ _
      _ < ∞ := by simp
  have hY (n : ℕ) := source_trimmed_rn_derivative_conditional_expectation P B hB
    (T n) (hm n) (hi n)
  have hrep (n : ℕ) : Y n =ᵐ[P] P⁻[T n|B] := (hY n).2.2.2.2.1
  have horder : Monotone T := fun i j hij ω => min_le_min le_rfl (by exact_mod_cast hij)
  have hstep (n : ℕ) : Y n ≤ᵐ[P] Y (n+1) := by
    have hh : P⁻[T n|B] ≤ᵐ[P] P⁻[T (n+1)|B] :=
      condLExp_mono (Eventually.of_forall (horder (Nat.le_succ n)))
    exact (hrep n).le.trans (hh.trans (hrep (n+1)).symm.le)
  have hmono : ∀ᵐ ω ∂P, Monotone (fun n => Y n ω) :=
    (ae_all_iff.mpr hstep).mono fun _ hh => monotone_nat_of_le_succ hh
  have hms : Measurable[B] S := Measurable.iSup fun n => (hY n).1
  have htest (A : Set Ω) (hA : MeasurableSet[B] A) :
      ∫⁻ ω in A, S ω ∂P = ∫⁻ ω in A, X ω ∂P := by
    calc
      _ = ⨆ n, ∫⁻ ω in A, Y n ω ∂P :=
        lintegral_iSup_ae (fun n => (hY n).1.mono hB le_rfl)
          (fun n => ae_restrict_of_ae (hstep n))
      _ = ⨆ n, ∫⁻ ω in A, T n ω ∂P := iSup_congr fun n =>
        (lintegral_congr_ae (ae_restrict_of_ae (hrep n))).trans (setLIntegral_condLExp hB P _ hA)
      _ = ∫⁻ ω in A, ⨆ n, T n ω ∂P := (lintegral_iSup hm horder).symm
      _ = _ := lintegral_congr fun ω => by
        simpa [T, ENNReal.iSup_natCast, min_comm] using
          (iSup_inf_eq (fun n : ℕ => (n : ℝ≥0∞)) (X ω)).symm
  exact ⟨hi,hms,hmono.mono (fun _ hh => ⟨hh,tendsto_atTop_iSup hh⟩),htest,
    ae_eq_condLExp hB P X hms htest⟩

/-- For an integrable signed observable the positive and negative RN derivatives
are finite almost surely. Subtracting their real representatives gives the
conditional expectation of the original observable. -/
theorem source_rn_signed_parts_extension
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ)
    (hX : Measurable[mΩ] X) (hi : Integrable X P) :
    let D := fun (f : Ω → ℝ) => ((P.withDensity (fun ω => ENNReal.ofReal (f ω))).trim hB).rnDeriv
      (P.trim hB)
    (∀ᵐ ω ∂P, D X ω < ∞ ∧ D (-X) ω < ∞) ∧
    (fun ω => (D X ω).toReal - (D (-X) ω).toReal) =ᵐ[P] P[X|B] := by
  intro D
  let _ : MeasurableSpace Ω := mΩ
  have part (f : Ω → ℝ) (hf : Measurable[mΩ] f) (hfi : Integrable f P) :
      (∀ᵐ ω ∂P, D f ω < ∞) ∧
      (fun ω => (D f ω).toReal) =ᵐ[P] P[fun ω => max (f ω) 0|B] := by
    let F := fun ω => ENNReal.ofReal (f ω)
    have hm : Measurable[mΩ] F := ENNReal.measurable_ofReal.comp hf
    have hfin : (∫⁻ ω, F ω ∂P) < ∞ :=
      (lintegral_ofReal_le_lintegral_enorm f).trans_lt (hasFiniteIntegral_iff_enorm.mp hfi.2)
    have h := source_trimmed_rn_derivative_conditional_expectation P B hB F hm hfin
    refine ⟨ae_lt_top (h.1.mono hB le_rfl) h.2.1.ne, ?_⟩
    have hr := h.2.2.2.2.1
    have hc := toReal_condLExp B hm.aemeasurable hfin.ne
    have hpart : (fun ω => (F ω).toReal) = (fun ω => max (f ω) 0) :=
      funext fun _ => ENNReal.toReal_ofReal'
    rw [hpart] at hc
    exact (hr.fun_comp ENNReal.toReal).trans hc
  obtain ⟨hpf,hp⟩ := part X hX hi
  obtain ⟨hnf,hn⟩ := part (-X) hX.neg hi.neg
  have hs := condExp_sub hi.pos_part hi.neg.pos_part B
  have hparts : (fun ω => max (X ω) 0) - (fun ω => max ((-X) ω) 0) = X := by
    funext ω
    change max (X ω) 0 - max (-X ω) 0 = X ω
    by_cases ha : 0 ≤ X ω
    · simp [max_eq_left ha, max_eq_right (neg_nonpos.mpr ha)]
    · have hb := (lt_of_not_ge ha).le
      simp [max_eq_right hb, max_eq_left (neg_nonneg.mpr hb)]
  rw [hparts] at hs
  exact ⟨hpf.and hnf,(hp.sub hn).trans hs.symm⟩

end ProSto.Conditioning
