import ProSto.Brownian.SourceKolmogorovDyadicConstants

/-! English D22. Omitting level zero can make the proposed bound fail,
even after putting the weight under the finite maximum. -/
open MeasureTheory Filter Set
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Brownian

theorem english_kolmogorov_prefix_omits_initial_edge :
    let a := (2:ℝ)^(1/2:ℝ)
    let X := fun (t : ℝ≥0) (_ : Unit) => a*(t:ℝ)
    (∀ s t : ℝ≥0, Integrable (fun ω => ‖X s ω-X t ω‖^(4:ℝ)) (Measure.dirac ()) ∧
      (∫ ω, ‖X s ω-X t ω‖^(4:ℝ) ∂Measure.dirac ()) ≤ a^4*|(s:ℝ)-t|^(1+(3:ℝ))) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ i, (kolmogorovScaledEdge X (1/2) n i () : ℝ) ≤ 1) ∧
    (1 < kolmogorovEdgeNorm X 0 0 ()) ∧
    (kolmogorovPrefixMaximum X (1/2) () 1 : ℝ) = a := by
  let a := (2:ℝ)^(1/2:ℝ)
  let X := fun (t : ℝ≥0) (_ : Unit) => a*(t:ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  have ha1 : 1 < a := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hedge (n : ℕ) (i : Fin (2^n)) : kolmogorovEdgeNorm X n i () = a/(2:ℝ)^n := by
    change |a*((kolconDyadicTime n (i.val+1):ℝ≥0):ℝ)-a*((kolconDyadicTime n i.val:ℝ≥0):ℝ)|=_
    simp only [kolconDyadicTime,NNReal.coe_div,NNReal.coe_natCast,NNReal.coe_pow,NNReal.coe_ofNat,Nat.cast_add,Nat.cast_one]
    push_cast
    rw [show a*(((i.val:ℝ)+1)/(2:ℝ)^n)-a*((i.val:ℝ)/(2:ℝ)^n)=a/(2:ℝ)^n by ring, abs_of_pos (by positivity)]
  have hscaled (n : ℕ) (i : Fin (2^n)) :
      (kolmogorovScaledEdge X (1/2) n i () : ℝ) = (2:ℝ)^((1-(n:ℝ))/2) := by
    change (2:ℝ)^((1/2:ℝ)*n)*kolmogorovEdgeNorm X n i ()=_
    rw [hedge,← Real.rpow_natCast]
    change (2:ℝ)^((1/2:ℝ)*n)*((2:ℝ)^(1/2:ℝ)/(2:ℝ)^(n:ℝ))=_
    rw [← Real.rpow_sub (by norm_num : (0:ℝ)<2),← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    congr 1
    ring
  have hpos (n : ℕ) (hn : 1 ≤ n) (i) : (kolmogorovScaledEdge X (1/2) n i () : ℝ) ≤ 1 := by
    rw [hscaled]
    apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    have : (1:ℝ)≤n := by exact_mod_cast hn
    linarith
  change _ ∧ _ ∧ _ ∧ (kolmogorovPrefixMaximum X (1/2) () 1:ℝ)=a
  refine ⟨?_,hpos,?_,?_⟩
  · intro s t
    refine ⟨integrable_const _,?_⟩
    change (∫ _ : Unit, ‖a*(s:ℝ)-a*(t:ℝ)‖^(4:ℝ) ∂Measure.dirac ()) ≤ a^4*|(s:ℝ)-t|^(1+(3:ℝ))
    rw [integral_const]; simp only [probReal_univ,one_smul,Real.norm_eq_abs,← mul_sub,abs_mul,abs_of_pos ha]
    norm_num [mul_pow]
  · change 1 < kolmogorovEdgeNorm X 0 0 ()
    rw [hedge,pow_zero,div_one]; exact ha1
  · have hzero (i : Fin (2^0)) : (kolmogorovScaledEdge X (1/2) 0 i () : ℝ) = a := by simpa [a] using hscaled 0 i
    have hone (i : Fin (2^1)) : (kolmogorovScaledEdge X (1/2) 1 i () : ℝ) = 1 := by simpa using hscaled 1 i
    let A : ℝ≥0 := ⟨a,ha.le⟩
    have hz (i : Fin (2^0)) : kolmogorovScaledEdge X (1/2) 0 i () = A := Subtype.ext (hzero i)
    have ho (i : Fin (2^1)) : kolmogorovScaledEdge X (1/2) 1 i () = 1 := Subtype.ext (hone i)
    have ha' : (1:ℝ≥0) ≤ A := ha1.le
    suffices h : kolmogorovPrefixMaximum X (1/2) () 1 = A from congrArg Subtype.val h
    apply le_antisymm
    · apply max_le ha'
      apply Finset.sup_le
      intro n hn
      have hn' := Finset.mem_range.mp hn
      apply Finset.sup_le
      intro i _
      interval_cases n
      · exact (hz i).le
      · exact (ho i).le.trans ha'
    · apply le_trans _ (le_max_right _ _)
      apply le_trans _ (Finset.le_sup (f := fun n => Finset.univ.sup (fun i => kolmogorovScaledEdge X (1/2) n i ()))
        (show 0 ∈ Finset.range (1+1) by decide))
      exact (hz 0).ge.trans (Finset.le_sup (f := fun i => kolmogorovScaledEdge X (1/2) 0 i ()) (Finset.mem_univ 0))
end ProSto.Brownian
