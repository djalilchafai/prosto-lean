import ProSto.Martingales.IIDStrongLawReverseSourceTheorem

/-! The infinite-mean branch of source `ergoret` uses nonnegative iid return
lengths. Derive its strong law by bounded truncation and monotone convergence
from the source's integrable iid strong law; infinite expectations are not
converted to totalized real integrals. -/
open MeasureTheory ProbabilityTheory Classical Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Truncated natural variables have genuine finite real expectations. -/
theorem natTruncation_integrable (X : Ω → ℕ) (hX : Measurable X) (m : ℕ) :
    Integrable (fun ω => ((min (X ω) m : ℕ) : ℝ)) μ := by
  apply (integrable_const (m : ℝ)).mono'
    ((measurable_of_countable (fun n : ℕ => ((min n m : ℕ) : ℝ))).comp hX).aestronglyMeasurable
  exact ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    change ((min (X ω) m : ℕ) : ℝ) ≤ (m : ℝ)
    exact_mod_cast min_le_right (X ω) m

/-- Infinite extended mean forces arbitrarily large bounded-truncation means. -/
theorem natTruncation_integral_unbounded (X : Ω → ℕ) (hX : Measurable X)
    (htop : (∫⁻ ω, (X ω : ℝ≥0∞) ∂μ) = ⊤) (B : ℝ) :
    ∃ m : ℕ, B < ∫ ω, ((min (X ω) m : ℕ) : ℝ) ∂μ := by
  have hMCT : (⨆ m : ℕ, ∫⁻ ω, ((min (X ω) m : ℕ) : ℝ≥0∞) ∂μ) = ⊤ := by
    rw [← lintegral_iSup]
    · have he (ω : Ω) : (⨆ m : ℕ, ((min (X ω) m : ℕ) : ℝ≥0∞)) = X ω := by
        apply le_antisymm
        · exact iSup_le fun m => by exact_mod_cast min_le_left (X ω) m
        · exact le_iSup_of_le (X ω) (by simp)
      simp_rw [he]
      exact htop
    · intro m
      exact (measurable_of_countable (fun n : ℕ => ((min n m : ℕ) : ℝ≥0∞))).comp hX
    · intro m n hmn ω
      change ((min (X ω) m : ℕ) : ℝ≥0∞) ≤ ((min (X ω) n : ℕ) : ℝ≥0∞)
      exact_mod_cast min_le_min_left (X ω) hmn
  have hex : ∃ m : ℕ, ENNReal.ofReal B < ∫⁻ ω, ((min (X ω) m : ℕ) : ℝ≥0∞) ∂μ := by
    apply (lt_iSup_iff).mp
    rw [hMCT]
    exact ENNReal.ofReal_lt_top
  obtain ⟨m, hm⟩ := hex
  refine ⟨m, ?_⟩
  have he := ofReal_integral_eq_lintegral_ofReal (natTruncation_integrable (μ := μ) X hX m)
    (ae_of_all _ (fun ω => Nat.cast_nonneg (min (X ω) m) (α := ℝ)))
  simp only [ENNReal.ofReal_natCast] at he
  rw [← he] at hm
  by_contra hnot
  exact (not_lt_of_ge (ENNReal.ofReal_le_ofReal (le_of_not_gt hnot))) hm

/-- Exact infinite-mean iid strong law required by the recurrent-null return
argument, obtained without assuming integrability of the untruncated lengths. -/
theorem iidNat_infiniteMean_strongLaw
    (X : ℕ → Ω → ℕ) (hX : ∀ k, Measurable (X k)) (hi : iIndepFun X μ)
    (heq : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (htop : (∫⁻ ω, (X 0 ω : ℝ≥0∞) ∂μ) = ⊤) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => (∑ k ∈ Finset.range n, (X k ω : ℝ)) / (n : ℝ)) atTop atTop := by
  let Z (m k : ℕ) (ω : Ω) : ℝ := (min (X k ω) m : ℕ)
  have hl (m : ℕ) : ∀ᵐ ω ∂μ,
      Tendsto (fun n => (∑ k ∈ Finset.range n, Z m k ω) / (n : ℝ)) atTop
        (𝓝 (∫ ω, Z m 0 ω ∂μ)) := by
    exact (ProSto.Martingales.iidStrongLaw_reverse_source (Z m)
      (fun k => (measurable_of_countable (fun n : ℕ => ((min n m : ℕ) : ℝ))).comp (hX k))
      (hi.comp (fun _ n => ((min n m : ℕ) : ℝ)) (fun _ => measurable_of_countable _))
      (fun k => (heq k).comp (measurable_of_countable (fun n : ℕ => ((min n m : ℕ) : ℝ))))
      (natTruncation_integrable (X 0) (hX 0) m)).1
  have hall := ae_all_iff.mpr hl
  filter_upwards [hall] with ω hω
  apply tendsto_atTop.2
  intro B
  obtain ⟨m, hm⟩ := natTruncation_integral_unbounded (X 0) (hX 0) htop B
  have hev := (hω m).eventually (eventually_gt_nhds hm)
  filter_upwards [hev] with n hn
  apply hn.le.trans
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  apply Finset.sum_le_sum
  intro k hk
  change ((min (X k ω) m : ℕ) : ℝ) ≤ (X k ω : ℝ)
  exact_mod_cast min_le_left (X k ω) m

end ProSto.Markov
