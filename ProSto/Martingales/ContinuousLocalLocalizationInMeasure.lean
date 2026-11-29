import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Convergence in measure transfers from actual localized arrays which
agree on events exhausting probability one. This generic internal lemma
has explicit localization data; the continuous-local source construction
derives those data from the actual escaping stopping sequence. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace ProSto.Martingales
noncomputable section

 theorem continuousLocal_tendstoInMeasure_of_localized {Ω ι E : Type*}
    [MeasurableSpace Ω] [EDist E] (P : Measure Ω) {l : Filter ι}
    (f : ι → Ω → E) (g : Ω → E) (fn : ℕ → ι → Ω → E) (gn : ℕ → Ω → E)
    (A : ℕ → Set Ω) (hA : Tendsto (fun n => P (A n)ᶜ) atTop (𝓝 0))
    (hf : ∀ n, TendstoInMeasure P (fn n) l (gn n))
    (heF : ∀ n i, ∀ᵐ ω ∂P, ω ∈ A n → f i ω=fn n i ω)
    (heG : ∀ n, ∀ᵐ ω ∂P, ω ∈ A n → g ω=gn n ω) :
    TendstoInMeasure P f l g := by
  intro ε hε
  apply ENNReal.tendsto_nhds_zero.mpr
  intro η hη
  have hhalf : (0 : ℝ≥0∞)<η/2 := ENNReal.div_pos hη.ne' (by norm_num)
  obtain ⟨n,hn⟩ := (ENNReal.tendsto_nhds_zero.mp hA (η/2) hhalf).exists
  filter_upwards [ENNReal.tendsto_nhds_zero.mp (hf n ε hε) (η/2) hhalf] with i hi
  have hsub : {ω | ε ≤ edist (f i ω) (g ω)} ≤ᵐ[P]
      (A n)ᶜ ∪ {ω | ε ≤ edist (fn n i ω) (gn n ω)} := by
    filter_upwards [heF n i,heG n] with ω hF hG
    intro hω
    by_cases ha : ω ∈ A n
    · right
      change ε ≤ edist (fn n i ω) (gn n ω)
      rw [← hF ha,← hG ha]
      exact hω
    · exact Or.inl ha
  calc
    P {ω | ε ≤ edist (f i ω) (g ω)} ≤
        P ((A n)ᶜ ∪ {ω | ε ≤ edist (fn n i ω) (gn n ω)}) := measure_mono_ae hsub
    _ ≤ P (A n)ᶜ+P {ω | ε ≤ edist (fn n i ω) (gn n ω)} := measure_union_le _ _
    _ ≤ η/2+η/2 := add_le_add hn hi
    _ = η := ENNReal.add_halves η

end
end ProSto.Martingales
