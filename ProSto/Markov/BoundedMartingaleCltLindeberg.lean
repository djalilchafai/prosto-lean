import ProSto.Markov.BoundedMartingaleCltNormalization

/-! The printed finite-state Lindeberg argument: uniformly bounded actual
increments make every conditional tail vanish once the scale is large. -/
open MeasureTheory ProbabilityTheory Classical Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {Ω : Type*} [MeasurableSpace Ω]

theorem boundedMartingaleClt_lindeberg (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ ‹MeasurableSpace Ω›) (M : ℕ → Ω → ℝ)
    (B : ℝ) (hB : ∀ k ω,|M (k+1) ω-M k ω|≤B)
    (v : ℝ) (hv : 0<v) (δ : ℝ) (hδ : 0<δ) :
    TendstoInMeasure P (ProSto.Martingales.martingaleCltOriginalLindeberg P ℱ M
      (boundedMartingaleCltScale v) δ) atTop (0 : Ω → ℝ) := by
  have hs : Tendsto (fun n => δ*boundedMartingaleCltScale v n) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hδ (boundedMartingaleCltScale_tendsto v hv)
  have ht : ∀ᶠ n in atTop,B≤δ*boundedMartingaleCltScale v n := hs.eventually (eventually_ge_atTop B)
  have hz : ∀ᶠ n in atTop,ProSto.Martingales.martingaleCltOriginalLindeberg P ℱ M
      (boundedMartingaleCltScale v) δ n=0 := by
    filter_upwards [ht] with n hn
    have he (k : ℕ) : (fun ω => ProSto.Martingales.martingaleCltTailSquare
        (δ*boundedMartingaleCltScale v n) (M (k+1) ω-M k ω))=(0 : Ω → ℝ) := by
      ext ω
      simp [ProSto.Martingales.martingaleCltTailSquare,not_lt.mpr ((hB k ω).trans hn)]
    ext ω
    unfold ProSto.Martingales.martingaleCltOriginalLindeberg
    simp_rw [he]
    simp
  apply tendstoInMeasure_of_tendsto_ae
  · intro n
    unfold ProSto.Martingales.martingaleCltOriginalLindeberg
    have hm : StronglyMeasurable (fun ω => ∑ k ∈ Finset.range n,
        P[(fun z => ProSto.Martingales.martingaleCltTailSquare (δ*boundedMartingaleCltScale v n)
          (M (k+1) z-M k z)) | ℱ k] ω) := by
      apply Finset.stronglyMeasurable_fun_sum
      intro k _
      exact stronglyMeasurable_condExp.mono (ℱ.le k)
    exact (hm.measurable.div_const _).aestronglyMeasurable
  · filter_upwards [] with ω
    apply tendsto_const_nhds.congr'
    filter_upwards [hz] with n hn
    exact (congrFun hn ω).symm

end ProSto.Markov
