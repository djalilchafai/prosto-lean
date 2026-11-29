import ProSto.Markov.ReversibilitySourceJointMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The source `revfonc` finite-support approximation and dominated
convergence on π. The actual finite squares exhaust every countable state
space; no finite total mass or uniform boundedness is imposed. -/
open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

def sourceReversibleFiniteSquare [Encodable E] (n : ℕ) : Set (E × E) :=
  {x | Encodable.encode x.1 < n ∧ Encodable.encode x.2 < n}

theorem sourceReversibleFiniteSquare_finite [Encodable E] (n : ℕ) :
    (sourceReversibleFiniteSquare (E := E) n).Finite := by
  have hf : Set.Finite {x : E | Encodable.encode x < n} :=
    (finite_Iio n).preimage Encodable.encode_injective.injOn
  exact hf.prod hf

theorem sourceReversibleFiniteSquare_eventually [Encodable E] (x : E × E) :
    ∀ᶠ n : ℕ in atTop, x ∈ sourceReversibleFiniteSquare n := by
  filter_upwards [eventually_gt_atTop (max (Encodable.encode x.1) (Encodable.encode x.2))] with n hn
  exact ⟨(le_max_left _ _).trans_lt hn, (le_max_right _ _).trans_lt hn⟩

theorem sourceReversible_integral_swap_by_finite_support (π : Measure (E × E))
    (hs : MeasurePreserving Prod.swap π π) (H : E × E → ℂ) (hH : Integrable H π) :
    (∫ z, H (Prod.swap z) ∂π) = ∫ z, H z ∂π := by
  letI := Encodable.ofCountable E
  let Hn : ℕ → E × E → ℂ := fun n => (sourceReversibleFiniteSquare n).indicator H
  have hlim : ∀ z, Tendsto (fun n => Hn n z) atTop (𝓝 (H z)) := by
    intro z
    apply tendsto_const_nhds.congr'
    filter_upwards [sourceReversibleFiniteSquare_eventually z] with n hn
    simp [Hn, hn]
  have ht := tendsto_integral_of_dominated_convergence (fun z => ‖H z‖)
    (fun _ => (measurable_of_countable _).aestronglyMeasurable) hH.norm
    (fun _ => Filter.Eventually.of_forall (fun z => norm_indicator_le_norm_self H z))
    (Filter.Eventually.of_forall hlim)
  have hHs : Integrable (H ∘ Prod.swap) π := hs.integrable_comp_of_integrable hH
  have hts := tendsto_integral_of_dominated_convergence (fun z => ‖H (Prod.swap z)‖)
    (fun _ => (measurable_of_countable _).aestronglyMeasurable) hHs.norm
    (fun n => Filter.Eventually.of_forall
      (fun z => norm_indicator_le_norm_self H (Prod.swap z)))
    (Filter.Eventually.of_forall (fun z => hlim (Prod.swap z)))
  have heq (n : ℕ) : (∫ z, Hn n (Prod.swap z) ∂π) = ∫ z, Hn n z ∂π :=
    hs.integral_comp MeasurableEquiv.prodComm.measurableEmbedding (Hn n)
  have ht' : Tendsto (fun n => ∫ z, Hn n z ∂π) atTop (𝓝 (∫ z, H (Prod.swap z) ∂π)) := by
    convert hts using 1
    funext n
    exact (heq n).symm
  exact tendsto_nhds_unique ht' ht

end ProSto.Markov
