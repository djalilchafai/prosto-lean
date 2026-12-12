import ProSto.Brownian.SourceKolmogorovTelescoping
import Mathlib.Topology.UniformSpace.UniformEmbedding

/-! The dense dyadic domain and the continuous extension used in the
Kolmogorov proof, including the general metric-space footnote. -/
open Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace ProSto.Brownian

/-- The finite grid floor points give an actual dense sequence at every time. -/
theorem kolmogorov_dyadics_dense : Dense {s : unitInterval | KolmogorovDyadicPoint s} := by
  intro t
  let a (n : ℕ) : unitInterval := ⟨kolmogorovFloorPoint n t, by
    constructor
    · dsimp [kolmogorovFloorPoint,kolmogorovGridPoint]; positivity
    · apply le_trans _ t.2.2
      exact (div_le_iff₀ (by positivity : (0:ℝ) < 2^n)).mpr
        (Nat.floor_le (mul_nonneg t.2.1 (by positivity)))⟩
  refine mem_closure_iff_seq_limit.mpr ⟨a, fun n => ⟨n,_,kolconFloorIndex_le n t,rfl⟩,?_⟩
  apply tendsto_subtype_rng.mpr
  have ht := tendsto_dyadicFloorApproximation (t:ℝ) t.2.1
  exact ht

/-- Uniform continuity on a dense metric subspace gives a unique continuous
extension to the whole metric index if the target metric is complete. -/
theorem kolmogorov_dense_extension_unique {S E : Type*} [MetricSpace S] [MetricSpace E]
    [CompleteSpace E] {D : Set S} (hD : Dense D) (f : D → E) (hf : UniformContinuous f) :
    UniformContinuous (hD.extend f) ∧
      (∃! g : S → E, Continuous g ∧ ∀ s : D, g s = f s) := by
  have h := hD.uniformContinuous_extend hf
  refine ⟨h, hD.extend f, ⟨h.continuous,hD.extend_of_ind hf⟩, ?_⟩
  intro g hg
  exact hD.denseRange_subtypeVal.equalizer hg.1 h.continuous
    (funext (fun s => (hg.2 s).trans (hD.extend_of_ind hf s).symm))

/-- The unique extension preserves every Hölder bound and its same constant. -/
theorem kolmogorov_holder_dense_extension {S E : Type*} [MetricSpace S] [MetricSpace E]
    [CompleteSpace E] {D : Set S} (hD : Dense D) (f : D → E)
    (C γ : ℝ≥0) (hγ : 0 < γ) (hf : HolderWith C γ f) :
    UniformContinuous f ∧ (∀ s : D, hD.extend f s = f s) ∧
      HolderWith C γ (hD.extend f) ∧
      (∃! g : S → E, Continuous g ∧ ∀ s : D, g s = f s) := by
  have hu := hf.uniformContinuous hγ
  have hc := (hD.uniformContinuous_extend hu).continuous
  refine ⟨hu,hD.extend_of_ind hu,?_,(kolmogorov_dense_extension_unique hD f hu).2⟩
  intro s t
  refine hD.denseRange_subtypeVal.induction_on₂ (p := fun u v => edist (hD.extend f u) (hD.extend f v) ≤ C * edist u v ^ (γ : ℝ)) ?_ ?_ s t
  · apply isClosed_le ((hc.comp continuous_fst).edist (hc.comp continuous_snd))
      ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp (ENNReal.continuous_rpow_const.comp (continuous_fst.edist continuous_snd)))
  · intro x y
    simp only [hD.extend_of_ind hu]
    exact hf x y

/-- On the actual dyadic domain, a Hölder path therefore has a unique
continuous extension to every time, retaining its given Hölder bound. -/
theorem kolmogorov_dyadic_holder_extension {E : Type*} [MetricSpace E] [CompleteSpace E]
    (f : {s : unitInterval // KolmogorovDyadicPoint s} → E)
    (C γ : ℝ≥0) (hγ : 0 < γ) (hf : HolderWith C γ f) :
    let hD := kolmogorov_dyadics_dense
    UniformContinuous f ∧ (∀ s : {s : unitInterval // KolmogorovDyadicPoint s}, hD.extend f s = f s) ∧ HolderWith C γ (hD.extend f) ∧
      ∃! g : unitInterval → E, Continuous g ∧ ∀ s : {s : unitInterval // KolmogorovDyadicPoint s}, g s = f s :=
  kolmogorov_holder_dense_extension kolmogorov_dyadics_dense f C γ hγ hf

end ProSto.Brownian
