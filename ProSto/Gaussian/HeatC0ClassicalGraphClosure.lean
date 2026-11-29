import ProSto.Gaussian.HeatC0ClosedGenerator
import ProSto.Gaussian.HeatC0ClassicalDensity

/-! The closure of the independently defined classical graph is a closed
linear restriction of the actual generator. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ZeroAtInfty ContDiff
noncomputable section
namespace ProSto.Gaussian

def heatC0SmoothCompactDomain (n : ℕ) : Submodule ℝ (HeatC0Space n) where
  carrier := {f | ContDiff ℝ ∞ (fun x => f x) ∧ HasCompactSupport (fun x => f x)}
  zero_mem' := ⟨contDiff_const,HasCompactSupport.zero⟩
  add_mem' := by
    intro f g hf hg
    exact ⟨hf.1.add hg.1,hf.2.add hg.2⟩
  smul_mem' := by
    intro a f hf
    exact ⟨hf.1.const_smul a,hf.2.smul_left⟩

def heatC0ClassicalGraphSubmodule (n : ℕ) : Submodule ℝ (HeatC0Space n × HeatC0Space n) :=
  heatC0GeneratorGraph n ⊓ (heatC0SmoothCompactDomain n).comap
    (LinearMap.fst ℝ (HeatC0Space n) (HeatC0Space n))

theorem heatC0ClassicalGraphSubmodule_coe (n : ℕ) :
    (heatC0ClassicalGraphSubmodule n : Set _) = heatC0ClassicalCoreGraph n := by
  ext p
  constructor
  · rintro ⟨hg,hcont,hcompact⟩
    refine ⟨hcont,hcompact,fun x => ?_⟩
    have hcore := sourceHeatTestCore_of_smooth hcont hcompact
    have he := heatC0Generator_eq_classical hcore hg
    exact (congrArg (fun f : HeatC0Space n => f x) he).trans
      (heatC0ClassicalHalfLaplacian_apply hcore x)
  · intro hp
    exact ⟨heatC0ClassicalCoreGraph_subset_generatorGraph n hp,hp.1,hp.2.1⟩

def heatC0ClosedClassicalGraph (n : ℕ) : Submodule ℝ (HeatC0Space n × HeatC0Space n) :=
  (heatC0ClassicalGraphSubmodule n).topologicalClosure

theorem heatC0ClosedClassicalGraph_coe (n : ℕ) :
    (heatC0ClosedClassicalGraph n : Set _) = closure (heatC0ClassicalCoreGraph n) := by
  rw [heatC0ClosedClassicalGraph,Submodule.topologicalClosure_coe,heatC0ClassicalGraphSubmodule_coe]

theorem heatC0ClosedClassicalGraph_le_generator (n : ℕ) :
    heatC0ClosedClassicalGraph n ≤ heatC0GeneratorGraph n := by
  intro p hp
  apply heatC0ClassicalCoreGraph_closure_subset n
  rwa [← heatC0ClosedClassicalGraph_coe]

theorem heatC0ClassicalGraph_translate {n : ℕ} {f g : HeatC0Space n}
    (hp : (f,g) ∈ heatC0ClassicalCoreGraph n) (y : HeatGeneratorSpace n) :
    (heatC0Translate y f,heatC0Translate y g) ∈ heatC0ClassicalCoreGraph n := by
  rw [← heatC0ClassicalGraphSubmodule_coe]
  refine ⟨?_,?_,?_⟩
  · exact (heatC0ClassicalCoreGraph_subset_generatorGraph n hp).translate y
  · exact hp.1.comp (contDiff_id.add contDiff_const)
  · exact hp.2.1.comp_homeomorph (Homeomorph.addRight y)

end ProSto.Gaussian
