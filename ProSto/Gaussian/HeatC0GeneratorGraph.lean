import ProSto.Gaussian.HeatC0StrongContinuity

/-! The genuine infinitesimal generator is defined by convergence in C₀'s
supremum norm. This defines its full domain, rather than postulating a
bounded operator or replacing the domain by the classical test core. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ZeroAtInfty ContDiff
noncomputable section
namespace ProSto.Gaussian

def HeatC0GeneratorHasValue {n : ℕ} (f g : HeatC0Space n) : Prop :=
  Tendsto (fun t : ℝ≥0 => (t:ℝ)⁻¹ • (heatC0Operator n t f-f)) (𝓝[>] 0) (𝓝 g)

theorem heatC0Generator_value_unique {n : ℕ} {f g h : HeatC0Space n}
    (hg : HeatC0GeneratorHasValue f g) (hh : HeatC0GeneratorHasValue f h) : g = h :=
  tendsto_nhds_unique hg hh

theorem HeatC0GeneratorHasValue.add {n : ℕ} {f g f' g' : HeatC0Space n}
    (hf : HeatC0GeneratorHasValue f f') (hg : HeatC0GeneratorHasValue g g') :
    HeatC0GeneratorHasValue (f+g) (f'+g') := by
  unfold HeatC0GeneratorHasValue at *
  convert hf.add hg using 1
  funext t
  rw [map_add]
  module

theorem HeatC0GeneratorHasValue.smul {n : ℕ} {f g : HeatC0Space n}
    (hf : HeatC0GeneratorHasValue f g) (a : ℝ) : HeatC0GeneratorHasValue (a • f) (a • g) := by
  unfold HeatC0GeneratorHasValue at *
  convert hf.const_smul a using 1
  funext t
  rw [map_smul]
  module

def heatC0GeneratorGraph (n : ℕ) : Submodule ℝ (HeatC0Space n × HeatC0Space n) where
  carrier := {p | HeatC0GeneratorHasValue p.1 p.2}
  zero_mem' := by
    change HeatC0GeneratorHasValue 0 0
    unfold HeatC0GeneratorHasValue
    simpa only [map_zero,sub_zero,smul_zero] using (tendsto_const_nhds (x := (0 : HeatC0Space n)))
  add_mem' := by
    intro p q hp hq
    exact HeatC0GeneratorHasValue.add hp hq
  smul_mem' := by
    intro a p hp
    exact HeatC0GeneratorHasValue.smul hp a

def heatC0GeneratorDomain (n : ℕ) : Submodule ℝ (HeatC0Space n) :=
  (heatC0GeneratorGraph n).map (LinearMap.fst ℝ (HeatC0Space n) (HeatC0Space n))

theorem heatC0Generator_mem_domain {n : ℕ} (f : HeatC0Space n) :
    f ∈ heatC0GeneratorDomain n ↔ ∃ g, HeatC0GeneratorHasValue f g := by
  constructor
  · rintro ⟨⟨h,g⟩,hh,rfl⟩
    exact ⟨g,hh⟩
  · rintro ⟨g,hg⟩
    exact ⟨(f,g),hg,rfl⟩

/-- The actual generator on its full difference-quotient domain. Continuity
with respect to the ambient C₀ norm is deliberately not asserted. -/
def heatC0Generator (n : ℕ) : heatC0GeneratorDomain n →ₗ[ℝ] HeatC0Space n where
  toFun f := (heatC0Generator_mem_domain f.1).mp f.2 |>.choose
  map_add' := by
    intro f g
    apply heatC0Generator_value_unique
    · exact ((heatC0Generator_mem_domain (f+g).1).mp (f+g).2).choose_spec
    · exact HeatC0GeneratorHasValue.add
        ((heatC0Generator_mem_domain f.1).mp f.2).choose_spec
        ((heatC0Generator_mem_domain g.1).mp g.2).choose_spec
  map_smul' := by
    intro a f
    apply heatC0Generator_value_unique
    · exact ((heatC0Generator_mem_domain (a • f).1).mp (a • f).2).choose_spec
    · exact HeatC0GeneratorHasValue.smul
        ((heatC0Generator_mem_domain f.1).mp f.2).choose_spec a

theorem heatC0Generator_spec (n : ℕ) (f : heatC0GeneratorDomain n) :
    HeatC0GeneratorHasValue f.1 (heatC0Generator n f) :=
  ((heatC0Generator_mem_domain f.1).mp f.2).choose_spec

/-- Graph of the classical half-Laplacian on the full C_c∞ core. Its
closure is an explicit remaining theorem, not a hypothesis or definition of
the generator graph above. -/
def heatC0ClassicalCoreGraph (n : ℕ) : Set (HeatC0Space n × HeatC0Space n) :=
  {p | ContDiff ℝ ∞ (fun x => p.1 x) ∧ HasCompactSupport (fun x => p.1 x) ∧
    ∀ x, p.2 x = (1/2:ℝ)*sourceHeatTestLaplacian (fun y => p.1 y) x}

end ProSto.Gaussian
