import ProSto.Brownian.ItoSourceDyadicPairIsometry

/-! Actual finite dyadic elements and their L2 classes on time×probability
and on the original Brownian probability space. Their exact distance
identity is a theorem, not a field of the representation. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
namespace ProSto.Brownian
noncomputable section

structure ItoSourceDyadicElement {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (T : ℝ≥0) where
  level : ℕ
  coefficient : ℕ → Ω → ℝ
  measurable : ∀ i, Measurable[F (itoSourceDyadicGrid T level i)] (coefficient i)
  memLp : ∀ i, MemLp (coefficient i) 2 P

namespace ItoSourceDyadicElement
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {T : ℝ≥0}

def integrand (a : ItoSourceDyadicElement P F T) (p : ℝ × Ω) : ℝ :=
  itoSourceElementaryCadlagIntegrand (itoSourceDyadicGrid T a.level)
    a.coefficient (2^a.level) p.1 p.2

lemma integrand_memLp (a : ItoSourceDyadicElement P F T) :
    MemLp a.integrand 2 (itoSourceTimeProbability P T) := by
  apply MemLp.mono_measure
    (Measure.prod_mono (Measure.restrict_le_self : (volume : Measure ℝ).restrict (Ioc 0 (T : ℝ))≤volume) le_rfl)
  exact itoSourceElementaryCadlagIntegrand_product_memLp P (itoSourceDyadicGrid T a.level)
    (itoSourceDyadicGrid_monotone T a.level) a.coefficient
      (fun i => (a.measurable i).mono (F.le _) le_rfl) a.memLp (2^a.level)

def timeLp (a : ItoSourceDyadicElement P F T) : Lp ℝ 2 (itoSourceTimeProbability P T) :=
  a.integrand_memLp.toLp a.integrand

def sum {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (j : Fin d) (a : ItoSourceDyadicElement P F T) (ω : Ω) : ℝ :=
  itoSourceElementarySum (fun t ω => B t ω j) (itoSourceDyadicGrid T a.level)
    a.coefficient (2^a.level) ω

lemma sum_memLp {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (a : ItoSourceDyadicElement P F T) : MemLp (a.sum (B := B) j) 2 P :=
  itoSourceElementarySum_memLp hB j (itoSourceDyadicGrid T a.level)
    (itoSourceDyadicGrid_monotone T a.level) a.coefficient a.measurable a.memLp (2^a.level)

def integralLp {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (a : ItoSourceDyadicElement P F T) : Lp ℝ 2 P :=
  (a.sum_memLp hB j).toLp (a.sum j)

theorem integralLp_edist {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (a b : ItoSourceDyadicElement P F T) :
    edist (a.integralLp hB j) (b.integralLp hB j)=edist a.timeLp b.timeLp := by
  rw [integralLp,integralLp,timeLp,timeLp,Lp.edist_toLp_toLp,Lp.edist_toLp_toLp]
  convert itoSourceDyadic_pair_L2_isometry hB j T a.level b.level a.coefficient b.coefficient
    a.measurable b.measurable a.memLp b.memLp using 1
  all_goals
    congr 1

end ItoSourceDyadicElement
end
end ProSto.Brownian
