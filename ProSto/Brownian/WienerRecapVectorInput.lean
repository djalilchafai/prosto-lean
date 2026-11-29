import ProSto.Brownian.WienerIntegralFullSourceTheorem
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! A labelled vector reading of the archived deterministic-Wiener recap,
ch-brownien.tex 2127–2142. The integrator remains one scalar Brownian motion.
The input is an arbitrary actual Euclidean-valued L2 function; no path regularity
or Gaussian/isometry contract is part of the input. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace BigOperators
noncomputable section
namespace ProSto.Brownian

variable {d : ℕ} {g : ℝ → EuclideanSpace ℝ (Fin d)}

def wienerRecapCoordinate (hg : MemLp g 2 sourceWienerTimeMeasure) (i : Fin d) :
    SourceWienerHilbert := (hg.eval_piLp i).toLp (fun t => g t i)

lemma wienerRecapCoordinate_ae (hg : MemLp g 2 sourceWienerTimeMeasure) (i : Fin d) :
    wienerRecapCoordinate hg i =ᵐ[sourceWienerTimeMeasure] fun t => g t i :=
  (hg.eval_piLp i).coeFn_toLp

lemma wienerRecapCoordinate_inner (hg : MemLp g 2 sourceWienerTimeMeasure) (i j : Fin d) :
    inner ℝ (wienerRecapCoordinate hg i) (wienerRecapCoordinate hg j) =
      ∫ t, g t i * g t j ∂sourceWienerTimeMeasure := by
  rw [sourceWienerHilbert_inner_integral]
  exact integral_congr_ae ((wienerRecapCoordinate_ae hg i).mul (wienerRecapCoordinate_ae hg j))

/-- The energy is the trace of the coordinate Gram matrix, using the actual
Euclidean norm, not the sup norm on a function space. -/
lemma wienerRecapVector_energy_trace (hg : MemLp g 2 sourceWienerTimeMeasure) :
    (∫ t, ‖g t‖ ^ 2 ∂sourceWienerTimeMeasure) =
      ∑ i : Fin d, ∫ t, g t i * g t i ∂sourceWienerTimeMeasure := by
  simp_rw [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, pow_two]
  exact integral_finsetSum Finset.univ (fun i _ => (hg.eval_piLp i).integrable_mul (hg.eval_piLp i))

end ProSto.Brownian
