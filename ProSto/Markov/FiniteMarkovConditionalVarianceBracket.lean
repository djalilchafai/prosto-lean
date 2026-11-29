import ProSto.Markov.FiniteMarkovCompensatedProcess
import ProSto.Markov.FiniteMarkovPoissonVariance
import ProSto.Martingales.DoobDecompositionBracket

/-! The printed conditional variance calculation identifies the actual
oblique bracket of the compensated source process with its variance rewards. -/
open MeasureTheory ProbabilityTheory Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E Ω : Type*} [Fintype E] [DecidableEq E]
  [MeasurableSpace E] [MeasurableSingletonClass E] [MeasurableSpace Ω]

theorem finiteMarkov_bracket_increment (S : SourceMarkovProcess Ω E)
    (K : E → E → ℝ) (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (htransition : S.transition=realKernelENN K) (g : E → ℝ) (k : ℕ) :
    ProSto.Martingales.obliqueBracketIncrement (sourceMarkovProcessFiltration S) S.measure
      (finiteMarkovCompensated S K g) k =ᵐ[S.measure]
      fun ω => finiteMarkovStepVariance K g (S.trajectory ω k) := by
  letI := S.probability
  let ℱ := sourceMarkovProcessFiltration S
  let A : Ω → ℝ := fun ω => g (S.trajectory ω (k+1))
  let B : Ω → ℝ := fun ω => finiteMarkovOperator K g (S.trajectory ω k)
  have hA2 : MemLp A 2 S.measure := finiteMarkov_coordinate_memLp S g (k+1) 2
  have hB2 : MemLp B 2 S.measure := finiteMarkov_coordinate_memLp S (finiteMarkovOperator K g) k 2
  have hBm : StronglyMeasurable[ℱ k] B :=
    ((measurable_of_countable (finiteMarkovOperator K g)).comp (sourceMarkovProcess_coordinate_adapted S k)).stronglyMeasurable
  have hA : S.measure[A | ℱ k]=ᵐ[S.measure] B := by
    have hh := sourceMarkovProcess_condExp_integrable_next S k g (finiteMarkov_coordinate_integrable S g (k+1))
    rw [finiteMarkov_transitionAverage_eq_operator S K hK hrow htransition g] at hh
    exact hh
  have hAsq : S.measure[(fun ω => A ω^2) | ℱ k]=ᵐ[S.measure]
      fun ω => finiteMarkovOperator K (fun x => (g x)^2) (S.trajectory ω k) := by
    have hh := sourceMarkovProcess_condExp_integrable_next S k (fun x => (g x)^2)
      (finiteMarkov_coordinate_integrable S (fun x => (g x)^2) (k+1))
    rw [finiteMarkov_transitionAverage_eq_operator S K hK hrow htransition (fun x => (g x)^2)] at hh
    exact hh
  have hP : Integrable (B*A) S.measure := hB2.integrable_mul hA2
  have hpull : S.measure[B*A | ℱ k]=ᵐ[S.measure] B*S.measure[A | ℱ k] :=
    condExp_mul_of_stronglyMeasurable_left hBm hP (hA2.integrable (by norm_num))
  have hBs : S.measure[(fun ω => B ω^2) | ℱ k]=(fun ω => B ω^2) :=
    condExp_of_stronglyMeasurable (ℱ.le k)
      ((continuous_pow 2).comp_stronglyMeasurable hBm) hB2.integrable_sq
  have hsub := condExp_sub hA2.integrable_sq (hP.smul (2 : ℝ)) (ℱ k)
  have hadd := condExp_add (hA2.integrable_sq.sub (hP.smul (2 : ℝ))) hB2.integrable_sq (ℱ k)
  have hsmul := condExp_smul (2 : ℝ) (B*A) (ℱ k) (μ := S.measure)
  have he : (fun ω => (finiteMarkovCompensated S K g (k+1) ω-finiteMarkovCompensated S K g k ω)^2)=
      (fun ω => A ω^2)-(2 : ℝ) • (B*A)+(fun ω => B ω^2) := by
    ext ω
    rw [finiteMarkovCompensated_increment]
    change (A ω-B ω)^2=A ω^2-2*(B ω*A ω)+B ω^2
    ring
  rw [ProSto.Martingales.obliqueBracketIncrement,he]
  filter_upwards [hadd,hsub,hsmul,hpull,hA,hAsq] with ω ha hs hm hp hA hAsq
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul] at ha hs hm hp
  rw [ha,hs,hm,hp,hBs]
  change S.measure[(fun ω => A ω^2) | ℱ k] ω-2*(B ω*S.measure[A | ℱ k] ω)+B ω^2=_
  rw [hA,hAsq]
  change finiteMarkovOperator K (fun x => (g x)^2) (S.trajectory ω k)-2*(B ω*B ω)+B ω^2=
    finiteMarkovOperator K (fun x => (g x)^2) (S.trajectory ω k)-(B ω)^2
  ring

theorem finiteMarkov_bracket_sum (S : SourceMarkovProcess Ω E)
    (K : E → E → ℝ) (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (htransition : S.transition=realKernelENN K) (g : E → ℝ) :
    ∀ᵐ ω ∂S.measure,∀ n,ProSto.Martingales.obliqueBracket (sourceMarkovProcessFiltration S) S.measure
      (finiteMarkovCompensated S K g) n ω=∑ k ∈ Finset.range n,finiteMarkovStepVariance K g (S.trajectory ω k) := by
  have hh := ae_all_iff.mpr (finiteMarkov_bracket_increment S K hK hrow htransition g)
  filter_upwards [hh] with ω hω
  intro n
  simp only [ProSto.Martingales.obliqueBracket,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun k _ => hω k)

end ProSto.Markov
