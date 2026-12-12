import ProSto.Markov.SourceFiniteStateCoordinates
import ProSto.Markov.FiniteSourcePerronAbsoluteWeight
import Mathlib.LinearAlgebra.Matrix.Notation

/-! The finite Perron proof in coordinates, including the sign-changing left
eigenvector, nonnegative residual, and actual normalized invariant measure. -/
open MeasureTheory Set Matrix
open scoped ENNReal Matrix
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Fintype E] [DecidableEq E]

theorem finite_transition_constant_and_transpose (K : Matrix E E ℝ) (row : ∀ x,∑ y,K x y=1) (z : E) :
    (∀ c : ℝ, K *ᵥ (fun _ => c) = fun _ => c) ∧
    Module.End.HasEigenvector K.toLin' 1 (fun _ => 1) ∧
    Module.End.HasEigenvalue K.transpose.toLin' 1 := by
  have constant c : K *ᵥ (fun _ => c) = fun _ => c := by
    ext x;change (∑ y,K x y*c)=c;rw [←Finset.sum_mul,row,one_mul]
  have eig : Module.End.HasEigenvector K.toLin' 1 (fun _ => 1) := by
    refine ⟨Module.End.mem_eigenspace_iff.mpr (by simpa using constant 1),?_⟩
    intro h;have eq := congrFun h z;norm_num at eq
  refine ⟨constant,eig,?_⟩
  rw [Module.End.hasEigenvalue_iff_mem_spectrum,Matrix.spectrum_toLin',Matrix.spectrum_transpose,
    ←Matrix.spectrum_toLin',←Module.End.hasEigenvalue_iff_mem_spectrum]
  exact Module.End.hasEigenvalue_of_hasEigenvector eig

theorem finite_left_and_right_eigenspaces_may_differ :
    ∃ K : Matrix (Fin 2) (Fin 2) ℝ,
      (∀ x y, 0 ≤ K x y) ∧ (∀ x,∑ y,K x y=1) ∧
      Module.End.eigenspace K.toLin' 1 ≠ Module.End.eigenspace K.transpose.toLin' 1 := by
  let K : Matrix (Fin 2) (Fin 2) ℝ := !![1,0;1,0]
  have row (x : Fin 2) : ∑ y, K x y=1 := by fin_cases x <;> norm_num [K,Fin.sum_univ_two]
  refine ⟨K,fun x y => ?_,row,?_⟩
  · fin_cases x <;> fin_cases y <;> norm_num [K]
  · intro eq
    have mem := (finite_transition_constant_and_transpose K row 0).2.1.1
    change (fun _ : Fin 2 => (1:ℝ)) ∈ Module.End.eigenspace K.toLin' 1 at mem
    rw [eq,Module.End.mem_eigenspace_iff] at mem
    have h := congrFun mem (1 : Fin 2)
    norm_num [K,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two] at h

theorem finite_left_eigenvector_absolute_residual (K : Matrix E E ℝ)
    (pos : ∀ x y,0≤K x y) (row : ∀ x,∑ y,K x y=1)
    (u : E → ℂ) (hu : (finiteSourceComplexMatrix K).transpose *ᵥ u=u) :
    let v := fun x => ‖u x‖
    let w := K.transpose *ᵥ v - v
    (∀ x, ‖((finiteSourceComplexMatrix K).transpose *ᵥ u) x‖ ≤ (K.transpose *ᵥ v) x ∧
      (K.transpose *ᵥ v) x=w x+v x ∧ ‖((finiteSourceComplexMatrix K).transpose *ᵥ u) x‖=v x ∧ 0≤w x) ∧
      (∑ x,w x)=0 ∧ w=0 ∧ K.transpose *ᵥ v=v := by
  intro v w
  have tri x : ‖((finiteSourceComplexMatrix K).transpose *ᵥ u) x‖ ≤ (K.transpose *ᵥ v) x := by
    change ‖∑ y,(K y x : ℂ)*u y‖ ≤ ∑ y,K y x*‖u y‖
    exact (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun y _ => by simp [norm_mul,Real.norm_eq_abs,abs_of_nonneg (pos y x)]))
  have residual x : 0≤w x := sub_nonneg.mpr (by simpa only [hu] using tri x)
  have total : (∑ x,w x)=0 := by
    change (∑ x, ((∑ y,K y x*v y)-v x))=0
    rw [Finset.sum_sub_distrib,Finset.sum_comm,sub_eq_zero]
    exact Finset.sum_congr rfl fun y _ => by rw [←Finset.sum_mul,row,one_mul]
  have wz : w=0 := funext fun x => (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => residual z)).mp total x (Finset.mem_univ x)
  refine ⟨fun x => ⟨tri x,?_,by rw [hu],residual x⟩,total,wz,sub_eq_zero.mp wz⟩
  exact (sub_add_cancel ((K.transpose *ᵥ v) x) (v x)).symm

theorem finite_perron_absolute_invariant_law [MeasurableSpace E] [MeasurableSingletonClass E]
    (K : Matrix E E ℝ) (pos : ∀ x y,0≤K x y) (row : ∀ x,∑ y,K x y=1)
    (u : E → ℂ) (nonzero : u ≠ 0) (hu : (finiteSourceComplexMatrix K).transpose *ᵥ u=u) :
    let v := fun x => ‖u x‖
    let total := ∑ x,v x
    let μ := sourceReversibleWeightMeasure (fun x => ENNReal.ofReal (v x/total))
    Module.End.HasEigenvector K.transpose.toLin' 1 v ∧ 0 < total ∧
      (∀ x, μ.real {x}=v x/total) ∧ IsProbabilityMeasure μ ∧ chapterInvariantMeasure (realKernelENN K) μ := by
  intro v total μ
  obtain ⟨z,hz⟩ := Function.ne_iff.mp nonzero
  have vz : 0 < v z := norm_pos_iff.mpr hz
  have totalpos : 0 < total := vz.trans_le
    (Finset.single_le_sum (f:=v) (fun y _ => norm_nonneg _) (Finset.mem_univ z))
  have fixed := (finite_left_eigenvector_absolute_residual K pos row u hu).2.2.2
  have eig : Module.End.HasEigenvector K.transpose.toLin' 1 v := by
    refine ⟨Module.End.mem_eigenspace_iff.mpr (by simpa [Matrix.mulVec_transpose] using fixed),fun h => vz.ne' (congrFun h z)⟩
  have atom x : μ {x} = ENNReal.ofReal (v x/total) := sourceReversibleWeightMeasure_singleton _ x
  have posv x : 0 ≤ v x/total := div_nonneg (norm_nonneg _) totalpos.le
  have prob : IsProbabilityMeasure μ := by
    constructor
    change (Measure.sum _) univ=1
    rw [Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
    simp only [smul_apply,smul_eq_mul,measure_univ,mul_one]
    rw [←ENNReal.ofReal_sum_of_nonneg (fun x _ => posv x),←Finset.sum_div,div_self totalpos.ne',ENNReal.ofReal_one]
  let := prob
  refine ⟨eig,totalpos,fun x => by rw [Measure.real,atom,ENNReal.toReal_ofReal (posv x)],prob,NeZero.ne _,fun _ => measure_ne_top _ _,?_⟩
  intro x
  simp only [atom,realKernelENN,tsum_fintype,←ENNReal.ofReal_mul (pos _ _)]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun y _ => mul_nonneg (pos y x) (posv y))]
  apply congrArg ENNReal.ofReal
  simp_rw [mul_div_assoc']
  rw [←Finset.sum_div]
  exact congrArg (·/total) (congrFun fixed x)
end ProSto.Markov
