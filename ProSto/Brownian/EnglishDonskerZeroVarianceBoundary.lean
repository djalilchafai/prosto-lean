import ProSto.Brownian.DonskerFullSourceTheorem
import Mathlib.Probability.Independence.InfinitePi

/-! English159–169 includes variance zero in the printed normalization.
This genuine original iid model exposes the zero denominator and the failure
of the standard nondegenerate Gaussian marginal limit under Lean's totalized
division. The other English initial-law and stable-domain differences remain
separate obligations. No frozen TeX is edited. -/
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace ProSto.Brownian.EnglishDonskerZeroVariance
abbrev Ω := ℕ → ℝ
def P : Measure Ω := Measure.infinitePi (fun _ : ℕ => Measure.dirac (0:ℝ))
instance : IsProbabilityMeasure P := by unfold P; infer_instance
def X (n : ℕ) (ω : Ω) : ℝ := ω n

theorem coordinate_measurable (n : ℕ) : Measurable (X n) := measurable_pi_apply n

theorem coordinate_law (n : ℕ) : HasLaw (X n) (Measure.dirac (0:ℝ)) P :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ => Measure.dirac (0:ℝ)) n).hasLaw

theorem coordinate_independent : iIndepFun X P :=
  iIndepFun_infinitePi (X:=fun (_ : ℕ) (x : ℝ) => x) (fun _ => measurable_id)

theorem coordinate_identical (n : ℕ) : IdentDistrib (X n) (X 0) P P :=
  (coordinate_law n).identDistrib (coordinate_law 0)

theorem coordinate_zero_ae (n : ℕ) : X n =ᵐ[P] fun _ => 0 :=
  ((coordinate_law n).ae_iff (p:=fun x : ℝ => x=0) (by fun_prop)).mpr (by simp)

theorem coordinate_memLp_two : MemLp (X 0) 2 P :=
  MemLp.ae_eq (coordinate_zero_ae 0).symm (memLp_const (0:ℝ))

theorem coordinate_centered : (∫ ω,X 0 ω ∂P)=0 := by
  rw [integral_congr_ae (coordinate_zero_ae 0)]
  simp

theorem coordinate_variance_zero : Var[X 0; P]=0 := by
  rw [variance_congr (coordinate_zero_ae 0)]
  exact variance_zero P

theorem printed_denominator_zero (n : ℕ) : Real.sqrt ((n:ℝ)*Var[X 0; P])=0 := by
  simp [coordinate_variance_zero]

theorem printed_walk_zero (n : ℕ) (t : ℝ≥0) (ω : Ω) :
    donskerWalk X (Var[X 0; P]) n t ω=0 := by
  simp [donskerWalk,coordinate_variance_zero]

theorem no_standard_gaussian_marginal_limit :
    ¬ TendstoInDistribution (fun n ω => donskerWalk X (Var[X 0; P]) n 1 ω)
      atTop (id : ℝ → ℝ) (fun _ => P) (gaussianReal 0 1) := by
  intro h
  have he : (fun n ω => donskerWalk X (Var[X 0; P]) n 1 ω)=
      (fun (_ : ℕ) (_ : Ω) => (0:ℝ)) := by funext n ω; exact printed_walk_zero n 1 ω
  rw [he] at h
  have hz := tendstoInDistribution_const
    (l:=(atTop : Filter ℕ)) (show AEMeasurable (fun _ : Ω => (0:ℝ)) P from aemeasurable_const)
  have hh := tendstoInDistribution_unique (fun (_ : ℕ) (_ : Ω) => (0:ℝ)) hz h
  have ht := congrArg (fun μ : Measure ℝ => μ {0}) hh
  letI : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal (by norm_num)
  simpa using ht

/-- A two-time contradiction avoids imposing any Gaussianity or independence
condition on the target initial value. Every English Brownian target has this
one nondegenerate increment law. -/
theorem no_brownian_pair_limit {Ω' : Type*} [MeasurableSpace Ω']
    (Q : Measure Ω') [IsProbabilityMeasure Q] (B : ℝ≥0 → Ω' → ℝ)
    (hinc : HasLaw (fun ω => B 2 ω-B 1 ω) (gaussianReal 0 1) Q) :
    ¬ TendstoInDistribution
      (fun n ω => (donskerWalk X (Var[X 0; P]) n 1 ω,donskerWalk X (Var[X 0; P]) n 2 ω))
      atTop (fun ω => (B 1 ω,B 2 ω)) (fun _ => P) Q := by
  intro h
  have hd := TendstoInDistribution.continuous_comp
    (show Continuous (fun z : ℝ × ℝ => z.2-z.1) from continuous_snd.sub continuous_fst) h
  have hd' : TendstoInDistribution (fun (_ : ℕ) (_ : Ω) => (0:ℝ)) atTop
      (fun ω => B 2 ω-B 1 ω) (fun _ => P) Q := by
    simpa [Function.comp_def,printed_walk_zero] using hd
  have hz := tendstoInDistribution_const (l:=(atTop : Filter ℕ))
    (show AEMeasurable (fun _ : Ω => (0:ℝ)) P from aemeasurable_const)
  have hh := (tendstoInDistribution_unique (fun (_ : ℕ) (_ : Ω) => (0:ℝ)) hz hd').trans hinc.map_eq
  have ht := congrArg (fun μ : Measure ℝ => μ {0}) hh
  letI : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal (by norm_num)
  simpa using ht

/-- The actual source inputs permit this zero-variance model. -/
theorem original_iid_source_counterexample :
    (∀ n, Measurable (X n)) ∧ iIndepFun X P ∧
    (∀ n, IdentDistrib (X n) (X 0) P P) ∧ MemLp (X 0) 2 P ∧
    (∫ ω,X 0 ω ∂P)=0 ∧ Var[X 0; P]=0 ∧
    (∀ n : ℕ, Real.sqrt ((n:ℝ)*Var[X 0; P])=0) ∧
    ¬ TendstoInDistribution (fun n ω => donskerWalk X (Var[X 0; P]) n 1 ω)
      atTop (id : ℝ → ℝ) (fun _ => P) (gaussianReal 0 1) :=
  ⟨coordinate_measurable,coordinate_independent,coordinate_identical,
    coordinate_memLp_two,coordinate_centered,coordinate_variance_zero,
    printed_denominator_zero,no_standard_gaussian_marginal_limit⟩

/- The labelled corrected companion is the unchanged accepted
`ProSto.Brownian.donsker_full_source_theorem`: strict positive finite source
variance and an explicit zero-start Wiener target, with actual original-space
FDD and trajectory limits. This packet only resolves the variance-zero boundary;
the separate English stable-domain/unqualified initial-law clauses stay open. -/

end ProSto.Brownian.EnglishDonskerZeroVariance
