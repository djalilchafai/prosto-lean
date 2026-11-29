import ProSto.Brownian.DonskerWienerTarget
import ProSto.Brownian.PreBrownianHilbertGaussian
import ProSto.Gaussian.GvecProbabilityScalarL2
import Mathlib.Analysis.SpecialFunctions.Bernstein

/-! Gaussianity of the actual Wiener law on the real compact-open path space.
Bernstein approximations have finite Gaussian input, even when the functional
on paths is arbitrary. First pass to the limit on each bounded time interval,
then remove the time cutoff. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology
noncomputable section

namespace ProSto.Brownian

private abbrev Path := C(ℝ≥0, ℝ)

private def fromUnit (N : ℕ) : C(unitInterval, ℝ≥0) :=
  ⟨fun x => ⟨(N + 1 : ℝ) * x, mul_nonneg (by positivity) x.2.1⟩, by fun_prop⟩

private def toUnit (N : ℕ) : C(ℝ≥0, unitInterval) :=
  ⟨fun t => ⟨min ((t : ℝ) / (N + 1 : ℝ)) 1,
    le_min (div_nonneg t.2 (by positivity)) zero_le_one, min_le_right _ _⟩, by fun_prop⟩

private theorem cutoff_eq (N : ℕ) (t : ℝ≥0) (ht : t ≤ (N : ℝ≥0) + 1) :
    fromUnit N (toUnit N t) = t := by
  apply Subtype.ext
  change ((N : ℝ) + 1) * min ((t : ℝ) / (N + 1 : ℝ)) 1 = t
  have hp : 0 < (N : ℝ) + 1 := by positivity
  rw [min_eq_left ((div_le_one hp).mpr (by exact_mod_cast ht))]
  field_simp

private theorem gaussian_limit {P : Measure Path} [IsProbabilityMeasure P]
    (F : ℕ → Path → ℝ) (f : Path → ℝ)
    (hm : ∀ n, Measurable (F n)) (hg : ∀ n, HasGaussianLaw (F n) P)
    (hf : Measurable f) (hc : ∀ w, Tendsto (fun n => F n w) atTop (𝓝 (f w))) :
    HasGaussianLaw f P := by
  have h := ProSto.Gaussian.gvecProbability_scalar_L2 F f hm hg hf
    (tendstoInMeasure_of_tendsto_ae (fun n => (hm n).aestronglyMeasurable)
      (Eventually.of_forall hc))
  exact preBrownian_scalar_gaussian_L2_limit F f hm hf hg h.1 h.2

/-- A probability on continuous real paths whose evaluation process is Gaussian
is Gaussian for every continuous real linear functional of the entire path. -/
theorem gaussian_path_law_of_gaussian_process (P : Measure C(ℝ≥0, ℝ)) [IsProbabilityMeasure P]
    (hG : IsGaussianProcess (fun t (w : C(ℝ≥0, ℝ)) => w t) P) :
    IsGaussian P := by
  apply isGaussian_of_isGaussian_map
  intro L
  let trunc (N : ℕ) (w : Path) := (w.comp (fromUnit N)).comp (toUnit N)
  have htr (N : ℕ) : Continuous (trunc N) :=
    (ContinuousMap.continuous_precomp _).comp (ContinuousMap.continuous_precomp _)
  have hcut (N : ℕ) : HasGaussianLaw (fun w => L (trunc N w)) P := by
    let basis (n : ℕ) (i : Fin (n+1)) := (bernstein n i).comp (toUnit N)
    let time (n : ℕ) (i : Fin (n+1)) := fromUnit N (bernstein.z i)
    let F (n : ℕ) (w : Path) := ∑ i : Fin (n+1), L (basis n i) * w (time n i)
    have hF (n : ℕ) (w : Path) :
        F n w = L ((bernsteinApproximation n (w.comp (fromUnit N))).comp (toUnit N)) := by
      have hsum : (bernsteinApproximation n (w.comp (fromUnit N))).comp (toUnit N) =
          ∑ i : Fin (n+1), w (time n i) • basis n i := by
        ext t
        simp [ContinuousMap.sum_apply, bernsteinApproximation.apply, time, basis, mul_comm]
      simp [hsum, F, mul_comm]
    refine gaussian_limit F _ (fun n => Finset.measurable_sum _ fun i _ =>
      measurable_const.mul (ContinuousMap.measurable_eval _)) ?_ (L.continuous.comp (htr N)).measurable ?_
    · intro n
      have H := ((hG.comp_right (time n)).smul (fun i => L (basis n i))).hasGaussianLaw_fun_sum
          (I := Finset.univ)
      simpa [F, Function.comp_def] using H
    · intro w
      simpa only [hF, trunc, Function.comp_def] using (L.continuous.comp (ContinuousMap.continuous_precomp
        (toUnit N))).continuousAt.tendsto.comp (bernsteinApproximation_uniform (w.comp (fromUnit N)))
  apply HasGaussianLaw.isGaussian_map
  apply gaussian_limit (fun N w => L (trunc N w)) _ (fun N => (L.continuous.comp (htr N)).measurable)
    hcut L.continuous.measurable
  intro w
  apply L.continuous.continuousAt.tendsto.comp
  apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
  intro K hK
  obtain ⟨R, hR⟩ := hK.bddAbove
  obtain ⟨M, hM⟩ := exists_nat_ge R
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [eventually_ge_atTop M] with N hN t ht
  have ht' : t ≤ (N : ℝ≥0) + 1 :=
    (hR ht).trans (hM.trans ((Nat.cast_le.mpr hN).trans (by simp)))
  change dist (w t) (w (fromUnit N (toUnit N t))) < ε
  simpa [cutoff_eq N t ht'] using hε

/-- The constructed standard scalar Wiener measure is a Gaussian measure on
the compact-open space of continuous functions on the whole half-line. -/
theorem donskerWienerMeasure_isGaussian : IsGaussian donskerWienerMeasure :=
  gaussian_path_law_of_gaussian_process _ donskerWiener_isBrownian.isGaussianProcess

/-- Compact-open real path space has infinite algebraic dimension. Values at
the natural-number times distinguish a countable family of continuous hats. -/
theorem real_path_space_not_finiteDimensional : ¬ FiniteDimensional ℝ C(ℝ≥0, ℝ) := by
  intro hfin
  let hat (i : ℕ) : C(ℝ≥0, ℝ) := ⟨fun t => max 0 (1 - |(t : ℝ) - i|), by fun_prop⟩
  have hat_nat (i j : ℕ) : hat i j = if i = j then 1 else 0 := by
    change max 0 (1 - |(j : ℝ) - i|) = _
    split_ifs with h
    · subst j
      norm_num
    · have hab : 1 ≤ |(j : ℝ) - i| := by
        rcases lt_or_gt_of_ne h with hlt | hgt
        · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hlt.le))]
          have := (show (i : ℝ) + 1 ≤ j by exact_mod_cast hlt)
          linarith
        · rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hgt.le))]
          have := (show (j : ℝ) + 1 ≤ i by exact_mod_cast hgt)
          linarith
      exact max_eq_left (by linarith)
  apply Module.Finite.not_linearIndependent_of_infinite (R := ℝ) hat
  rw [linearIndependent_iff']
  intro s g h i hi
  have hval := congrArg (fun w : C(ℝ≥0, ℝ) => w (i : ℝ≥0)) h
  simpa [ContinuousMap.sum_apply, hat_nat, hi] using hval

/-- The path law contains arbitrarily large independent families of nondegenerate
standard normal coordinates, given by successive unit-time increments. -/
theorem donskerWienerMeasure_unit_increments (n : ℕ) :
    iIndepFun (fun (i : Fin n) (w : C(ℝ≥0, ℝ)) => w (i.val + 1) - w i.val) donskerWienerMeasure ∧
    ∀ i : Fin n, HasLaw (fun w : C(ℝ≥0, ℝ) => w (i.val + 1) - w i.val)
      (gaussianReal 0 1) donskerWienerMeasure := by
  constructor
  · simpa using donskerWiener_isBrownian.hasIndepIncrements n (fun i => (i.val : ℝ≥0))
      (fun i j hij => Nat.cast_le.mpr (Fin.le_iff_val_le_val.mp hij))
  · intro i
    have hh := donskerWiener_isBrownian.hasLaw_sub ((i.val : ℝ≥0) + 1) i.val
    simpa [nndist_eq_nnnorm, Real.nnnorm_of_nonneg, Pi.sub_def] using hh

end ProSto.Brownian
