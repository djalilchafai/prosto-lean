import ProSto.Markov.KolmogorovFullSourceTheorem
import ProSto.Markov.SourceFiniteClassCaptureWeights
import ProSto.Markov.CvAperFullSourceTheorem

/-! Convergence of rows started inside a recurrent aperiodic class of a
possibly reducible finite stochastic matrix. -/
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Fintype E] [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E]

theorem finite_aperiodic_recurrent_class_rows (K : E → E → ℝ≥0∞) (hr : ∀ x, ∑' y, K x y=1)
    (q : sourceRecurrentClassIndex K hr)
    (aper : ∃ z : sourceRecurrentClassSet K hr q,
      sourceKernelPeriod (fun u v : sourceRecurrentClassSet K hr q => (K u v).toReal) z = 1) :
    ∀ z ∈ sourceRecurrentClassSet K hr q, ∀ y : E,
      Tendsto (fun n => (countableKernelPower K n z y).toReal) atTop (𝓝 ((sourceRecurrentClassLaw K hr q y).toReal)) := by
  let C := sourceRecurrentClassSet K hr q
  let Q := sourceRestrictedKernel K C
  let A := fun z w : C => (Q z w).toReal
  let π := fun z : C => sourceRecurrentClassLaw K hr q z
  have closed : sourceKernelClassClosed K hr C := by
    dsimp [C];rw [sourceRecurrentClassSet_eq_class];exact sourceRecurrentClass_closed _ _ _ (sourceRecurrentClassRepresentative_recurrent _ _ _)
  have noexit := (closedSet_iff_no_exit_edge K hr C).mp closed
  have rows : ∀ z, ∑' w, Q z w=1 := by
    intro z
    change (∑' w : C, K z w)=1
    rw [tsum_subtype_eq_of_support_subset, hr]
    intro w hn
    by_contra h
    exact hn (noexit _ z.property _ h)
  have qfinite z w := ENNReal.ne_top_of_tsum_ne_top ((rows z).trans_ne ENNReal.one_ne_top) w
  have ar z : ∑' w, A z w=1 := by
    simpa only [A,ENNReal.tsum_toReal_eq (qfinite z),rows,ENNReal.toReal_one] using
      (ENNReal.tsum_toReal_eq (qfinite z)).symm.trans (congrArg ENNReal.toReal (rows z))
  have an z w : 0 ≤ A z w := ENNReal.toReal_nonneg
  have eqQ : realKernelENN A = Q := by
    funext z w;exact ENNReal.ofReal_toReal (qfinite z w)
  have power n z w : (countableKernelPower Q n z w).toReal = realKernelPower A n z w := by
    rw [←eqQ,←ofReal_realKernelPower_eq_countableKernelPower A an (realKernelPower_bounds_and_convolution_summable A an ar).2,
      ENNReal.toReal_ofReal ((realKernelPower_bounds_and_convolution_summable A an ar).1 n z w).1]
  have conn : ∀ u v : C, ∃ n : ℕ, 0<n ∧ 0<countableKernelPower Q n u v := by
    change ∀ u v : sourceRecurrentClassSet K hr q, ∃ n : ℕ, 0<n ∧
      0<countableKernelPower (sourceRestrictedKernel K (sourceRecurrentClassSet K hr q)) n u v
    rw [sourceRecurrentClassSet_eq_class]
    exact sourceRecurrentClass_restricted_irreducible _ _ _ (sourceRecurrentClassRepresentative_recurrent _ _ _)
  have irr : RealKernelIrreducible A := by
    intro u v
    obtain ⟨n,hn,hp⟩ := conn u v
    exact ⟨n,hn,(realKernelPower_pos_iff_countableKernelPower_pos A an
      (realKernelPower_bounds_and_convolution_summable A an ar).2 n u v).mpr (eqQ ▸ hp)⟩
  obtain ⟨a,ha⟩ := aper
  let μ := sourceReversibleWeightMeasure π
  have atom u : μ {u} = π u := sourceReversibleWeightMeasure_singleton π u
  have data := sourceRecurrentClassLaw_properties K hr q
  have ip : InvariantENNWeight Q π := sourceClassWeight_restrict_invariant K C _ data.1 data.2.2
  have total : ∑' u : C, π u =1 := by
    rw [show (∑' u : C,π u) = ∑' y : E, sourceRecurrentClassLaw K hr q y from
      tsum_subtype_eq_of_support_subset (s:=C) (fun y h => by by_contra hy;exact h (data.2.2 y hy)),data.2.1]
  have prob : IsProbabilityMeasure μ := by
    constructor
    simpa [μ,sourceReversibleWeightMeasure,Measure.sum_apply,Measure.smul_apply] using total
  have mean : ∀ u, canonicalMeanReturnTime (realKernelENN A) (sourcePeriodENN_rows A an ar) u < ⊤ := by
    have transport (J : C → C → ℝ≥0∞) (r : ∀ z, ∑' u,J z u=1) (e : J=Q) : ∀ u,canonicalMeanReturnTime J r u < ⊤ := by
      subst J;exact (finite_irreducible_positiveRecurrent Q rows conn a).2.1
    exact transport _ _ eqQ
  have convergence := (cv_aper_full_source_theorem A an ar irr a ha mean μ prob
    (by simpa only [eqQ,atom] using ip)).2.2
  intro z hz y
  by_cases hy : y ∈ C
  · let u : C := ⟨z,hz⟩;let v : C := ⟨y,hy⟩
    have h := convergence u v
    simpa only [←power,Q,sourceRestrictedKernel_power K C noexit,atom] using h
  · have zero n := sourceKernel_power_zero_outside K C noexit z hz n y hy
    simp only [zero,data.2.2 y hy,ENNReal.toReal_zero]
    exact tendsto_const_nhds

end ProSto.Markov
