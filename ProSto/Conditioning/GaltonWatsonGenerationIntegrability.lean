import ProSto.Conditioning.GaltonWatsonRecursiveFiberMean

/-! The generation integrability step assembled over the disjoint countable
partition by the current population size. -/

open MeasureTheory ProbabilityTheory
namespace ProSto.Conditioning

theorem galtonWatson_next_population_integrable_of_current
    (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun k : ℕ => (k : ℝ)) μ) (n : ℕ)
    (hZn : Integrable (fun ω : GaltonWatsonOffspringArray =>
      (galtonWatsonPopulation n ω : ℝ)) (galtonWatsonOffspringArrayLaw μ)) :
    Integrable (fun ω : GaltonWatsonOffspringArray =>
      (galtonWatsonPopulation (n + 1) ω : ℝ)) (galtonWatsonOffspringArrayLaw μ) := by
  let P : Measure GaltonWatsonOffspringArray := galtonWatsonOffspringArrayLaw μ
  let A : ℕ → Set GaltonWatsonOffspringArray :=
    fun z => {ω | galtonWatsonPopulation n ω = z}
  let f : GaltonWatsonOffspringArray → ℝ :=
    fun ω => (galtonWatsonPopulation (n + 1) ω : ℝ)
  let m : ℝ := ∫ k : ℕ, (k : ℝ) ∂μ
  letI : MeasurableSpace GaltonWatsonOffspringArray := MeasurableSpace.pi
  letI : IsProbabilityMeasure P := galtonWatson_arrayLaw_probability μ
  have hA : ∀ z, MeasurableSet (A z) := by
    intro z
    exact (galtonWatsonPopulation_measurable n) (measurableSet_singleton z)
  have hdisj : Pairwise (fun i j => Disjoint (A i) (A j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro ω hi hj
    exact hij (by simpa [A] using hi.symm.trans hj)
  have hcover : (⋃ z, A z) = Set.univ := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨galtonWatsonPopulation n ω, rfl⟩
  have hFiberInt : ∀ z, IntegrableOn f (A z) P := by
    intro z
    have hEq : Set.EqOn f
        (fun ω => (galtonWatsonRowPrefixSum z n ω : ℝ)) (A z) := by
      intro ω hω
      have hz : galtonWatsonPopulation n ω = z := by simpa [A] using hω
      simp [f, galtonWatsonPopulation, galtonWatsonRowPrefixSum, hz]
    apply (integrableOn_congr_fun hEq (hA z)).2
    exact (galtonWatson_fixed_prefix_integrable μ hμ n z).integrableOn
  have hZnFiber : ∀ z,
      (∫ ω in A z, (galtonWatsonPopulation n ω : ℝ) ∂P) =
        P.real (A z) * (z : ℝ) := by
    intro z
    calc
      ∫ ω in A z, (galtonWatsonPopulation n ω : ℝ) ∂P =
          ∫ ω in A z, (z : ℝ) ∂P := by
            apply setIntegral_congr_fun (hA z)
            intro ω hω
            have hz : galtonWatsonPopulation n ω = z := by simpa [A] using hω
            change (galtonWatsonPopulation n ω : ℝ) = (z : ℝ)
            exact_mod_cast hz
      _ = P.real (A z) * (z : ℝ) := by
            rw [setIntegral_const]
            simp [smul_eq_mul]
  have hZnHasSum := hasSum_integral_iUnion hA hdisj
      (hZn.integrableOn.mono_set (Set.subset_univ _))
  have hZnHasSum' : HasSum (fun z => ∫ ω in A z,
      (galtonWatsonPopulation n ω : ℝ) ∂P)
      (∫ ω, (galtonWatsonPopulation n ω : ℝ) ∂P) := by
    simpa [hcover] using hZnHasSum
  have hFiberNorm : ∀ z,
      (∫ ω in A z, ‖f ω‖ ∂P) =
        (∫ ω in A z, (galtonWatsonPopulation n ω : ℝ) ∂P) * m := by
    intro z
    have hnonneg : ∀ ω, 0 ≤ f ω := fun ω => Nat.cast_nonneg _
    calc
      ∫ ω in A z, ‖f ω‖ ∂P = ∫ ω in A z, f ω ∂P := by
        apply setIntegral_congr_fun (hA z)
        intro ω _
        exact Real.norm_of_nonneg (hnonneg ω)
      _ = P.real (A z) * ((z : ℝ) * m) := by
        simpa [A, f, m] using
          galtonWatson_next_population_fiber_integral μ hμ n z
      _ = (∫ ω in A z, (galtonWatsonPopulation n ω : ℝ) ∂P) * m := by
        rw [hZnFiber z]
        ring
  have hNormSum : Summable (fun z => ∫ ω in A z, ‖f ω‖ ∂P) := by
    have hs := hZnHasSum'.summable.mul_right m
    exact hs.congr (fun z => (hFiberNorm z).symm)
  have hOnUniv : IntegrableOn f Set.univ P := by
    have hOnUnion := integrableOn_iUnion_of_summable_integral_norm hFiberInt hNormSum
    have hcoverAE : (⋃ z, A z) =ᵐ[P] Set.univ := by rw [hcover]
    exact (integrableOn_congr_set_ae hcoverAE).mp hOnUnion
  simpa [IntegrableOn, Measure.restrict_univ, f, P] using hOnUniv

theorem galtonWatson_next_population_mean_of_current
    (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun k : ℕ => (k : ℝ)) μ) (n : ℕ)
    (hZn : Integrable (fun ω : GaltonWatsonOffspringArray =>
      (galtonWatsonPopulation n ω : ℝ)) (galtonWatsonOffspringArrayLaw μ)) :
    (∫ ω, (galtonWatsonPopulation (n + 1) ω : ℝ)
      ∂galtonWatsonOffspringArrayLaw μ) =
      (∫ ω, (galtonWatsonPopulation n ω : ℝ)
        ∂galtonWatsonOffspringArrayLaw μ) * (∫ k, (k : ℝ) ∂μ) := by
  let P : Measure GaltonWatsonOffspringArray := galtonWatsonOffspringArrayLaw μ
  let A : ℕ → Set GaltonWatsonOffspringArray :=
    fun z => {ω | galtonWatsonPopulation n ω = z}
  letI : MeasurableSpace GaltonWatsonOffspringArray := MeasurableSpace.pi
  letI : IsProbabilityMeasure P := galtonWatson_arrayLaw_probability μ
  have hA : ∀ z, MeasurableSet (A z) := by
    intro z
    exact (galtonWatsonPopulation_measurable n) (measurableSet_singleton z)
  have hdisj : Pairwise (fun i j => Disjoint (A i) (A j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro ω hi hj
    exact hij (by simpa [A] using hi.symm.trans hj)
  have hcover : (⋃ z, A z) = Set.univ := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨galtonWatsonPopulation n ω, rfl⟩
  have hnext : Integrable (fun ω : GaltonWatsonOffspringArray =>
      (galtonWatsonPopulation (n + 1) ω : ℝ)) P := by
    exact galtonWatson_next_population_integrable_of_current μ hμ n hZn
  have hnextHasSum := hasSum_integral_iUnion hA hdisj
      (hnext.integrableOn.mono_set (Set.subset_univ _))
  have hnextHasSum' : HasSum (fun z => ∫ ω in A z,
      (galtonWatsonPopulation (n + 1) ω : ℝ) ∂P)
      (∫ ω, (galtonWatsonPopulation (n + 1) ω : ℝ) ∂P) := by
    simpa [hcover] using hnextHasSum
  have hZnHasSum := hasSum_integral_iUnion hA hdisj
      (hZn.integrableOn.mono_set (Set.subset_univ _))
  have hZnHasSum' : HasSum (fun z => ∫ ω in A z,
      (galtonWatsonPopulation n ω : ℝ) ∂P)
      (∫ ω, (galtonWatsonPopulation n ω : ℝ) ∂P) := by
    simpa [hcover] using hZnHasSum
  have hFiberEq : ∀ z,
      (∫ ω in A z, (galtonWatsonPopulation (n + 1) ω : ℝ) ∂P) =
        (∫ ω in A z, (galtonWatsonPopulation n ω : ℝ) ∂P) *
          (∫ k, (k : ℝ) ∂μ) := by
    intro z
    have hZnFiber :
        (∫ ω in A z, (galtonWatsonPopulation n ω : ℝ) ∂P) = P.real (A z) * (z : ℝ) := by
      apply calc
        (∫ ω in A z, (galtonWatsonPopulation n ω : ℝ) ∂P) =
            ∫ ω in A z, (z : ℝ) ∂P := by
              apply setIntegral_congr_fun (hA z)
              intro ω hω
              have hz : galtonWatsonPopulation n ω = z := by simpa [A] using hω
              change (galtonWatsonPopulation n ω : ℝ) = (z : ℝ)
              exact_mod_cast hz
        _ = P.real (A z) * (z : ℝ) := by
              rw [setIntegral_const]
              simp [smul_eq_mul]
    rw [galtonWatson_next_population_fiber_integral μ hμ n z, hZnFiber]
    ring
  calc
    _ = ∑' z, ∫ ω in A z,
          (galtonWatsonPopulation (n + 1) ω : ℝ) ∂P := hnextHasSum'.tsum_eq.symm
    _ = ∑' z, (∫ ω in A z,
          (galtonWatsonPopulation n ω : ℝ) ∂P) * (∫ k, (k : ℝ) ∂μ) :=
        tsum_congr hFiberEq
    _ = (∫ ω, (galtonWatsonPopulation n ω : ℝ) ∂P) * (∫ k, (k : ℝ) ∂μ) :=
        (hZnHasSum'.mul_right _).tsum_eq

theorem galtonWatson_population_integrable
    (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun k : ℕ => (k : ℝ)) μ) :
    ∀ n, Integrable (fun ω : GaltonWatsonOffspringArray =>
      (galtonWatsonPopulation n ω : ℝ)) (galtonWatsonOffspringArrayLaw μ) := by
  letI : IsProbabilityMeasure (galtonWatsonOffspringArrayLaw μ) :=
    galtonWatson_arrayLaw_probability μ
  intro n
  induction n with
  | zero =>
      have hconst : (fun ω : GaltonWatsonOffspringArray =>
          (galtonWatsonPopulation 0 ω : ℝ)) = fun _ => (1 : ℝ) := by
        funext ω
        simp [galtonWatsonPopulation]
      rw [hconst]
      exact integrable_const _
  | succ n ih =>
      exact galtonWatson_next_population_integrable_of_current μ hμ n ih

theorem galtonWatson_population_mean_recurrence
    (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun k : ℕ => (k : ℝ)) μ) (n : ℕ) :
    (∫ ω, (galtonWatsonPopulation (n + 1) ω : ℝ)
      ∂galtonWatsonOffspringArrayLaw μ) =
      (∫ ω, (galtonWatsonPopulation n ω : ℝ)
        ∂galtonWatsonOffspringArrayLaw μ) * (∫ k, (k : ℝ) ∂μ) := by
  exact galtonWatson_next_population_mean_of_current μ hμ n
    (galtonWatson_population_integrable μ hμ n)

end ProSto.Conditioning
