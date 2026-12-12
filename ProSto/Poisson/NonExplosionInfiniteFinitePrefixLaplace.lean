import ProSto.Poisson.NonExplosionClockLaplaceConditioning
import ProSto.Poisson.NonExplosionInfiniteClockMeasurability
import Mathlib.MeasureTheory.Measure.Prod
import ProSto.Poisson.ExponentialFiniteExpectation

/-!
# Finite-prefix Laplace transform on the infinite clock product

Source: `ch-poisson.tex:1519–1533`. The infinite embedded path is projected to
its first `n+1` states; the clock array is retained unchanged. Its pushforward
law is exactly the finite-history product law, and its selected waits agree
with the finite model's occurrence-ranked waits. The finite-history Laplace
calculation is therefore transported to the infinite product for every
embedded-path law. It also proves the exact ENNReal `hFinitePrefix` identity, using the
nonnegativity of all array coordinates almost surely to justify the source
sum, `toReal`, and `ofReal` conversions. The Markov-chain realization of
`pathLaw` remains a separate step.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace ProSto.Poisson

/-- The first `n+1` states of an infinite embedded path. -/
def nonExplosionPathPrefix {S : Type*} (n : ℕ) (z : ℕ → S) : Fin (n + 1) → S :=
  fun k => z k.val

private theorem nonExplosionOccurrenceRank_prefix
    {S : Type*} {n : ℕ}
    (z : ℕ → S) (k : Fin (n + 1)) :
    nonExplosionOccurrenceRank (nonExplosionPathPrefix n z) k =
      nonExplosionInfiniteOccurrenceRank z k.val := by
  classical
  let A : Finset (Fin (n + 1)) := Finset.univ.filter fun j =>
    j.val ≤ k.val ∧ z j.val = z k.val
  let B : Finset ℕ := (Finset.range (k.val + 1)).filter fun j =>
    z j = z k.val
  have hcard : A.card = B.card := by
    apply Finset.card_bij (fun i _ => i.val)
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨_, hle, hstate⟩
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hstate⟩
    · intro i hi j hj heq
      exact Fin.ext heq
    · intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hjrange, hstate⟩
      have hjlt := Finset.mem_range.mp hjrange
      refine ⟨⟨j, lt_of_le_of_lt (Nat.le_of_lt_succ hjlt) k.isLt⟩, ?_, rfl⟩
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, Nat.le_of_lt_succ hjlt, hstate⟩
  have hA : nonExplosionOccurrenceRank (nonExplosionPathPrefix n z) k = A.card := by
    change ((Finset.univ.filter fun j : Fin (n + 1) =>
      j.val ≤ k.val ∧ nonExplosionPathPrefix n z j =
        nonExplosionPathPrefix n z k)).card = A.card
    simpa [A, nonExplosionPathPrefix]
  change A.card = B.card
  exact hcard

private theorem nonExplosionPathPrefix_measurable
    {S : Type*} [MeasurableSpace S] {n : ℕ} :
    Measurable (nonExplosionPathPrefix (S := S) n) := by
  apply measurable_pi_iff.mpr
  intro k
  exact measurable_pi_apply k.val

private def nonExplosionInfinitePrefixMap
    {S : Type*} [MeasurableSpace S] (n : ℕ) :
    nonExplosionInfiniteClockSpace S → nonExplosionClockHistorySpace S n :=
  fun ω => (nonExplosionPathPrefix n ω.1, ω.2)

private theorem nonExplosionInfinitePrefixMap_measurable
    {S : Type*} [MeasurableSpace S] {n : ℕ} :
    Measurable (nonExplosionInfinitePrefixMap (S := S) n) := by
  exact (nonExplosionPathPrefix_measurable (S := S) (n := n)).comp
    measurable_fst |>.prodMk measurable_snd

/-- Exact law of the finite prefix and unchanged clock array: mapping the
infinite product gives the finite-history product used by the preceding
conditional-Laplace theorem. -/
theorem nonExplosionInfinite_prefixMap_law
    {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S] [Countable S]
    (pathLaw : Measure (ℕ → S)) [IsProbabilityMeasure pathLaw]
    (rate : S → ℝ) (hrate : ∀ z, 0 < rate z) (n : ℕ) :
    (nonExplosionInfiniteClockMeasure pathLaw rate).map
      (nonExplosionInfinitePrefixMap (S := S) n) =
      nonExplosionHistoryClockMeasure
        (pathLaw.map (nonExplosionPathPrefix (S := S) n)) rate := by
  let μC := nonExplosionClockProductMeasure rate
  let : ∀ q : S × ℕ, IsProbabilityMeasure (expMeasure (rate q.1)) :=
    fun q => isProbabilityMeasure_expMeasure (hrate q.1)
  have : IsProbabilityMeasure μC := by
    refine ⟨?_⟩
    simp [μC, nonExplosionClockProductMeasure, Measure.infinitePi_eq_pi]
  have : SFinite pathLaw := inferInstance
  have : SFinite μC := inferInstance
  change (pathLaw.prod μC).map
      (Prod.map (nonExplosionPathPrefix (S := S) n) id) =
    (pathLaw.map (nonExplosionPathPrefix (S := S) n)).prod μC
  rw [← Measure.map_prod_map pathLaw μC
    (nonExplosionPathPrefix_measurable (S := S) (n := n)) measurable_id]
  simp [μC]

/-- Under the independent exponential array law, every clock coordinate is
nonnegative almost surely. Countability of the state space makes the whole
array nonnegative on one common full-measure set. -/
private theorem nonExplosionClockArray_nonnegative_ae
    {S : Type*} [MeasurableSpace S] [Countable S]
    (rate : S → ℝ) (hrate : ∀ z, 0 < rate z) :
    ∀ᵐ clocks ∂(nonExplosionClockProductMeasure rate),
      ∀ q : S × ℕ, 0 ≤ clocks q := by
  classical
  let : ∀ q : S × ℕ, IsProbabilityMeasure (expMeasure (rate q.1)) :=
    fun q => isProbabilityMeasure_expMeasure (hrate q.1)
  apply ae_all_iff.mpr
  intro q
  have hLaw : HasLaw (fun clocks : S × ℕ → ℝ => clocks q)
      (expMeasure (rate q.1)) (nonExplosionClockProductMeasure rate) := by
    refine ⟨(measurable_pi_apply q).aemeasurable, ?_⟩
    exact Measure.infinitePi_map_eval (fun q : S × ℕ => expMeasure (rate q.1)) q
  exact exponential_law_nonnegative_ae
    (nonExplosionClockProductMeasure rate) (fun clocks => clocks q)
    (rate q.1) hLaw

/-- On the infinite product, the selected wait after step `k` is the same
clock as the finite model selects from the projected prefix. -/
theorem nonExplosionInfinite_wait_eq_prefix_wait
    {S : Type*} [MeasurableSpace S] {n : ℕ}
    (ω : nonExplosionInfiniteClockSpace S) (k : Fin (n + 1)) :
    nonExplosionInfiniteClockWait ω k.val =
      nonExplosionPathClockWaitVector (S := S) (n := n) (rate := fun _ => 1)
        (nonExplosionInfinitePrefixMap (S := S) n ω) k := by
  simp [nonExplosionInfiniteClockWait, nonExplosionInfinitePrefixMap,
    nonExplosionPathClockWaitVector, nonExplosionInfiniteClockCoordinate,
    nonExplosionClockCoordinate, nonExplosionPathPrefix,
    nonExplosionOccurrenceRank_prefix]

/-- The source finite-prefix real Laplace identity holds on the infinite
path × clocks product for any probability law of the embedded path. The proof
maps to the exact finite-history product, applies the audited finite-history
identity, then transports the integrals back. -/
theorem nonExplosionInfinite_finitePrefix_realLaplace
    {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S] [Countable S]
    (pathLaw : Measure (ℕ → S)) [IsProbabilityMeasure pathLaw]
    (rate : S → ℝ) (hrate : ∀ z, 0 < rate z)
    (θ : ℝ) (hθ : 0 < θ) (n : ℕ) :
    ∫ ω : nonExplosionInfiniteClockSpace S,
        Real.exp (-θ * ∑ k : Fin (n + 1),
          nonExplosionInfiniteClockWait ω k.val)
        ∂(nonExplosionInfiniteClockMeasure pathLaw rate) =
    ∫ ω : nonExplosionInfiniteClockSpace S,
        ∏ k : Fin (n + 1), (1 + θ / rate (ω.1 k.val))⁻¹
        ∂(nonExplosionInfiniteClockMeasure pathLaw rate) := by
  classical
  let μI := nonExplosionInfiniteClockMeasure pathLaw rate
  let μF := nonExplosionHistoryClockMeasure
    (pathLaw.map (nonExplosionPathPrefix (S := S) n)) rate
  let F : nonExplosionInfiniteClockSpace S → nonExplosionClockHistorySpace S n :=
    nonExplosionInfinitePrefixMap n
  let f : nonExplosionClockHistorySpace S n → ℝ := fun ω =>
    Real.exp (-θ * ∑ k : Fin (n + 1),
      nonExplosionPathClockWaitVector (S := S) (n := n) rate ω k)
  let g : nonExplosionClockHistorySpace S n → ℝ := fun ω =>
    ∏ k : Fin (n + 1), (1 + θ / rate (ω.1 k))⁻¹
  have hμ : μI.map F = μF := by
    exact nonExplosionInfinite_prefixMap_law pathLaw rate hrate n
  have hUmeas : Measurable (nonExplosionPathClockWaitVector
      (S := S) (n := n) rate) := measurable_nonExplosionPathClockWaitVector rate
  have hfMeas : Measurable f := by
    dsimp [f]
    apply Real.measurable_exp.comp
    apply measurable_const.mul
    exact Finset.measurable_sum Finset.univ (fun k hk =>
      (measurable_pi_apply k).comp hUmeas)
  have hgMeas : Measurable g := by
    dsimp [g]
    apply Finset.measurable_prod
    intro k hk
    have hrateMeas : Measurable rate := measurable_of_countable rate
    have hRatePath : Measurable (fun ω : nonExplosionClockHistorySpace S n =>
        rate (ω.1 k)) :=
      hrateMeas.comp ((measurable_pi_apply k).comp measurable_fst)
    exact measurable_inv.comp
      (measurable_const.add (measurable_const.div hRatePath))
  have hfinite := (nonExplosion_clockPrefix_laplace_conditioning
    (S := S) (n := n) (pathLaw.map (nonExplosionPathPrefix (S := S) n))
    rate hrate θ hθ).2
  have hfmap : ∫ ω, f ω ∂μF = ∫ ω, f (F ω) ∂μI := by
    rw [← hμ]
    exact integral_map (nonExplosionInfinitePrefixMap_measurable.aemeasurable)
      hfMeas.aestronglyMeasurable
  have hgmap : ∫ ω, g ω ∂μF = ∫ ω, g (F ω) ∂μI := by
    rw [← hμ]
    exact integral_map (nonExplosionInfinitePrefixMap_measurable.aemeasurable)
      hgMeas.aestronglyMeasurable
  have hfComp : (fun ω => f (F ω)) = fun ω =>
      Real.exp (-θ * ∑ k : Fin (n + 1),
        nonExplosionInfiniteClockWait ω k.val) := by
    funext ω
    dsimp [f, F, nonExplosionInfinitePrefixMap]
    have hsum : (∑ k : Fin (n + 1),
        nonExplosionPathClockWaitVector (S := S) (n := n) rate (F ω) k) =
        ∑ k : Fin (n + 1), nonExplosionInfiniteClockWait ω k.val := by
      apply Finset.sum_congr rfl
      intro k hk
      simpa [nonExplosionPathClockWaitVector, F,
        nonExplosionInfinitePrefixMap] using
        (nonExplosionInfinite_wait_eq_prefix_wait (n := n) ω k).symm
    exact congrArg Real.exp (congrArg (fun x : ℝ => -θ * x) hsum)
  have hgComp : (fun ω => g (F ω)) = fun ω =>
      ∏ k : Fin (n + 1), (1 + θ / rate (ω.1 k.val))⁻¹ := by
    funext ω
    rfl
  calc
    _ = ∫ ω, f (F ω) ∂μI := by rw [hfComp]
    _ = ∫ ω, f ω ∂μF := hfmap.symm
    _ = ∫ ω, g ω ∂μF := by simpa [f, g, μF, nonExplosionHistoryClockMeasure] using hfinite
    _ = ∫ ω, g (F ω) ∂μI := hgmap
    _ = _ := by rw [hgComp]

/-- The finite-prefix ENNReal identity `hFinitePrefix` on the infinite
path × clock product. The real finite-history transform is transported by the
preceding theorem; the exponential clock laws then supply the required AE
nonnegativity to identify the source `ENNReal` sum and Laplace weight. -/
theorem nonExplosionInfinite_finitePrefix_laplace
    {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S] [Countable S]
    (pathLaw : Measure (ℕ → S)) [IsProbabilityMeasure pathLaw]
    (rate : S → ℝ) (hrate : ∀ z, 0 < rate z)
    (θ : ℝ) (hθ : 0 < θ) (n : ℕ) :
    ∫⁻ ω, nonExplosionLaplaceWeight θ
      (nonExplosionPartialTime
        (fun k ω => nonExplosionInfiniteClockHolding ω k) n ω)
      ∂(nonExplosionInfiniteClockMeasure pathLaw rate) =
    ∫⁻ ω, nonExplosionFiniteLaplaceProduct θ rate
      (fun k ω => ω.1 k) n ω ∂(nonExplosionInfiniteClockMeasure pathLaw rate) := by
  classical
  let μC := nonExplosionClockProductMeasure rate
  let μI := nonExplosionInfiniteClockMeasure pathLaw rate
  let : ∀ q : S × ℕ, IsProbabilityMeasure (expMeasure (rate q.1)) :=
    fun q => isProbabilityMeasure_expMeasure (hrate q.1)
  have : IsProbabilityMeasure μC := by
    refine ⟨?_⟩
    simp [μC, nonExplosionClockProductMeasure, Measure.infinitePi_eq_pi]
  have hμIprob : μI Set.univ = 1 := by
    rw [show μI = pathLaw.prod μC by rfl,
      ← Set.univ_prod_univ, Measure.prod_prod]
    simp
  have : IsProbabilityMeasure μI := ⟨hμIprob⟩
  have hClockAll := nonExplosionClockArray_nonnegative_ae rate hrate
  have hSecond : μI.map Prod.snd = μC := by
    dsimp [μI, nonExplosionInfiniteClockMeasure]
    rw [Measure.map_snd_prod]
    simp [μC]
  have hCoordNonneg (q : S × ℕ) : ∀ᵐ ω ∂μI, 0 ≤ ω.2 q := by
    have hset : MeasurableSet {c : S × ℕ → ℝ | 0 ≤ c q} :=
      measurableSet_Ici.preimage (measurable_pi_apply q)
    have hMapped : ∀ᵐ c ∂(μI.map Prod.snd), 0 ≤ c q := by
      simpa [hSecond] using (hClockAll.mono fun c hc => hc q)
    exact (MeasureTheory.ae_map_iff measurable_snd.aemeasurable hset).mp hMapped
  have hAllCoordinates : ∀ᵐ ω ∂μI, ∀ q : S × ℕ, 0 ≤ ω.2 q :=
    ae_all_iff.mpr hCoordNonneg
  have hWaitNonneg : ∀ᵐ ω ∂μI, ∀ k : Fin (n + 1),
      0 ≤ nonExplosionInfiniteClockWait ω k.val := by
    filter_upwards [hAllCoordinates] with ω hω
    intro k
    exact hω (nonExplosionInfiniteClockCoordinate ω.1 k.val)
  let F : nonExplosionInfiniteClockSpace S → ℝ := fun ω =>
    Real.exp (-θ * ∑ k : Fin (n + 1),
      nonExplosionInfiniteClockWait ω k.val)
  let G : nonExplosionInfiniteClockSpace S → ℝ := fun ω =>
    ∏ k : Fin (n + 1), (1 + θ / rate (ω.1 k.val))⁻¹
  have hFMeas : Measurable F := by
    dsimp [F]
    apply Real.measurable_exp.comp
    apply measurable_const.mul
    exact Finset.measurable_sum Finset.univ (fun (k : Fin (n + 1)) _ =>
      measurable_nonExplosionInfiniteClockWait k.val)
  have hGMeas : Measurable G := by
    dsimp [G]
    apply Finset.measurable_prod
    intro k hk
    have hrateMeas : Measurable rate := measurable_of_countable rate
    have hRatePath : Measurable (fun ω : nonExplosionInfiniteClockSpace S =>
        rate (ω.1 k.val)) :=
      hrateMeas.comp ((measurable_pi_apply k.val).comp measurable_fst)
    exact measurable_inv.comp
      (measurable_const.add (measurable_const.div hRatePath))
  have hFNonneg : 0 ≤ᵐ[μI] F := by
    exact ae_of_all _ fun _ => (Real.exp_pos _).le
  have hFBound : ∀ᵐ ω ∂μI, ‖F ω‖ ≤ 1 := by
    filter_upwards [hWaitNonneg] with ω hω
    have hsum : 0 ≤ ∑ k : Fin (n + 1),
        nonExplosionInfiniteClockWait ω k.val :=
      Finset.sum_nonneg fun k hk => hω k
    dsimp [F]
    change |Real.exp (-θ * ∑ k : Fin (n + 1),
      nonExplosionInfiniteClockWait ω k.val)| ≤ 1
    rw [abs_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    nlinarith
  have hFIntegrable : Integrable F μI := by
    apply Integrable.mono'
      (integrable_const (1 : ℝ) : Integrable (fun _ : nonExplosionInfiniteClockSpace S => (1 : ℝ)) μI)
      hFMeas.aestronglyMeasurable
    filter_upwards [hFBound] with ω hω
    simpa using hω
  have hFactorNonneg (ω : nonExplosionInfiniteClockSpace S)
      (k : Fin (n + 1)) :
      0 ≤ (1 + θ / rate (ω.1 k.val))⁻¹ := by
    apply inv_nonneg.mpr
    exact add_nonneg zero_le_one (div_nonneg hθ.le (hrate _).le)
  have hFactorLeOne (ω : nonExplosionInfiniteClockSpace S)
      (k : Fin (n + 1)) :
      (1 + θ / rate (ω.1 k.val))⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    have hquot : 0 ≤ θ / rate (ω.1 k.val) := div_nonneg hθ.le (hrate _).le
    linarith
  have hGBound (ω : nonExplosionInfiniteClockSpace S) : ‖G ω‖ ≤ 1 := by
    dsimp [G]
    change |∏ k : Fin (n + 1), (1 + θ / rate (ω.1 k.val))⁻¹| ≤ 1
    rw [abs_of_nonneg
      (Finset.prod_nonneg fun k hk => hFactorNonneg ω k)]
    exact Finset.prod_le_one₀
      (fun k hk => hFactorNonneg ω k)
      (fun k hk => hFactorLeOne ω k)
  have hGIntegrable : Integrable G μI := by
    apply Integrable.mono'
      (integrable_const (1 : ℝ) : Integrable (fun _ : nonExplosionInfiniteClockSpace S => (1 : ℝ)) μI)
      hGMeas.aestronglyMeasurable
    filter_upwards with ω
    simpa using hGBound ω
  have hPartial : ∀ᵐ ω ∂μI,
      nonExplosionPartialTime
        (fun k ω => nonExplosionInfiniteClockHolding ω k) n ω =
      ENNReal.ofReal (∑ k : Fin (n + 1),
        nonExplosionInfiniteClockWait ω k.val) := by
    filter_upwards [hWaitNonneg] with ω hω
    unfold nonExplosionPartialTime nonExplosionInfiniteClockHolding
    calc
      (∑ k ∈ Finset.range (n + 1),
          ENNReal.ofReal (nonExplosionInfiniteClockWait ω k)) =
        ENNReal.ofReal (∑ k ∈ Finset.range (n + 1),
          nonExplosionInfiniteClockWait ω k) := by
            symm
            apply ENNReal.ofReal_sum_of_nonneg
            intro k hk
            exact hω ⟨k, Finset.mem_range.mp hk⟩
      _ = ENNReal.ofReal (∑ k : Fin (n + 1),
          nonExplosionInfiniteClockWait ω k.val) := by
            congr 1
            exact (Fin.sum_univ_eq_sum_range
              (fun k : ℕ => nonExplosionInfiniteClockWait ω k) (n + 1)).symm
  have hLeftIntegrand : ∀ᵐ ω ∂μI,
      nonExplosionLaplaceWeight θ
        (nonExplosionPartialTime
          (fun k ω => nonExplosionInfiniteClockHolding ω k) n ω) =
      ENNReal.ofReal (F ω) := by
    filter_upwards [hPartial, hWaitNonneg] with ω htime hω
    have hsum : 0 ≤ ∑ k : Fin (n + 1),
        nonExplosionInfiniteClockWait ω k.val :=
      Finset.sum_nonneg fun k hk => hω k
    rw [htime]
    simp [nonExplosionLaplaceWeight, F, hsum]
  have hRightIntegrand (ω : nonExplosionInfiniteClockSpace S) :
      ENNReal.ofReal (G ω) =
        nonExplosionFiniteLaplaceProduct θ rate (fun k ω => ω.1 k) n ω := by
    dsimp [G, nonExplosionFiniteLaplaceProduct]
    rw [Fin.prod_univ_eq_prod_range
      (fun k : ℕ => (1 + θ / rate (ω.1 k))⁻¹) (n + 1)]
    rw [ENNReal.ofReal_prod_of_nonneg (s := Finset.range (n + 1))
      (f := fun k : ℕ => (1 + θ / rate (ω.1 k))⁻¹)
      (by intro k hk; apply inv_nonneg.mpr
          exact add_nonneg zero_le_one (div_nonneg hθ.le (hrate _).le))]
  have hReal := nonExplosionInfinite_finitePrefix_realLaplace
    pathLaw rate hrate θ hθ n
  calc
    _ = ∫⁻ ω, ENNReal.ofReal (F ω) ∂μI :=
      lintegral_congr_ae hLeftIntegrand
    _ = ENNReal.ofReal (∫ ω, F ω ∂μI) :=
      (ofReal_integral_eq_lintegral_ofReal hFIntegrable hFNonneg).symm
    _ = ENNReal.ofReal (∫ ω, G ω ∂μI) := by rw [hReal]
    _ = ∫⁻ ω, ENNReal.ofReal (G ω) ∂μI :=
      ofReal_integral_eq_lintegral_ofReal hGIntegrable
        (ae_of_all _ fun ω => le_of_lt (by
          dsimp [G]
          exact Finset.prod_pos fun k hk => inv_pos.mpr (by
            have hdiv : 0 < θ / rate (ω.1 k.val) := div_pos hθ (hrate _)
            linarith)))
    _ = _ := lintegral_congr_ae (ae_of_all _ hRightIntegrand)

end ProSto.Poisson
