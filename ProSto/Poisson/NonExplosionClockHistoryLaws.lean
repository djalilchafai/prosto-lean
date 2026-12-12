import ProSto.Poisson.NonExplosionHistoryRateProduct
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.HasLaw

/-!
# Exponential waiting times selected from independent state clocks

Source: `ch-poisson.tex:1430–1447`, used in the conditional calculation at
1519–1525. A finite embedded history selects clocks indexed by `(state,
occurrence rank)`. Distinct steps select distinct coordinates, even when a
state is revisited. The product-law calculation below derives the joint
exponential law and independence of the selected waits under conditioning on
any positive-mass history in the independent product construction.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace ProSto.Poisson

/-- The rank, starting at one, of state `z k` among its occurrences up to and
including step `k`. -/
noncomputable def nonExplosionOccurrenceRank {S : Type*} {n : ℕ}
    (z : Fin (n + 1) → S) (k : Fin (n + 1)) : ℕ :=
  by
    classical
    exact (Finset.univ.filter fun j : Fin (n + 1) =>
      j.val ≤ k.val ∧ z j = z k).card

/-- The source clock used by step `k`: state and its occurrence rank. -/
def nonExplosionClockCoordinate {S : Type*} {n : ℕ}
    (z : Fin (n + 1) → S) (k : Fin (n + 1)) : S × ℕ :=
  (z k, nonExplosionOccurrenceRank z k)

private theorem nonExplosionClockCoordinate_injective
    {S : Type*} {n : ℕ} (z : Fin (n + 1) → S) :
    Function.Injective (nonExplosionClockCoordinate z) := by
  classical
  intro k l h
  have hstate : z k = z l := congrArg Prod.fst h
  have hrank : nonExplosionOccurrenceRank z k =
      nonExplosionOccurrenceRank z l := congrArg Prod.snd h
  by_contra hkl
  rcases lt_or_gt_of_ne hkl with hkl | hkl
  · let A : Finset (Fin (n + 1)) := Finset.univ.filter fun j =>
      j.val ≤ k.val ∧ z j = z k
    let B : Finset (Fin (n + 1)) := Finset.univ.filter fun j =>
      j.val ≤ l.val ∧ z j = z l
    have hsub : A ⊂ B := by
      apply Finset.ssubset_iff_subset_ne.mpr
      constructor
      · intro j hj
        rcases Finset.mem_filter.mp hj with ⟨_, hjle, hjs⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjle.trans hkl.le,
          hjs.trans hstate⟩
      · intro heq
        have hlB : l ∈ B := by
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, rfl⟩
        have hlA : l ∈ A := by simpa [heq] using hlB
        rcases Finset.mem_filter.mp hlA with ⟨_, hlt, _⟩
        exact (not_le_of_gt hkl) hlt
    have hcard := Finset.card_lt_card hsub
    have hrank' : A.card = B.card := by
      simpa [A, B, nonExplosionOccurrenceRank] using hrank
    omega
  · let A : Finset (Fin (n + 1)) := Finset.univ.filter fun j =>
      j.val ≤ l.val ∧ z j = z l
    let B : Finset (Fin (n + 1)) := Finset.univ.filter fun j =>
      j.val ≤ k.val ∧ z j = z k
    have hsub : A ⊂ B := by
      apply Finset.ssubset_iff_subset_ne.mpr
      constructor
      · intro j hj
        rcases Finset.mem_filter.mp hj with ⟨_, hjle, hjs⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjle.trans hkl.le,
          hjs.trans hstate.symm⟩
      · intro heq
        have hkB : k ∈ B := by
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, rfl⟩
        have hkA : k ∈ A := by simpa [heq] using hkB
        rcases Finset.mem_filter.mp hkA with ⟨_, hlt, _⟩
        exact (not_le_of_gt hkl) hlt
    have hcard := Finset.card_lt_card hsub
    have hrank' : A.card = B.card := by
      simpa [A, B, nonExplosionOccurrenceRank] using hrank.symm
    omega

/-- The independent array of clocks `E⁽ᶻ⁾ᵣ`, with rate determined by state. -/
def nonExplosionClockProductMeasure {S : Type*}
    (rate : S → ℝ) : Measure (S × ℕ → ℝ) :=
  Measure.infinitePi (fun q : S × ℕ => expMeasure (rate q.1))

/-- Select from the clock array the next clock for each step of a fixed finite
embedded history. -/
def nonExplosionSelectedWaitVector {S : Type*} {n : ℕ}
    (z : Fin (n + 1) → S) (clocks : S × ℕ → ℝ) : Fin (n + 1) → ℝ :=
  fun k => clocks (nonExplosionClockCoordinate z k)

/-- The selected wait vector has the finite product of its source exponential
laws. This is the product-space calculation behind conditional independence
on a fixed history. -/
theorem nonExplosion_selectedWaitVector_hasLaw
    {S : Type*} [MeasurableSpace S] {n : ℕ}
    (rate : S → ℝ) (hrate : ∀ z, 0 < rate z)
    (z : Fin (n + 1) → S) :
    HasLaw (nonExplosionSelectedWaitVector z)
      (Measure.pi (fun k : Fin (n + 1) => expMeasure (rate (z k))))
      (nonExplosionClockProductMeasure rate) := by
  classical
  let : ∀ q : S × ℕ, IsProbabilityMeasure (expMeasure (rate q.1)) :=
    fun q => isProbabilityMeasure_expMeasure (hrate q.1)
  let : ∀ k : Fin (n + 1), IsProbabilityMeasure (expMeasure (rate (z k))) :=
    fun k => isProbabilityMeasure_expMeasure (hrate (z k))
  have hmap : (nonExplosionClockProductMeasure rate).map
      (nonExplosionSelectedWaitVector z) =
        Measure.pi (fun k : Fin (n + 1) => expMeasure (rate (z k))) := by
    unfold nonExplosionClockProductMeasure
    calc
      _ = Measure.infinitePi (fun k : Fin (n + 1) =>
          expMeasure (rate ((nonExplosionClockCoordinate z k).1))) :=
        Measure.map_infinitePi_infinitePi_of_inj
          (P := fun q : S × ℕ => expMeasure (rate q.1))
          (f := nonExplosionClockCoordinate z)
          (nonExplosionClockCoordinate_injective z)
      _ = Measure.pi (fun k : Fin (n + 1) => expMeasure (rate (z k))) := by
        rw [Measure.infinitePi_eq_pi]
        simp [nonExplosionClockCoordinate]
  refine ⟨?_, hmap⟩
  exact (measurable_pi_iff.mpr fun k =>
    measurable_pi_apply (nonExplosionClockCoordinate z k)).aemeasurable

/-- The selected coordinates are mutually independent under the clock
product measure. -/
theorem nonExplosion_selectedWaitVector_independent
    {S : Type*} [MeasurableSpace S] {n : ℕ}
    (rate : S → ℝ) (hrate : ∀ z, 0 < rate z)
    (z : Fin (n + 1) → S) :
    iIndepFun (fun k => fun clocks =>
      nonExplosionSelectedWaitVector z clocks k)
      (nonExplosionClockProductMeasure rate) := by
  classical
  let : ∀ q : S × ℕ, IsProbabilityMeasure (expMeasure (rate q.1)) :=
    fun q => isProbabilityMeasure_expMeasure (hrate q.1)
  let : ∀ k : Fin (n + 1), IsProbabilityMeasure (expMeasure (rate (z k))) :=
    fun k => isProbabilityMeasure_expMeasure (hrate (z k))
  rw [iIndepFun_iff]
  intro s A hA
  let B : Fin (n + 1) → Set ℝ := fun k => if hk : k ∈ s then
    Classical.choose (MeasurableSpace.measurableSet_comap.mp (hA k hk)) else ∅
  have hBmeas (k : Fin (n + 1)) (hk : k ∈ s) : MeasurableSet (B k) := by
    simp only [B, dite_eq_left hk]
    exact (Classical.choose_spec
      (MeasurableSpace.measurableSet_comap.mp (hA k hk))).1
  have hBeq (k : Fin (n + 1)) (hk : k ∈ s) :
      (fun clocks => nonExplosionSelectedWaitVector z clocks k) ⁻¹' B k = A k := by
    simp only [B, dite_eq_left hk]
    exact (Classical.choose_spec
      (MeasurableSpace.measurableSet_comap.mp (hA k hk))).2
  let D : Set (Fin (n + 1) → ℝ) := ⋂ k ∈ s, {x | x k ∈ B k}
  have hD : MeasurableSet D := by
    dsimp [D]
    apply MeasurableSet.iInter
    intro k
    apply MeasurableSet.iInter
    intro hk
    exact (hBmeas k hk).preimage (measurable_pi_apply k)
  have hpre : (⋂ k ∈ s, A k) =
      (nonExplosionSelectedWaitVector z) ⁻¹' D := by
    ext clocks
    simp only [Set.mem_iInter, Set.mem_preimage, D]
    change (∀ k ∈ s, clocks ∈ A k) ↔
      (∀ k ∈ s, nonExplosionSelectedWaitVector z clocks k ∈ B k)
    constructor
    · intro h k hk
      have hmem : clocks ∈ A k := h k hk
      have hpreimage : clocks ∈
          (fun c => nonExplosionSelectedWaitVector z c k) ⁻¹' B k := by
        rw [hBeq k hk]
        exact hmem
      exact hpreimage
    · intro h k hk
      have hmem : nonExplosionSelectedWaitVector z clocks k ∈ B k := h k hk
      have hpreimage : clocks ∈
          (fun c => nonExplosionSelectedWaitVector z c k) ⁻¹' B k := hmem
      rw [hBeq k hk] at hpreimage
      exact hpreimage
  have hselMeas : Measurable (nonExplosionSelectedWaitVector z) := by
    apply measurable_pi_iff.mpr
    intro k
    exact measurable_pi_apply (nonExplosionClockCoordinate z k)
  have hmap := (nonExplosion_selectedWaitVector_hasLaw rate hrate z).map_eq
  have hMarg (k : Fin (n + 1)) (hk : k ∈ s) :
      (nonExplosionClockProductMeasure rate) (A k) =
        expMeasure (rate (z k)) (B k) := by
    calc
      _ = (nonExplosionClockProductMeasure rate)
          ((fun clocks => nonExplosionSelectedWaitVector z clocks k) ⁻¹' B k) := by
        rw [hBeq k hk]
      _ = (nonExplosionClockProductMeasure rate)
          ((nonExplosionSelectedWaitVector z) ⁻¹' {x | x k ∈ B k}) := by
        congr 1
      _ = (Measure.pi (fun j : Fin (n + 1) => expMeasure (rate (z j))))
          {x | x k ∈ B k} := by
        rw [← Measure.map_apply hselMeas
          (show MeasurableSet {x : Fin (n + 1) → ℝ | x k ∈ B k} from
            (hBmeas k hk).preimage (measurable_pi_apply k)), hmap]
      _ = expMeasure (rate (z k)) (B k) := by
        change (Measure.pi (fun j : Fin (n + 1) => expMeasure (rate (z j))))
          ((fun x : Fin (n + 1) → ℝ => x k) ⁻¹' B k) = _
        rw [← Measure.map_apply (measurable_pi_apply k) (hBmeas k hk)]
        rw [Measure.pi_map_eval]
        simp
  calc
    _ = (nonExplosionClockProductMeasure rate)
          ((nonExplosionSelectedWaitVector z) ⁻¹' D) := by rw [hpre]
    _ = (Measure.pi (fun k : Fin (n + 1) => expMeasure (rate (z k)))) D := by
      rw [← Measure.map_apply hselMeas hD, hmap]
    _ = ∏ k ∈ s, expMeasure (rate (z k)) (B k) := by
      rw [show D = Set.univ.pi (fun k : Fin (n + 1) =>
        if k ∈ s then B k else Set.univ) by
          ext x
          simp [D]]
      rw [Measure.pi_pi]
      calc
        _ = ∏ k : Fin (n + 1),
            if k ∈ s then expMeasure (rate (z k)) (B k) else 1 := by
          apply Finset.prod_congr rfl
          intro k hk
          by_cases hks : k ∈ s <;> simp [hks]
        _ = ∏ k ∈ s, expMeasure (rate (z k)) (B k) := by
          change (∏ k ∈ Finset.univ,
            if k ∈ s then expMeasure (rate (z k)) (B k) else 1) = _
          rw [Finset.prod_ite]
          simp
    _ = ∏ k ∈ s, (nonExplosionClockProductMeasure rate) (A k) := by
      apply Finset.prod_congr rfl
      intro k hk
      exact (hMarg k hk).symm

/-- A joint product-law identity on a finite coordinate vector implies
independence of its coordinate random variables. -/
theorem nonExplosion_iIndepFun_of_jointLaw
    {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]
    (μ : Measure Ω) (X : Ω → ι → ℝ) (laws : ι → Measure ℝ)
    (hlaws : ∀ i, IsProbabilityMeasure (laws i))
    (hX : HasLaw X (Measure.pi laws) μ) :
    iIndepFun (fun i ω => X ω i) μ := by
  classical
  let : ∀ i, IsProbabilityMeasure (laws i) := hlaws
  rw [iIndepFun_iff]
  intro s A hA
  let B : ι → Set ℝ := fun i => if hi : i ∈ s then
    Classical.choose (MeasurableSpace.measurableSet_comap.mp (hA i hi)) else ∅
  have hBmeas (i : ι) (hi : i ∈ s) : MeasurableSet (B i) := by
    simp only [B, dite_eq_left hi]
    exact (Classical.choose_spec
      (MeasurableSpace.measurableSet_comap.mp (hA i hi))).1
  have hBeq (i : ι) (hi : i ∈ s) :
      (fun ω => X ω i) ⁻¹' B i = A i := by
    simp only [B, dite_eq_left hi]
    exact (Classical.choose_spec
      (MeasurableSpace.measurableSet_comap.mp (hA i hi))).2
  let D : Set (ι → ℝ) := ⋂ i ∈ s, {x | x i ∈ B i}
  have hD : MeasurableSet D := by
    dsimp [D]
    apply MeasurableSet.iInter
    intro i
    apply MeasurableSet.iInter
    intro hi
    exact (hBmeas i hi).preimage (measurable_pi_apply i)
  have hpre : (⋂ i ∈ s, A i) = X ⁻¹' D := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_preimage, D]
    constructor
    · intro h i hi
      have hmem : ω ∈ A i := h i hi
      have hp : ω ∈ (fun x => X x i) ⁻¹' B i := by rw [hBeq i hi]; exact hmem
      exact hp
    · intro h i hi
      have hp : X ω i ∈ B i := h i hi
      have hp' : ω ∈ (fun x => X x i) ⁻¹' B i := hp
      rw [hBeq i hi] at hp'
      exact hp'
  have hMarg (i : ι) (hi : i ∈ s) : μ (A i) = laws i (B i) := by
    have hCylinder : MeasurableSet {x : ι → ℝ | x i ∈ B i} :=
      (hBmeas i hi).preimage (measurable_pi_apply i)
    have hMap := Measure.map_apply_of_aemeasurable hX.aemeasurable hCylinder
    calc
      μ (A i) = μ ((fun ω => X ω i) ⁻¹' B i) := by rw [hBeq i hi]
      _ = μ (X ⁻¹' {x : ι → ℝ | x i ∈ B i}) := by
        congr 1
      _ = (Measure.map X μ) {x | x i ∈ B i} := hMap.symm
      _ = (Measure.pi laws) {x | x i ∈ B i} := by rw [hX.map_eq]
      _ = laws i (B i) := by
        change (Measure.pi laws) ((fun x : ι → ℝ => x i) ⁻¹' B i) = _
        rw [← Measure.map_apply (measurable_pi_apply i) (hBmeas i hi)]
        rw [Measure.pi_map_eval]
        simp
  have hPiD : (Measure.pi laws) D = ∏ i ∈ s, laws i (B i) := by
    rw [show D = Set.univ.pi (fun i : ι =>
      if i ∈ s then B i else Set.univ) by
        ext x
        simp [D]]
    rw [Measure.pi_pi]
    calc
      _ = ∏ i : ι, if i ∈ s then laws i (B i) else 1 := by
        apply Finset.prod_congr rfl
        intro i hi
        by_cases his : i ∈ s <;> simp [his]
      _ = ∏ i ∈ s, laws i (B i) := by
        change (∏ i ∈ Finset.univ,
          if i ∈ s then laws i (B i) else 1) = _
        rw [Finset.prod_ite]
        simp
  calc
    μ (⋂ i ∈ s, A i) = (Measure.pi laws) D := by
      rw [hpre, ← Measure.map_apply_of_aemeasurable hX.aemeasurable hD,
        hX.map_eq]
    _ = ∏ i ∈ s, laws i (B i) := hPiD
    _ = ∏ i ∈ s, μ (A i) := by
      symm
      apply Finset.prod_congr rfl
      intro i hi
      exact hMarg i hi

/-- The finite-time source construction as a product of an arbitrary embedded
history law and the independent state-indexed clock array. -/
abbrev nonExplosionClockHistorySpace (S : Type*) [MeasurableSpace S] (n : ℕ) :=
  (Fin (n + 1) → S) × (S × ℕ → ℝ)

/-- The full finite-history product construction: an embedded-history vector
independent of the state-indexed exponential clock array. -/
noncomputable def nonExplosionHistoryClockMeasure
    {S : Type*} [MeasurableSpace S] {n : ℕ}
    (pathLaw : Measure (Fin (n + 1) → S))
    (rate : S → ℝ) : Measure (nonExplosionClockHistorySpace S n) :=
  pathLaw.prod (nonExplosionClockProductMeasure rate)

/-- The clock wait used at each step, with the rank determined by the path
prefix through that step. -/
def nonExplosionPathClockWaitVector
    {S : Type*} [MeasurableSpace S] {n : ℕ} (rate : S → ℝ)
    (ω : nonExplosionClockHistorySpace S n) : Fin (n + 1) → ℝ :=
  fun k => ω.2 (nonExplosionClockCoordinate ω.1 k)

private theorem measurable_clock_evaluation
    {I : Type*} [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] :
    Measurable (fun q : I × (I → ℝ) => q.2 q.1) := by
  apply measurable_of_isOpen
  intro s hs
  have hset : (fun q : I × (I → ℝ) => q.2 q.1) ⁻¹' s =
      ⋃ i : I, {q | q.1 = i} ∩ {q | q.2 i ∈ s} := by
    ext q
    simp
  rw [hset]
  apply MeasurableSet.iUnion
  intro i
  exact (measurableSet_eq_fun measurable_fst measurable_const).inter
    (hs.measurableSet.preimage ((measurable_pi_apply i).comp measurable_snd))

/-- The pathwise selected wait vector is measurable in the product model. -/
theorem measurable_nonExplosionPathClockWaitVector
    {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S] [Countable S]
    {n : ℕ} (rate : S → ℝ) :
    Measurable (nonExplosionPathClockWaitVector (S := S) (n := n) rate) := by
  apply measurable_pi_iff.mpr
  intro k
  let index : (Fin (n + 1) → S) → S × ℕ :=
    fun z => nonExplosionClockCoordinate z k
  have hindex : Measurable index := measurable_of_countable index
  exact (measurable_clock_evaluation.comp
    (Measurable.prodMk (hindex.comp measurable_fst) measurable_snd))

/-- Conditioning the independent path/clock product on a positive-mass finite
history leaves the selected waiting-time vector with the source product law.
The clocks are selected by the injective state/occurrence-rank coordinates;
no conditional law or independence is assumed. -/
theorem nonExplosion_pathClockWaitVector_conditional_law
    {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S] [Countable S]
    {n : ℕ} (pathLaw : Measure (Fin (n + 1) → S))
    [IsProbabilityMeasure pathLaw] (rate : S → ℝ)
    (hrate : ∀ z, 0 < rate z) (z : Fin (n + 1) → S)
    (hz : pathLaw {z} ≠ 0) :
    HasLaw (nonExplosionPathClockWaitVector (S := S) (n := n) rate)
      (Measure.pi (fun k : Fin (n + 1) => expMeasure (rate (z k))))
      (finiteHistoryMeasure
        (nonExplosionHistoryClockMeasure pathLaw rate)
        {ω : nonExplosionClockHistorySpace S n | ω.1 = z}) ∧
    iIndepFun (fun k ω =>
      nonExplosionPathClockWaitVector (S := S) (n := n) rate ω k)
      (finiteHistoryMeasure
        (nonExplosionHistoryClockMeasure pathLaw rate)
        {ω : nonExplosionClockHistorySpace S n | ω.1 = z}) := by
  classical
  let : ∀ q : S × ℕ, IsProbabilityMeasure (expMeasure (rate q.1)) :=
    fun q => isProbabilityMeasure_expMeasure (hrate q.1)
  let : ∀ k : Fin (n + 1), IsProbabilityMeasure (expMeasure (rate (z k))) :=
    fun k => isProbabilityMeasure_expMeasure (hrate (z k))
  let μC := nonExplosionClockProductMeasure rate
  have : IsProbabilityMeasure μC :=
    ⟨by simp [μC, nonExplosionClockProductMeasure, Measure.infinitePi_eq_pi]⟩
  let μ := nonExplosionHistoryClockMeasure pathLaw rate
  have hμ : μ Set.univ = 1 := by
    rw [show μ = pathLaw.prod μC by rfl,
      ← Set.univ_prod_univ, Measure.prod_prod]
    simp
  have : IsProbabilityMeasure μ := ⟨hμ⟩
  let H : Set (nonExplosionClockHistorySpace S n) := {ω | ω.1 = z}
  have hHmeas : MeasurableSet H := by
    dsimp [H]
    exact measurableSet_eq_fun measurable_fst measurable_const
  have hH : μ H = pathLaw {z} := by
    rw [show μ = pathLaw.prod μC by rfl]
    rw [show H = ({z} : Set (Fin (n + 1) → S)) ×ˢ Set.univ by
      ext ω
      simp [H, Set.mem_prod]]
    rw [Measure.prod_prod]
    simp
  have hPathNorm : (pathLaw {z})⁻¹ * pathLaw {z} = 1 :=
    ENNReal.inv_mul_cancel hz (measure_ne_top pathLaw {z})
  have hHpos : μ H ≠ 0 := by rw [hH]; exact hz
  have hHtop : μ H ≠ ∞ := measure_ne_top μ H
  have hnorm : (μ H)⁻¹ * μ H = 1 := ENNReal.inv_mul_cancel hHpos hHtop
  have hUmeas : Measurable
      (nonExplosionPathClockWaitVector (S := S) (n := n) rate) :=
    measurable_nonExplosionPathClockWaitVector rate
  have hCmeas : Measurable (nonExplosionSelectedWaitVector z) := by
    apply measurable_pi_iff.mpr
    intro k
    exact measurable_pi_apply (nonExplosionClockCoordinate z k)
  have hFiberEvent (D : Set (Fin (n + 1) → ℝ)) :
      (nonExplosionPathClockWaitVector (S := S) (n := n) rate ⁻¹' D) ∩ H =
        ({z} : Set (Fin (n + 1) → S)) ×ˢ
          ((nonExplosionSelectedWaitVector z) ⁻¹' D) := by
    ext ω
    rcases ω with ⟨path, clocks⟩
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
      Set.mem_prod]
    constructor
    · rintro ⟨hD, hpath⟩
      change path = z at hpath
      subst path
      exact ⟨rfl, hD⟩
    · rintro ⟨rfl, hD⟩
      exact ⟨hD, rfl⟩
  have hmap : (Measure.map
      (nonExplosionPathClockWaitVector (S := S) (n := n) rate)
      (finiteHistoryMeasure μ H)) =
      Measure.pi (fun k : Fin (n + 1) => expMeasure (rate (z k))) := by
    apply Measure.ext
    intro D hD
    rw [Measure.map_apply hUmeas hD]
    change (finiteHistoryMeasure μ H)
      ((nonExplosionPathClockWaitVector (S := S) (n := n) rate) ⁻¹' D) = _
    rw [finiteHistoryMeasure, smul_apply, smul_eq_mul,
      Measure.restrict_apply (hUmeas hD)]
    rw [show ((nonExplosionPathClockWaitVector (S := S) (n := n) rate) ⁻¹' D) ∩ H =
      ({z} : Set (Fin (n + 1) → S)) ×ˢ
        ((nonExplosionSelectedWaitVector z) ⁻¹' D) by
          exact hFiberEvent D]
    rw [show μ ({z} ×ˢ ((nonExplosionSelectedWaitVector z) ⁻¹' D)) =
      pathLaw {z} * μC ((nonExplosionSelectedWaitVector z) ⁻¹' D) by
        rw [show μ = pathLaw.prod μC by rfl, Measure.prod_prod]]
    have hclockMap := (nonExplosion_selectedWaitVector_hasLaw rate hrate z).map_eq
    have hclock : μC ((nonExplosionSelectedWaitVector z) ⁻¹' D) =
        (Measure.pi (fun k : Fin (n + 1) => expMeasure (rate (z k)))) D := by
      rw [← Measure.map_apply hCmeas hD, hclockMap]
    rw [hH, ← hclock]
    rw [← mul_assoc, hPathNorm, one_mul]
  let hLaw : HasLaw (nonExplosionPathClockWaitVector (S := S) (n := n) rate)
      (Measure.pi (fun k : Fin (n + 1) => expMeasure (rate (z k))))
      (finiteHistoryMeasure μ H) := ⟨hUmeas.aemeasurable, hmap⟩
  refine ⟨hLaw, ?_⟩
  exact nonExplosion_iIndepFun_of_jointLaw (finiteHistoryMeasure μ H)
    (nonExplosionPathClockWaitVector (S := S) (n := n) rate)
    (fun k => expMeasure (rate (z k)))
    (fun k => isProbabilityMeasure_expMeasure (hrate (z k))) hLaw

end ProSto.Poisson
