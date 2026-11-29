import ProSto.Markov.SourceKakutaniDirichletClauses
import ProSto.Markov.AperiodicIndependentProductRecurrence
import Mathlib.Data.Matrix.Mul

/-! The killed transition matrix, survival and maximum estimate in the
active Dirichlet uniqueness proof, French Markov lines 1506–1518. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]

/-- A finite power of the actual interior submatrix applied to one is
the exact point-start probability of remaining before the boundary. -/
theorem dirichlet_killed_power_survival (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1)
    (D : Set E) (hD : D.Finite) :
    letI : Fintype D := hD.fintype
    letI : DecidableEq D := Classical.decEq _
    let Q : Matrix D D ℝ := fun x y => (K x y).toReal
    let B := sourceOuterBoundary K D
    ∀ (n : ℕ) (x : D), ((Q^n).mulVec (fun _ => 1)) x =
      ((homogeneousMarkovPathMeasure K hK x.val) {ω | (n : WithTop ℕ) < sourcePathFirstHit B ω}).toReal := by
  classical
  let : Fintype D := hD.fintype
  let : DecidableEq D := Classical.decEq _
  let Q : Matrix D D ℝ := fun x y => (K x y).toReal
  let B := sourceOuterBoundary K D
  let q := fun n (x : E) => 1 - finiteHittingRecurrence K B n x
  have step (n : ℕ) (x : D) : q (n+1) x = ∑ y : D, K x y * q n y := by
    rw [show q (n+1) x = _ from meanHittingSurvival_step K hK B n x (fun hb => hb.1 x.prop)]
    rw [← tsum_subtype_eq_of_support_subset (s:=D) (f:=fun y => K x y * q n y) (by
      intro y hy
      by_contra hn
      apply hy
      by_cases hb : y ∈ B
      · simp [q,finiteHittingRecurrence_onTarget K B n y hb]
      · change K x y * q n y = 0
        rw [sourceOuterBoundary_row_support K D x x.prop y (not_or.mpr ⟨hn,hb⟩),zero_mul])]
    exact tsum_fintype _
  have hp (n : ℕ) : (Q^n).mulVec (fun _ => 1) = fun x : D => (q n x).toReal := by
    induction n with
    | zero =>
      ext x
      simp [q,finiteHittingRecurrence_atZero,show x.val ∉ B from fun h => h.1 x.prop]
    | succ n ih =>
      rw [pow_succ',← Matrix.mulVec_mulVec,ih]
      ext x
      rw [step,ENNReal.toReal_sum]
      · simp [Matrix.mulVec,dotProduct,Q,ENNReal.toReal_mul]
      · intro y hy
        apply ENNReal.mul_ne_top
        · exact ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.le_tsum y.val).trans_eq (hK x))
        · exact ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  change ∀ (n : ℕ) (x : D), ((Q^n).mulVec (fun _ => 1)) x = _
  intro n x
  rw [congrFun (hp n) x]
  have he : {ω : ℕ → E | (n : WithTop ℕ) < sourcePathFirstHit B ω} = pathAvoidSet n B := by
    ext ω
    exact sourcePathFirstHit_survival B ω n
  rw [he,homogeneousMarkovPathMeasure_avoid_eq_one_sub_hittingRecurrence K hK B (Set.to_countable _).measurableSet]

/-- The killed matrix fixes every solution with zero boundary. Each iterate is
bounded by the global maximum multiplied by the actual survival probability.
Almost-sure exit makes this bound tend to zero. Applying the same bound to
the negative solution gives zero throughout the closure. -/
theorem dirichlet_killed_maximum_estimate (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1)
    (D : Set E) (hD : D.Finite) (hB : (sourceOuterBoundary K D).Finite)
    (hexit : ∀ x ∈ D, ∀ᵐ ω ∂homogeneousMarkovPathMeasure K hK x,
      sourcePathFirstHit (sourceOuterBoundary K D) ω < ⊤)
    (u : ↥(D ∪ sourceOuterBoundary K D) → ℝ) (hu : sourceDirichletSolution K D 0 u) :
    letI : Fintype D := hD.fintype
    letI : DecidableEq D := Classical.decEq _
    let Q : Matrix D D ℝ := fun x y => (K x y).toReal
    let v := fun x : D => u ⟨x,Or.inl x.prop⟩
    let p := fun (n : ℕ) (x : D) => ((homogeneousMarkovPathMeasure K hK x.val)
      {ω | (n : WithTop ℕ) < sourcePathFirstHit (sourceOuterBoundary K D) ω}).toReal
    (∀ n, (Q^n).mulVec v = v) ∧
      (∀ M : ℝ, (∀ y, u y ≤ M) → ∀ x : D,
        (∀ n, ((Q^n).mulVec v) x ≤ M * p n x) ∧
        Tendsto (fun n => M * p n x) atTop (𝓝 0) ∧ v x ≤ 0) ∧ u = 0 := by
  classical
  let : Fintype D := hD.fintype
  let : DecidableEq D := Classical.decEq _
  let Q : Matrix D D ℝ := fun x y => (K x y).toReal
  let A := D ∪ sourceOuterBoundary K D
  let v := fun x : D => u ⟨x,Or.inl x.prop⟩
  let f := sourceDirichletExtend A u
  obtain ⟨C,hC,hb⟩ := sourceDirichletExtend_bounded A (hD.union hB) u
  have hfu (y : A) : f y = u y := by simp [f,sourceDirichletExtend]
  have hzero (y : E) (hy : y ∉ D) : f y = 0 := by
    by_cases hA : y ∈ A
    · exact (hfu ⟨y,hA⟩).trans (hu.1 ⟨y,hA.resolve_left hy⟩)
    · simp [f,sourceDirichletExtend,hA]
  have hfixed : Q.mulVec v = v := by
    funext x
    have hi := hu.2 x x.prop
    change (∫ y, f y ∂transitionRowMeasure K x) = v x at hi
    let := transitionRowMeasure_isProbability K hK x
    have hint : Integrable f (transitionRowMeasure K x) := (integrable_const C).mono'
      (measurable_of_countable _).aestronglyMeasurable (ae_of_all _ hb)
    rw [integral_countable hint] at hi
    simp only [Measure.real,source_transitionRowMeasure_singleton,smul_eq_mul] at hi
    rw [←tsum_subtype_eq_of_support_subset (s:=D) (f:=fun y => (K x y).toReal * f y)
      (by intro y hy; by_contra hn; exact hy (by simp [hzero y hn])),tsum_fintype] at hi
    exact (Finset.sum_congr rfl (fun (y : D) _ => congrArg ((K x y).toReal * ·)
      (hfu ⟨y,Or.inl y.prop⟩).symm)).trans hi
  have fixed (n : ℕ) : (Q^n).mulVec v = v := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',← Matrix.mulVec_mulVec,ih,hfixed]
  have hnon (n : ℕ) (x y : D) : 0 ≤ (Q^n) x y := by
    induction n generalizing x y with
    | zero => simp [Matrix.one_apply]; split <;> norm_num
    | succ n ih =>
      rw [pow_succ',Matrix.mul_apply]
      exact Finset.sum_nonneg (fun z _ => mul_nonneg ENNReal.toReal_nonneg (ih z y))
  let p := fun (n : ℕ) (x : D) => ((homogeneousMarkovPathMeasure K hK x.val)
      {ω | (n : WithTop ℕ) < sourcePathFirstHit (sourceOuterBoundary K D) ω}).toReal
  have hsurv (n : ℕ) (x : D) : ((Q^n).mulVec (fun _ => 1)) x = p n x :=
    dirichlet_killed_power_survival K hK D hD n x
  have hlim (x : D) : Tendsto (fun n => p n x) atTop (𝓝 0) :=
    coupling_stoppingTime_survival_tendsto_zero _ (sourceMarkovProcessFiltration (absorptionSourceProcess K hK x.val))
      _ (sourceMarkovProcess_firstHit_stopping (absorptionSourceProcess K hK x.val) _) (hexit x x.prop)
  have bound (w : D → ℝ) (M : ℝ) (hm : ∀ y, w y ≤ M) (n : ℕ) (x : D) :
      ((Q^n).mulVec w) x ≤ M * p n x := by
    rw [← hsurv]
    simp only [Matrix.mulVec,dotProduct,mul_one,Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ => (mul_le_mul_of_nonneg_left (hm y) (hnon n x y)).trans_eq (mul_comm _ _)
  have lim (M : ℝ) (x : D) : Tendsto (fun n => M*p n x) atTop (𝓝 0) := by
    simpa using (hlim x).const_mul M
  refine ⟨fixed,fun M hM x => ⟨fun n => bound v M (fun y => hM _) n x,lim M x,
    le_of_tendsto_of_tendsto tendsto_const_nhds (lim M x) (Eventually.of_forall fun n =>
      (congrFun (fixed n) x).symm.le.trans (bound v M (fun y => hM _) n x))⟩,?_⟩
  funext y
  rcases y.prop with hy | hy
  · let x : D := ⟨y.val,hy⟩
    have hbound (z : D) : |v z| ≤ C := by
      have hh : ‖f z.val‖ ≤ C := hb z.val
      rw [hfu ⟨z,Or.inl z.prop⟩] at hh
      exact hh
    have h1 : ∀ n, v x ≤ C*p n x := fun n => (congrFun (fixed n) x).symm.le.trans
      (bound v C (fun z => (abs_le.mp (hbound z)).2) n x)
    have h2 : ∀ n, -v x ≤ C*p n x := by
      intro n
      have hh := bound (-v) C (fun z => neg_le.mp (abs_le.mp (hbound z)).1) n x
      simpa [Matrix.mulVec_neg,fixed] using hh
    have hup := le_of_tendsto_of_tendsto tendsto_const_nhds (lim C x) (Eventually.of_forall h1)
    have hlo := le_of_tendsto_of_tendsto tendsto_const_nhds (lim C x) (Eventually.of_forall h2)
    exact le_antisymm hup (neg_nonpos.mp hlo)
  · exact hu.1 ⟨_,hy⟩

/-- Linearity reduces uniqueness to zero boundary data. On the finite
closure both extrema exist; a boundary maximizer has value zero, and an
interior maximizer is bounded by zero using the killed power estimate. -/
theorem dirichlet_maximum_principle_uniqueness (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1)
    (D : Set E) (hD : D.Finite) (hn : D.Nonempty) (hB : (sourceOuterBoundary K D).Finite)
    (hexit : ∀ x ∈ D, ∀ᵐ ω ∂homogeneousMarkovPathMeasure K hK x,
      sourcePathFirstHit (sourceOuterBoundary K D) ω < ⊤) :
    let B := sourceOuterBoundary K D
    let A := D ∪ B
    sourceDirichletSolution K D 0 (0 : ↥A → ℝ) ∧
    (∀ (g : B → ℝ) (f h : ↥A → ℝ), sourceDirichletSolution K D g f →
      sourceDirichletSolution K D g h → sourceDirichletSolution K D 0 (f-h) ∧ f=h) ∧
    ∀ u : ↥A → ℝ, sourceDirichletSolution K D 0 u → sourceDirichletSolution K D 0 (-u) ∧
      ∃ a b : ↥A, (∀ y, u a ≤ u y ∧ u y ≤ u b) ∧
        (b.val ∈ B → u b = 0) ∧ (b.val ∈ D → u b ≤ 0) ∧
        (∀ y, -u y ≤ -u a) ∧ -u a ≤ 0 ∧ u = 0 := by
  classical
  intro B A
  have hsol : sourceDirichletSolution K D 0 (0 : ↥A → ℝ) := by
    constructor
    · intro y; rfl
    · intro y hy
      have he : sourceDirichletExtend A (0 : ↥A → ℝ) = 0 := by funext z; simp [sourceDirichletExtend]
      change (∫ z, sourceDirichletExtend A 0 z ∂transitionRowMeasure K y) = 0
      simp [he]
  have sub (g : B → ℝ) (f h : ↥A → ℝ) (hf : sourceDirichletSolution K D g f)
      (hh : sourceDirichletSolution K D g h) : sourceDirichletSolution K D 0 (f-h) := by
    constructor
    · intro y
      change f _ - h _ = 0
      rw [hf.1 y,hh.1 y,sub_self]
    · intro x hx
      let := transitionRowMeasure_isProbability K hK x
      have integ (a : ↥A → ℝ) : Integrable (sourceDirichletExtend A a) (transitionRowMeasure K x) := by
        obtain ⟨C,_,hc⟩ := sourceDirichletExtend_bounded A (hD.union hB) a
        exact (integrable_const C).mono' (measurable_of_countable _).aestronglyMeasurable (ae_of_all _ hc)
      have he : sourceDirichletExtend A (f-h) = sourceDirichletExtend A f - sourceDirichletExtend A h := by
        funext z
        by_cases hz : z ∈ A <;> simp [sourceDirichletExtend,hz]
      change (∫ y, sourceDirichletExtend A (f-h) y ∂transitionRowMeasure K x) = f _ - h _
      rw [he]
      exact (integral_sub (integ f) (integ h)).trans (congrArg₂ (· - ·) (hf.2 x hx) (hh.2 x hx))
  have zero (a : ↥A → ℝ) (ha : sourceDirichletSolution K D 0 a) : a = 0 :=
    (dirichlet_killed_maximum_estimate K hK D hD hB hexit a ha).2.2
  refine ⟨hsol,fun g f h hf hh => ⟨sub g f h hf hh,sub_eq_zero.mp (zero _ (sub g f h hf hh))⟩,?_⟩
  intro u hu
  obtain ⟨z,hz⟩ := hn
  let : Nonempty ↥A := ⟨⟨z,Or.inl hz⟩⟩
  let : Fintype ↥A := (hD.union hB).fintype
  obtain ⟨a,_,ha⟩ := Finset.univ.exists_min_image u Finset.univ_nonempty
  obtain ⟨b,_,hb⟩ := Finset.univ.exists_max_image u Finset.univ_nonempty
  have hneg : sourceDirichletSolution K D 0 (-u) := by simpa using sub 0 0 u hsol hu
  have hlo := zero (-u) hneg
  refine ⟨hneg,a,b,fun y => ⟨ha _ (Finset.mem_univ _),hb _ (Finset.mem_univ _)⟩,
    fun h => hu.1 ⟨_,h⟩,fun h => ?_,fun y => neg_le_neg (ha y (Finset.mem_univ _)),
    (congrFun hlo a).le,zero u hu⟩
  exact ((dirichlet_killed_maximum_estimate K hK D hD hB hexit u hu).2.1 (u b)
    (fun y => hb y (Finset.mem_univ _)) ⟨b.val,h⟩).2.2

end ProSto.Markov
