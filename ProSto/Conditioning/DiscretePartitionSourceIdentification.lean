import ProSto.Conditioning.DiscreteConditionalCandidate

/-! Source partition identification, ch-conditionnement.tex205–223. The actual
atom-index comap is derived to be exactly sigma(B_n), including the residual
cell. No equality of these sigma algebras is assumed. Empty atoms are allowed. -/
open MeasureTheory Set
namespace ProSto.Conditioning

theorem discreteAtomIndex_eq_some_iff
    {Ω : Type*} (B : ℕ → Set Ω) (hD : Pairwise fun i j => Disjoint (B i) (B j))
    (ω : Ω) (n : ℕ) : discreteAtomIndex B ω = some n ↔ ω ∈ B n := by
  classical
  unfold discreteAtomIndex
  split_ifs with h
  · constructor
    · intro he
      have hn : Nat.find h = n := Option.some.inj he
      exact hn ▸ Nat.find_spec h
    · intro hn
      have hh : Nat.find h = n := by
        by_contra hne
        exact Set.disjoint_left.mp (hD hne) (Nat.find_spec h) hn
      exact congrArg some hh
  · simp only [false_iff]
    exact fun hn => h ⟨n,hn⟩

theorem discreteAtomIndex_eq_none_iff
    {Ω : Type*} (B : ℕ → Set Ω) (ω : Ω) :
    discreteAtomIndex B ω = none ↔ ω ∉ ⋃ n, B n := by
  classical
  simp only [discreteAtomIndex]
  split_ifs with h
  · simp only [false_iff]
    simpa only [Set.mem_iUnion,not_not] using h
  · simp only [true_iff, Set.mem_iUnion]
    exact h

theorem partitionSigma_discreteAtomIndex_eq_generateFrom
    {Ω : Type*} (B : ℕ → Set Ω) (hD : Pairwise fun i j => Disjoint (B i) (B j)) :
    partitionSigma (discreteAtomIndex B) = MeasurableSpace.generateFrom (Set.range B) := by
  have hs (n : ℕ) : (discreteAtomIndex B) ⁻¹' {some n} = B n := by
    ext ω
    exact discreteAtomIndex_eq_some_iff B hD ω n
  have hn : (discreteAtomIndex B) ⁻¹' {none} = (⋃ n, B n)ᶜ := by
    ext ω
    exact discreteAtomIndex_eq_none_iff B ω
  apply le_antisymm
  · intro A hA
    obtain ⟨I,_,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
    have hb (n : ℕ) : MeasurableSet[MeasurableSpace.generateFrom (Set.range B)] (B n) :=
      MeasurableSpace.measurableSet_generateFrom (show B n ∈ Set.range B from ⟨n,rfl⟩)
    have hf : ∀ i : Option ℕ, MeasurableSet[MeasurableSpace.generateFrom (Set.range B)]
        ((discreteAtomIndex B) ⁻¹' {i}) := by
      intro i
      cases i with
      | none => rw [hn]; exact (MeasurableSet.iUnion hb).compl
      | some n => rw [hs]; exact hb n
    have he : discreteAtomIndex B ⁻¹' I = ⋃ i ∈ I, discreteAtomIndex B ⁻¹' {i} := by
      ext ω
      simp
    rw [he]
    exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hf i
  · apply MeasurableSpace.generateFrom_le
    rintro A ⟨n,rfl⟩
    rw [← hs n]
    exact MeasurableSpace.measurableSet_comap.mpr ⟨{some n}, trivial, rfl⟩

theorem condisc_generated_partition_source_theorem
    {Ω : Type*} (B : ℕ → Set Ω) (hD : Pairwise fun i j => Disjoint (B i) (B j))
    (Y : Ω → ℝ) :
    Measurable[MeasurableSpace.generateFrom (Set.range B)] Y ↔
      (∀ n x y, x ∈ B n → y ∈ B n → Y x = Y y) ∧
      (∀ x y, x ∉ ⋃ n, B n → y ∉ ⋃ n, B n → Y x = Y y) := by
  rw [← partitionSigma_discreteAtomIndex_eq_generateFrom B hD,
    measurable_iff_constant_on_partition_atoms]
  constructor
  · intro h
    constructor
    · intro n x y hx hy
      exact h x y ((discreteAtomIndex_eq_some_iff B hD x n).mpr hx |>.trans
        ((discreteAtomIndex_eq_some_iff B hD y n).mpr hy).symm)
    · intro x y hx hy
      exact h x y ((discreteAtomIndex_eq_none_iff B x).mpr hx |>.trans
        ((discreteAtomIndex_eq_none_iff B y).mpr hy).symm)
  · rintro ⟨h,hres⟩ x y he
    cases hx : discreteAtomIndex B x with
    | none =>
      exact hres x y ((discreteAtomIndex_eq_none_iff B x).mp hx)
        ((discreteAtomIndex_eq_none_iff B y).mp (he.symm.trans hx))
    | some n =>
      exact h n x y ((discreteAtomIndex_eq_some_iff B hD x n).mp hx)
        ((discreteAtomIndex_eq_some_iff B hD y n).mp (he.symm.trans hx))

/-- The actual source prose consequence: every measurable real variable for
this generated discrete sigma algebra has countable range, including its
single residual-cell value. No a.s. replacement is made. -/
theorem condisc_generated_partition_countable_range
    {Ω : Type*} (B : ℕ → Set Ω) (hD : Pairwise fun i j => Disjoint (B i) (B j))
    (Y : Ω → ℝ) (hY : Measurable[MeasurableSpace.generateFrom (Set.range B)] Y) :
    (Set.range Y).Countable := by
  classical
  have hm : Measurable[partitionSigma (discreteAtomIndex B)] Y := by
    rwa [partitionSigma_discreteAtomIndex_eq_generateFrom B hD]
  have hc := (measurable_iff_constant_on_partition_atoms (discreteAtomIndex B) Y).mp hm
  let f : Option ℕ → ℝ := fun i => if h : ∃ ω, discreteAtomIndex B ω = i then Y h.choose else 0
  have he (ω : Ω) : f (discreteAtomIndex B ω) = Y ω := by
    have h : ∃ x, discreteAtomIndex B x = discreteAtomIndex B ω := ⟨ω,rfl⟩
    dsimp only [f]
    rw [dite_eq_left h]
    exact hc _ _ h.choose_spec
  apply (Set.countable_range f).mono
  rintro _ ⟨ω,rfl⟩
  exact ⟨discreteAtomIndex B ω,he ω⟩

end ProSto.Conditioning
