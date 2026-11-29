import ProSto.Markov.SourceGraphNeighborWalk
import ProSto.Markov.SourceSemigroupIncrementWalk
import ProSto.Markov.SourceRandomRecursionMarkov
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! Census exhaustiveness item `cx-markov-a:L0464-L0467`, source
`ch-markov.tex` lines 466–467 (v2): "Les deux concepts peuvent se rejoindre
via le graphe de Cayley d'un groupe finiment engendré."

The two concepts are the random walk on a group with i.i.d. increments of
uniform law on a part `S` of the group (lines 455–459, project object
`semigroupWalkPosition` / `IsSemigroupIncrementWalk`, right multiplication
`X_{n+1} = X_n ε_{n+1}`) and the random walk on the vertices of a graph whose
row `P(x,·)` is uniform on the neighbours of `x` (lines 460–463, project object
`graphNeighborWalkRow`).

The Cayley graph of `(G,S)` has an edge between `x ≠ y` when `x⁻¹y ∈ S` or
`y⁻¹x ∈ S`. For a finite symmetric part `S` not containing the identity (the
usual convention making the Cayley graph a simple graph without loops), we
prove that it is locally finite, `|S|`-regular, connected as soon as `S`
generates `G` (finitely generated group), and that every realization of the
group walk with uniform increments on `S` is a Markov chain whose transition
kernel is exactly the uniform-neighbour kernel of the Cayley graph; in
particular for the project's canonical construction. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section
set_option linter.unusedSectionVars false
namespace ProSto.Markov

variable {G : Type*} [Group G] [DecidableEq G]

/-- The (undirected, loopless) Cayley graph of a group with respect to a finite part. -/
def censusCayleyGraph (S : Finset G) : SimpleGraph G :=
  SimpleGraph.fromRel (fun x y => x⁻¹ * y ∈ S)

theorem censusCayleyGraph_adj (S : Finset G) (x y : G) :
    (censusCayleyGraph S).Adj x y ↔ x ≠ y ∧ (x⁻¹ * y ∈ S ∨ y⁻¹ * x ∈ S) :=
  SimpleGraph.fromRel_adj _ _ _

instance censusCayleyGraph_decidableAdj (S : Finset G) :
    DecidableRel (censusCayleyGraph S).Adj := fun x y =>
  decidable_of_iff _ (censusCayleyGraph_adj S x y).symm

theorem censusCayleyGraph_neighborSet_finite (S : Finset G) (x : G) :
    ((censusCayleyGraph S).neighborSet x).Finite := by
  apply ((S ∪ S.image (·⁻¹)).image (x * ·)).finite_toSet.subset
  intro y hy
  obtain ⟨_, h⟩ := (censusCayleyGraph_adj S x y).mp hy
  simp only [Finset.coe_image, Finset.coe_union, mem_image, mem_union, Finset.mem_coe]
  refine ⟨x⁻¹ * y, ?_, by group⟩
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr ⟨y⁻¹ * x, h, by group⟩

noncomputable instance censusCayleyGraph_fintypeNeighbor (S : Finset G) (x : G) :
    Fintype ((censusCayleyGraph S).neighborSet x) :=
  (censusCayleyGraph_neighborSet_finite S x).fintype

/-- For a symmetric part without the identity, `x ~ y` iff `x⁻¹ y ∈ S`. -/
theorem censusCayleyGraph_adj_iff (S : Finset G) (hsymm : ∀ s ∈ S, s⁻¹ ∈ S)
    (h1 : (1 : G) ∉ S) (x y : G) : (censusCayleyGraph S).Adj x y ↔ x⁻¹ * y ∈ S := by
  rw [censusCayleyGraph_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · simpa using hsymm _ h
  · intro h
    refine ⟨?_, Or.inl h⟩
    rintro rfl
    exact h1 (by simpa using h)

/-- The neighbours of `x` are exactly the right translates `x s`, `s ∈ S`,
and the Cayley graph is `|S|`-regular. -/
theorem censusCayleyGraph_neighborFinset_degree (S : Finset G) (hsymm : ∀ s ∈ S, s⁻¹ ∈ S)
    (h1 : (1 : G) ∉ S) (x : G) :
    (censusCayleyGraph S).neighborFinset x = S.image (x * ·) ∧
      (censusCayleyGraph S).degree x = S.card := by
  have he : (censusCayleyGraph S).neighborFinset x = S.image (x * ·) := by
    ext y
    rw [SimpleGraph.mem_neighborFinset, censusCayleyGraph_adj_iff S hsymm h1, Finset.mem_image]
    constructor
    · intro h
      exact ⟨x⁻¹ * y, h, by group⟩
    · rintro ⟨s, hs, rfl⟩
      simpa using hs
  refine ⟨he, ?_⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, he]
  exact Finset.card_image_of_injective _ (mul_right_injective x)

/-- No vertex is isolated when `S` is nonempty. -/
theorem censusCayleyGraph_not_isolated (S : Finset G) (hS : S.Nonempty)
    (hsymm : ∀ s ∈ S, s⁻¹ ∈ S) (h1 : (1 : G) ∉ S) (x : G) :
    ¬ (censusCayleyGraph S).IsIsolated x := by
  obtain ⟨s, hs⟩ := hS
  intro hiso
  apply hiso (x * s)
  rw [censusCayleyGraph_adj_iff S hsymm h1]
  simpa using hs

/-- Left translations are graph homomorphisms of the Cayley graph. -/
def censusCayleyLeftMul (S : Finset G) (g : G) : censusCayleyGraph S →g censusCayleyGraph S where
  toFun := (g * ·)
  map_rel' := by
    intro a b h
    rw [censusCayleyGraph_adj] at h ⊢
    refine ⟨fun e => h.1 (mul_left_cancel e), ?_⟩
    simpa [mul_inv_rev, mul_assoc] using h.2

/-- Finitely generated case: if the finite part `S` generates `G`, the Cayley
graph is connected. -/
theorem censusCayleyGraph_connected (S : Finset G) (hgen : Subgroup.closure (S : Set G) = ⊤) :
    (censusCayleyGraph S).Connected := by
  have tr : ∀ (g a b : G), (censusCayleyGraph S).Reachable a b →
      (censusCayleyGraph S).Reachable (g * a) (g * b) :=
    fun g a b h => h.map (censusCayleyLeftMul S g)
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨1, fun g => ?_⟩
  have hg : g ∈ Subgroup.closure (S : Set G) := hgen ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem s hs =>
    by_cases h : s = 1
    · exact h ▸ SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable ((censusCayleyGraph_adj S 1 s).mpr
        ⟨fun e => h e.symm, Or.inl (by simpa using hs)⟩)
  | one => exact SimpleGraph.Reachable.refl _
  | mul x y _ _ hx hy =>
    exact hx.trans (by simpa using tr x 1 y hy)
  | inv x _ hx =>
    have := tr x⁻¹ 1 x hx
    simp only [mul_one, inv_mul_cancel] at this
    exact this.symm

section Walk

variable [MeasurableSpace G] [MeasurableSingletonClass G] [Countable G]

/-- Lines 466–467: for a finite symmetric part `S` without the identity, every
realization of the random walk on the group `X_{n+1} = X_n ε_{n+1}`, with
i.i.d. increments uniform on `S` independent of `X_0`, is a Markov chain
`CM(G, Loi(X₀), P)` whose kernel `P` is the random-walk kernel on the Cayley
graph: `P(x,·)` uniform on the neighbours of `x`, i.e. `P(x,y) = 1/|S|` if
`x⁻¹y ∈ S` and `0` otherwise. -/
theorem census_group_walk_is_cayley_graph_walk (S : Finset G) (hS : S.Nonempty)
    (hsymm : ∀ s ∈ S, s⁻¹ ∈ S) (h1 : (1 : G) ∉ S)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → G) (ε : ℕ → Ω → G) (hX0 : Measurable (X 0))
    (hε : ∀ n, Measurable (ε (n + 1)))
    (hrec : ∀ n ω, X (n + 1) ω = X n ω * ε (n + 1) ω)
    (hiid : iIndepFun (fun n => ε (n + 1)) P)
    (hlaw : ∀ n, HasLaw (ε (n + 1)) (PMF.uniformOfFinset S hS).toMeasure P)
    (h0 : IndepFun (X 0) (fun ω n => ε (n + 1) ω) P) :
    ∃ M : SourceMarkovProcess Ω G, M.measure = P ∧ (∀ ω n, M.trajectory ω n = X n ω) ∧
      M.initialLaw = (fun z => P {ω | X 0 ω = z}) ∧
      M.transition = (fun x y => graphNeighborWalkRow (censusCayleyGraph S)
        (censusCayleyGraph_not_isolated S hS hsymm h1) x y) ∧
      ∀ x y, M.transition x y = if x⁻¹ * y ∈ S then (S.card : ℝ≥0∞)⁻¹ else 0 := by
  have hg : Measurable (fun p : G × G => p.1 * p.2) := measurable_of_countable _
  obtain ⟨M, hM, htr, hinit, hK⟩ := source_random_recursion_kernel P X ε (fun p => p.1 * p.2)
    hX0 hg hε hrec hiid (fun n => (hlaw n).identDistrib (hlaw 0)) h0
  have hentry (x y : G) : P {ω | x * ε 1 ω = y} =
      if x⁻¹ * y ∈ S then (S.card : ℝ≥0∞)⁻¹ else 0 := by
    have hset : {ω | x * ε 1 ω = y} = ε (0 + 1) ⁻¹' {x⁻¹ * y} := by
      ext ω
      simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, zero_add]
      constructor
      · rintro rfl; group
      · rintro h; rw [h]; group
    rw [hset, ← Measure.map_apply (hε 0) (measurableSet_singleton _), (hlaw 0).map_eq,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    by_cases h : x⁻¹ * y ∈ S <;> simp [h]
  have hgraph (x y : G) : graphNeighborWalkRow (censusCayleyGraph S)
      (censusCayleyGraph_not_isolated S hS hsymm h1) x y =
      if x⁻¹ * y ∈ S then (S.card : ℝ≥0∞)⁻¹ else 0 := by
    rw [graphNeighborWalkRow_entry, (censusCayleyGraph_neighborFinset_degree S hsymm h1 x).2]
    simp only [censusCayleyGraph_adj_iff S hsymm h1]
  have ht : M.transition = fun x y => if x⁻¹ * y ∈ S then (S.card : ℝ≥0∞)⁻¹ else 0 := by
    rw [hK]; funext x y; exact hentry x y
  refine ⟨M, hM, htr, hinit, ?_, fun x y => by rw [ht]⟩
  rw [ht]; funext x y; exact (hgraph x y).symm

/-- The same identification for the project's canonical construction of the
walk on a group (`semigroupWalkPosition` under `ν ⊗ U^⊗ℕ`) with `U` uniform on
`S`: the walk on the finitely generated group is the simple random walk on its
Cayley graph, which is connected when `S` generates `G`. -/
theorem census_canonical_group_walk_cayley (S : Finset G) (hS : S.Nonempty)
    (hsymm : ∀ s ∈ S, s⁻¹ ∈ S) (h1 : (1 : G) ∉ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    (ν : Measure G) [IsProbabilityMeasure ν] :
    let U := (PMF.uniformOfFinset S hS).toMeasure
    let P := ν.prod (Measure.infinitePi fun _ : ℕ => U)
    IsSemigroupIncrementWalk ν U ∧ (censusCayleyGraph S).Connected ∧
    ∃ M : SourceMarkovProcess (G × (ℕ → G)) G, M.measure = P ∧
      (∀ ω n, M.trajectory ω n = semigroupWalkPosition n ω) ∧
      M.initialLaw = (fun z => ν {z}) ∧
      M.transition = (fun x y => graphNeighborWalkRow (censusCayleyGraph S)
        (censusCayleyGraph_not_isolated S hS hsymm h1) x y) := by
  intro U P
  have hW : IsSemigroupIncrementWalk ν U := semigroupWalk_arbitrary_step_law ν U
  obtain ⟨hm, hX0law, hrec, h0, hiid, hlaw⟩ := hW
  obtain ⟨M, hM, htr, hinit, hK, _⟩ := census_group_walk_is_cayley_graph_walk S hS hsymm h1 P
    (fun n => semigroupWalkPosition n) (fun k ω => ω.2 (k - 1)) (hm 0)
    (fun n => (measurable_pi_apply n).comp measurable_snd) (fun n ω => hrec n ω)
    (by simpa using hiid) (fun n => by simpa using hlaw n) (by simpa using h0)
  refine ⟨semigroupWalk_arbitrary_step_law ν U, censusCayleyGraph_connected S hgen,
    M, hM, htr, ?_, hK⟩
  rw [hinit]
  funext z
  have : P {ω | semigroupWalkPosition 0 ω = z} = P (semigroupWalkPosition 0 ⁻¹' {z}) := rfl
  rw [this, ← Measure.map_apply (hm 0) (measurableSet_singleton z), hX0law.map_eq]

end Walk

end ProSto.Markov
