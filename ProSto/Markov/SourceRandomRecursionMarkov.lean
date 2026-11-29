import ProSto.Markov.SourceMarkovDefinitionHomogeneity
import ProSto.Markov.SourceMarkovProcessLawTransfer
import ProSto.Markov.ConstructCmFullSourceTheorem

/-! Random recursive sequences are Markov chains, `ch-markov.tex` example
`xp:suite-recur` (lines 147–173), its kernel (example `suite-recur-noyau`,
lines 223–227) and the introduction sentence (lines 47–49).

Indexing: the source innovations are `ε_{n+1}`, `n ∈ ℕ`; here they are
`ε (n+1)` and the value `ε 0` is never used. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval

noncomputable section

namespace ProSto.Markov

variable {Ω E F : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]

/-- If `A ⊥ (B,C)` and `B ⊥ C` then `(A,B) ⊥ C`. -/
theorem indepFun_pair_left_of_indep {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (P : Measure Ω) [IsProbabilityMeasure P]
    {A : Ω → α} {B : Ω → β} {C : Ω → γ} (hA : Measurable A) (hB : Measurable B)
    (hC : Measurable C) (h1 : IndepFun A (fun ω => (B ω, C ω)) P) (h2 : IndepFun B C P) :
    IndepFun (fun ω => (A ω, B ω)) C P := by
  have hAB : IndepFun A B P := by
    have := h1.comp measurable_id measurable_fst
    exact this
  rw [indepFun_iff_map_prod_eq_prod_map_map hA.aemeasurable (hB.prodMk hC).aemeasurable] at h1
  rw [indepFun_iff_map_prod_eq_prod_map_map hB.aemeasurable hC.aemeasurable] at h2
  rw [indepFun_iff_map_prod_eq_prod_map_map hA.aemeasurable hB.aemeasurable] at hAB
  rw [indepFun_iff_map_prod_eq_prod_map_map (hA.prodMk hB).aemeasurable hC.aemeasurable, hAB]
  have hmap : P.map (fun ω => ((A ω, B ω), C ω)) =
      (P.map (fun ω => (A ω, (B ω, C ω)))).map
        (MeasurableEquiv.prodAssoc (α := α) (β := β) (γ := γ)).symm := by
    rw [Measure.map_map (MeasurableEquiv.measurable _) (hA.prodMk (hB.prodMk hC))]
    rfl
  rw [hmap, h1, h2, ← Measure.prodAssoc_prod, MeasurableEquiv.map_symm_map]

/-- The vector `(X₀, ε₁, …, εₙ)`. -/
def recursionPastVector (X0 : Ω → E) (ε : ℕ → Ω → F) (n : ℕ) (ω : Ω) : E × (Fin n → F) :=
  (X0 ω, fun k => ε (k.val + 1) ω)

/-- The source hypotheses (lines 148–151): the innovations `(ε_{n+1})` are
independent and the sequence is independent of `X₀`. They imply that
`(X₀, ε₁, …, εₙ)` is independent of `ε_{n+1}` for every `n`. -/
theorem recursionPast_indep_next (P : Measure Ω) [IsProbabilityMeasure P]
    (X0 : Ω → E) (ε : ℕ → Ω → F) (hX0 : Measurable X0) (hε : ∀ n, Measurable (ε (n + 1)))
    (hiid : iIndepFun (fun n => ε (n + 1)) P)
    (h0 : IndepFun X0 (fun ω n => ε (n + 1) ω) P) (n : ℕ) :
    IndepFun (recursionPastVector X0 ε n) (ε (n + 1)) P := by
  have hB : Measurable (fun ω (k : Fin n) => ε (k.val + 1) ω) :=
    measurable_pi_iff.mpr fun k => hε k.val
  have hBC : IndepFun (fun ω (k : Fin n) => ε (k.val + 1) ω) (ε (n + 1)) P := by
    have h := hiid.indepFun_finset (Finset.range n) {n}
      (Finset.disjoint_singleton_right.mpr (by simp)) (fun k => hε k)
    have hβ : Measurable (fun (v : (Finset.range n) → F) (k : Fin n) =>
        v ⟨k.val, Finset.mem_range.mpr k.isLt⟩) :=
      measurable_pi_iff.mpr fun k => measurable_pi_apply _
    have hγ : Measurable (fun (v : ({n} : Finset ℕ) → F) => v ⟨n, Finset.mem_singleton_self n⟩) :=
      measurable_pi_apply _
    exact h.comp hβ hγ
  have hABC : IndepFun X0 (fun ω => ((fun k : Fin n => ε (k.val + 1) ω), ε (n + 1) ω)) P := by
    have hψ : Measurable (fun (e : ℕ → F) => ((fun k : Fin n => e k.val), e n)) :=
      (measurable_pi_iff.mpr fun k => measurable_pi_apply _).prodMk (measurable_pi_apply n)
    exact h0.comp measurable_id hψ
  exact indepFun_pair_left_of_indep P hX0 hB (hε n) hABC hBC

theorem measurable_recursionPastVector (X0 : Ω → E) (ε : ℕ → Ω → F) (hX0 : Measurable X0)
    (hε : ∀ n, Measurable (ε (n + 1))) (n : ℕ) :
    Measurable (recursionPastVector X0 ε n) :=
  hX0.prodMk (measurable_pi_iff.mpr fun k => hε k.val)

section Recursion

variable [MeasurableSingletonClass E]

omit [MeasurableSpace Ω] [MeasurableSingletonClass E] in
/-- Lines 159–161: `(X₀,…,Xₙ)` is `σ(X₀,ε₁,…,εₙ)`-measurable. -/
theorem recursion_measurable_past (X : ℕ → Ω → E) (ε : ℕ → Ω → F) (g : ℕ → E × F → E)
    (hg : ∀ n, Measurable (g n))
    (hrec : ∀ n ω, X (n + 1) ω = g n (X n ω, ε (n + 1) ω)) (n : ℕ) :
    ∀ k ≤ n, Measurable[MeasurableSpace.comap (recursionPastVector (X 0) ε n) inferInstance]
      (X k) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact measurable_fst.comp (comap_measurable (recursionPastVector (X 0) ε n))
  | succ k ih =>
    intro hk
    have hXk := ih (by omega)
    have hεk : Measurable[MeasurableSpace.comap (recursionPastVector (X 0) ε n) inferInstance]
        (ε (k + 1)) := by
      have : (ε (k + 1)) = (fun p : E × (Fin n → F) => p.2 ⟨k, by omega⟩) ∘
          recursionPastVector (X 0) ε n := by
        funext ω; rfl
      rw [this]
      exact ((measurable_pi_apply _).comp measurable_snd).comp
        (comap_measurable (recursionPastVector (X 0) ε n))
    have : X (k + 1) = fun ω => g k (X k ω, ε (k + 1) ω) := funext (hrec k)
    rw [this]
    exact (hg k).comp (hXk.prodMk hεk)

/-- Lines 159–165 without division: for every history `x₀,…,xₙ` and
`y`, `ℙ(X₀=x₀,…,Xₙ=xₙ, X_{n+1}=y) = ℙ(X₀=x₀,…,Xₙ=xₙ) ℙ(gₙ(xₙ,ε_{n+1})=y)`,
and likewise when conditioning on `Xₙ = xₙ` only. -/
theorem source_random_recursion_joint (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → E) (ε : ℕ → Ω → F) (g : ℕ → E × F → E)
    (hg : ∀ n, Measurable (g n))
    (hrec : ∀ n ω, X (n + 1) ω = g n (X n ω, ε (n + 1) ω))
    (hind : ∀ n, IndepFun (recursionPastVector (X 0) ε n) (ε (n + 1)) P)
    (n : ℕ) (x : ℕ → E) (y : E) :
    P (sequenceHistoryEvent X x n ∩ {ω | X (n + 1) ω = y}) =
        P (sequenceHistoryEvent X x n) * P {ω | g n (x n, ε (n + 1) ω) = y} ∧
      P ({ω | X n ω = x n} ∩ {ω | X (n + 1) ω = y}) =
        P {ω | X n ω = x n} * P {ω | g n (x n, ε (n + 1) ω) = y} := by
  have hpast := recursion_measurable_past X ε g hg hrec n
  have hC : MeasurableSet {e : F | g n (x n, e) = y} :=
    (measurableSet_singleton y).preimage ((hg n).comp (measurable_const.prodMk measurable_id))
  have ht : MeasurableSet[MeasurableSpace.comap (ε (n + 1)) inferInstance]
      {ω | g n (x n, ε (n + 1) ω) = y} :=
    ⟨_, hC, rfl⟩
  have hH : MeasurableSet[MeasurableSpace.comap (recursionPastVector (X 0) ε n) inferInstance]
      (sequenceHistoryEvent X x n) := by
    have : sequenceHistoryEvent X x n = ⋂ k ∈ Finset.range (n + 1), X k ⁻¹' {x k} := by
      ext ω; simp [sequenceHistoryEvent]
    rw [this]
    exact Finset.measurableSet_biInter _ fun k hk =>
      (hpast k (by simpa [Nat.lt_succ_iff] using hk)) (measurableSet_singleton _)
  have hN : MeasurableSet[MeasurableSpace.comap (recursionPastVector (X 0) ε n) inferInstance]
      {ω | X n ω = x n} := (hpast n le_rfl) (measurableSet_singleton _)
  constructor
  · have hset : sequenceHistoryEvent X x n ∩ {ω | X (n + 1) ω = y} =
        sequenceHistoryEvent X x n ∩ {ω | g n (x n, ε (n + 1) ω) = y} := by
      ext ω
      simp only [mem_inter_iff, mem_ofPred_eq, hrec]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, by rwa [h1 n le_rfl] at h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by rwa [h1 n le_rfl]⟩
    rw [hset]
    exact (hind n).meas_inter hH ht
  · have hset : {ω | X n ω = x n} ∩ {ω | X (n + 1) ω = y} =
        {ω | X n ω = x n} ∩ {ω | g n (x n, ε (n + 1) ω) = y} := by
      ext ω
      simp only [mem_inter_iff, mem_ofPred_eq, hrec]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, by rwa [h1] at h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by rwa [h1]⟩
    rw [hset]
    exact (hind n).meas_inter hN ht

/-- Lines 162–165: on every charged history,
`ℙ(X_{n+1}=x_{n+1} | Xₙ=xₙ,…,X₀=x₀) = ℙ(gₙ(xₙ,ε_{n+1}) = x_{n+1})`, and the same
value is obtained by conditioning on `Xₙ = xₙ` alone. -/
theorem source_random_recursion_conditional (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → E) (ε : ℕ → Ω → F) (g : ℕ → E × F → E)
    (hX0 : Measurable (X 0)) (hg : ∀ n, Measurable (g n)) (hε : ∀ n, Measurable (ε (n + 1)))
    (hrec : ∀ n ω, X (n + 1) ω = g n (X n ω, ε (n + 1) ω))
    (hiid : iIndepFun (fun n => ε (n + 1)) P)
    (h0 : IndepFun (X 0) (fun ω n => ε (n + 1) ω) P)
    (n : ℕ) (x : ℕ → E) (y : E) :
    (P (sequenceHistoryEvent X x n) ≠ 0 →
      P[{ω | X (n + 1) ω = y} | sequenceHistoryEvent X x n] =
        P {ω | g n (x n, ε (n + 1) ω) = y}) ∧
    (P {ω | X n ω = x n} ≠ 0 →
      P[{ω | X (n + 1) ω = y} | {ω | X n ω = x n}] = P {ω | g n (x n, ε (n + 1) ω) = y}) := by
  have hind := recursionPast_indep_next P (X 0) ε hX0 hε hiid h0
  have hJ := source_random_recursion_joint P X ε g hg hrec hind n x y
  have hpast := recursion_measurable_past X ε g hg hrec n
  have hX : ∀ k, k ≤ n → Measurable (X k) := fun k hk =>
    (hpast k hk).mono (measurable_recursionPastVector (X 0) ε hX0 hε n).comap_le le_rfl
  have hH : MeasurableSet (sequenceHistoryEvent X x n) := by
    have : sequenceHistoryEvent X x n = ⋂ k ∈ Finset.range (n + 1), X k ⁻¹' {x k} := by
      ext ω; simp [sequenceHistoryEvent]
    rw [this]
    exact Finset.measurableSet_biInter _ fun k hk =>
      (hX k (by simpa [Nat.lt_succ_iff] using hk)) (measurableSet_singleton _)
  have hN : MeasurableSet {ω | X n ω = x n} := (hX n le_rfl) (measurableSet_singleton _)
  constructor
  · intro hpos
    rw [cond_apply hH, hJ.1, ← mul_assoc, ENNReal.inv_mul_cancel hpos (measure_ne_top _ _),
      one_mul]
  · intro hpos
    rw [cond_apply hN, hJ.2, ← mul_assoc, ENNReal.inv_mul_cancel hpos (measure_ne_top _ _),
      one_mul]

/-- Lines 148–155: with `X₀` a random variable in the countable `E`, the
independent innovations `(ε_{n+1})` in a measurable space `F`, independent of
`X₀`, and measurable `gₙ : E × F → E`, the random recursive sequence
`X_{n+1} = gₙ(Xₙ, ε_{n+1})` is a Markov chain on `E` (definition `df:markov`). -/
theorem source_random_recursion_markov (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → E) (ε : ℕ → Ω → F) (g : ℕ → E × F → E)
    (hX0 : Measurable (X 0)) (hg : ∀ n, Measurable (g n)) (hε : ∀ n, Measurable (ε (n + 1)))
    (hrec : ∀ n ω, X (n + 1) ω = g n (X n ω, ε (n + 1) ω))
    (hiid : iIndepFun (fun n => ε (n + 1)) P)
    (h0 : IndepFun (X 0) (fun ω n => ε (n + 1) ω) P) :
    (∀ n, Measurable (X n)) ∧ IsMarkovOnHistories P X := by
  have hind := recursionPast_indep_next P (X 0) ε hX0 hε hiid h0
  refine ⟨fun n => (recursion_measurable_past X ε g hg hrec n n le_rfl).mono
    (measurable_recursionPastVector (X 0) ε hX0 hε n).comap_le le_rfl, ?_⟩
  intro n x hpos y
  have hc := source_random_recursion_conditional P X ε g hX0 hg hε hrec hiid h0 n x y
  have hsub : sequenceHistoryEvent X x n ⊆ {ω | X n ω = x n} := fun ω hω => hω n le_rfl
  rw [hc.1 hpos.ne', hc.2 (lt_of_lt_of_le hpos (measure_mono hsub)).ne']

/-- Lines 156–158 and 223–227: if moreover the innovations are i.i.d. and
`gₙ = g` does not depend on `n`, the chain is homogeneous and its transition
at every time `n` is `𝐏(x,y) = ℙ(g(x,ε₁) = y)`. -/
theorem source_random_recursion_homogeneous (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → E) (ε : ℕ → Ω → F) (g : E × F → E)
    (hX0 : Measurable (X 0)) (hg : Measurable g) (hε : ∀ n, Measurable (ε (n + 1)))
    (hrec : ∀ n ω, X (n + 1) ω = g (X n ω, ε (n + 1) ω))
    (hiid : iIndepFun (fun n => ε (n + 1)) P)
    (hident : ∀ n, IdentDistrib (ε (n + 1)) (ε 1) P P)
    (h0 : IndepFun (X 0) (fun ω n => ε (n + 1) ω) P) :
    IsMarkovOnHistories P X ∧ IsSourceTimeHomogeneous P X ∧
      ∀ n x, P {ω | X n ω = x} ≠ 0 → ∀ y,
        sourceTransition P X n x y = P {ω | g (x, ε 1 ω) = y} := by
  have hM := source_random_recursion_markov P X ε (fun _ => g) hX0 (fun _ => hg) hε hrec hiid h0
  have hK : ∀ n x, P {ω | X n ω = x} ≠ 0 → ∀ y,
      sourceTransition P X n x y = P {ω | g (x, ε 1 ω) = y} := by
    intro n x hn y
    have hc := (source_random_recursion_conditional P X ε (fun _ => g) hX0 (fun _ => hg) hε
      hrec hiid h0 n (fun _ => x) y).2 hn
    unfold sourceTransition
    rw [hc]
    have hC : MeasurableSet {e : F | g (x, e) = y} :=
      (measurableSet_singleton y).preimage (hg.comp (measurable_const.prodMk measurable_id))
    exact (hident n).measure_mem_eq hC
  exact ⟨hM.2, (isSourceTimeHomogeneous_iff_exists_kernel P X).mpr ⟨_, hK⟩, hK⟩

omit [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSingletonClass E] in
private theorem fin_history_eq (X : ℕ → Ω → E) (n : ℕ) (a : Fin (n + 1) → E) :
    {ω | ∀ i : Fin (n + 1), X i.val ω = a i} =
      sequenceHistoryEvent X (fun k => if h : k < n + 1 then a ⟨k, h⟩ else a 0) n := by
  ext ω
  simp only [sequenceHistoryEvent, mem_ofPred_eq]
  constructor
  · intro h k hk
    have hk' : k < n + 1 := by omega
    simpa [hk'] using h ⟨k, hk'⟩
  · intro h j
    simpa [j.isLt] using h j.val (by omega)

private theorem tsum_preimage_singleton_eq_one [Countable E] (P : Measure Ω)
    [IsProbabilityMeasure P] (f : Ω → E) (hf : Measurable f) :
    ∑' z, P {ω | f ω = z} = 1 := by
  have h := Measure.tsum_indicator_apply_singleton (P.map f) univ MeasurableSet.univ
  simp only [indicator_univ] at h
  have hP : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  rw [measure_univ] at h
  rw [← h]
  exact tsum_congr fun z => by
    rw [Measure.map_apply hf (measurableSet_singleton z)]; rfl

/-- Lines 223–227 (with lines 192–199): the homogeneous random recursion is,
on its own probability space and with its own trajectory, an accepted source
chain `CM(E, Loi(X₀), 𝐏)` whose transition kernel is
`𝐏(x,y) = ℙ(g(x,ε₁) = y)`. -/
theorem source_random_recursion_kernel [Countable E] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → E) (ε : ℕ → Ω → F) (g : E × F → E)
    (hX0 : Measurable (X 0)) (hg : Measurable g) (hε : ∀ n, Measurable (ε (n + 1)))
    (hrec : ∀ n ω, X (n + 1) ω = g (X n ω, ε (n + 1) ω))
    (hiid : iIndepFun (fun n => ε (n + 1)) P)
    (hident : ∀ n, IdentDistrib (ε (n + 1)) (ε 1) P P)
    (h0 : IndepFun (X 0) (fun ω n => ε (n + 1) ω) P) :
    ∃ S : SourceMarkovProcess Ω E, S.measure = P ∧ (∀ ω n, S.trajectory ω n = X n ω) ∧
      S.initialLaw = (fun z => P {ω | X 0 ω = z}) ∧
      S.transition = (fun x y => P {ω | g (x, ε 1 ω) = y}) := by
  have hM := source_random_recursion_markov P X ε (fun _ => g) hX0 (fun _ => hg) hε hrec hiid h0
  have hind := recursionPast_indep_next P (X 0) ε hX0 hε hiid h0
  have hrow : ∀ x, ∑' y, P {ω | g (x, ε 1 ω) = y} = 1 := fun x =>
    tsum_preimage_singleton_eq_one P _ (hg.comp (measurable_const.prodMk (hε 0)))
  refine ⟨sourceMarkovProcess_of_markov_condition X hM.1 P inferInstance
    (fun z => P {ω | X 0 ω = z}) (tsum_preimage_singleton_eq_one P _ hX0)
    (fun x y => P {ω | g (x, ε 1 ω) = y}) hrow (fun _ => rfl) ?_, rfl, fun _ _ => rfl, rfl, rfl⟩
  intro n a y hpos
  let x : ℕ → E := fun k => if h : k < n + 1 then a ⟨k, h⟩ else a 0
  have e1 := fin_history_eq X n a
  have e2 : {ω | (∀ i : Fin (n + 1), X i.val ω = a i) ∧ X (n + 1) ω = y} =
      sequenceHistoryEvent X x n ∩ {ω | X (n + 1) ω = y} := by
    rw [← e1]; rfl
  rw [e2, (source_random_recursion_joint P X ε (fun _ => g) (fun _ => hg) hrec hind n x y).1]
  rw [e1] at hpos
  rw [e1, mul_comm, mul_div_assoc, ENNReal.div_self hpos (measure_ne_top _ _), mul_one]
  have hxn : x n = a (Fin.last n) := by simp [x, Fin.last]
  rw [hxn]
  have hC : MeasurableSet {e : F | g (a (Fin.last n), e) = y} :=
    (measurableSet_singleton y).preimage (hg.comp (measurable_const.prodMk measurable_id))
  exact (hident n).measure_mem_eq hC

end Recursion

section Converse

universe u v
variable {E' : Type u} [Countable E'] [MeasurableSpace E'] [MeasurableSingletonClass E']

/-- Lines 172–173 (and the introduction, lines 47–49): conversely, every
(homogeneous) Markov chain is, in law, a random recursive sequence
`X'₀ = f(U₀)`, `X'_{n+1} = g(X'ₙ, U_{n+1})` driven by i.i.d. uniform
innovations, with measurable `f, g` depending only on the law of the chain;
on any space carrying i.i.d. uniforms the recursion has the same trajectory
law as the chain, and such a space exists (the canonical product). -/
theorem source_markov_chain_is_random_recursion {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (S : SourceMarkovProcess Ω₀ E') :
    ∃ (f : ↑unitInterval → E') (g : E' × ↑unitInterval → E'), Measurable f ∧ Measurable g ∧
      (∀ (Ω : Type v) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (U : ℕ → Ω → ↑unitInterval),
        (∀ n, Measurable (U n)) → iIndepFun U μ →
        (∀ n, HasLaw (U n) (volume : Measure ↑unitInterval) μ) →
        ∃ X' : ℕ → Ω → E', (∀ ω, X' 0 ω = f (U 0 ω)) ∧
          (∀ n ω, X' (n + 1) ω = g (X' n ω, U (n + 1) ω)) ∧
          μ.map (fun ω n => X' n ω) = S.measure.map S.trajectory) ∧
      (iIndepFun uniformCoordinate uniformSequenceMeasure ∧
        ∀ n, HasLaw (uniformCoordinate n) (volume : Measure ↑unitInterval)
          uniformSequenceMeasure) := by
  obtain ⟨f, g, hf, hg, hall⟩ := constructCm_full_source_theorem.{u, v}
    S.initialLaw S.initialLaw_sum S.transition S.transition_row_sum
  refine ⟨f, g, hf, hg, ?_, uniformCoordinates_iid, fun n =>
    ⟨(measurable_pi_apply n).aemeasurable, uniformCoordinate_map_law n⟩⟩
  intro Ω _ μ _ U hU hind hlaw
  obtain ⟨R, hRμ, hRν, hRK, hR0, hRs⟩ := hall Ω μ U hU hind hlaw
  refine ⟨fun n ω => R.trajectory ω n, hR0, hRs, ?_⟩
  have := sourceMarkovProcess_law_unique R S hRν hRK
  rw [← hRμ]
  exact this

end Converse

end ProSto.Markov
