import ProSto.Poisson.GeneratorSimulationFullSourceTheorem
import ProSto.Markov.SourceMarkovProcessLawTransfer
import ProSto.Markov.SourceClosedSetAbsorbingState

/-! Building the source jump chain and independent holding array from a
conservative countable real generator and a prescribed initial law. -/
open MeasureTheory ProbabilityTheory Filter Set Classical
open scoped ENNReal NNReal
noncomputable section
namespace ProSto.Poisson
open ProSto.Markov

/-- Use the true positive exit rate on moving states and a harmless
rate-one candidate clock for a zero row; this clock causes no actual jump. -/
def generatorCandidateRate {E : Type*} (Q : E → E → ℝ) (x : E) : ℝ :=
  if Q x x < 0 then -Q x x else 1

def generatorEmbeddedEntry {E : Type*} (Q : E → E → ℝ) (x y : E) : ℝ :=
  (if y=x then 1 else 0) + Q x y/generatorCandidateRate Q x

/-- The actual stochastic rows from Q; the diagonal is 0 on a moving row
and 1 on an absorbing row. Their generator is exactly the supplied Q. -/
theorem generator_embedded_rows {E : Type*} (Q : E → E → ℝ)
    (hoff : ∀ x y, x≠y → 0≤Q x y) (hrow : ∀ x, HasSum (Q x) 0) :
    let r := generatorCandidateRate Q
    let K := fun x y => ENNReal.ofReal (generatorEmbeddedEntry Q x y)
    (∀ x, 0<r x) ∧ (∀ x, ∑' y, K x y=1) ∧ sourceCtmcGenerator r K=Q ∧
    (∀ x, Q x x<0 → K x x=0) ∧ (∀ x, Q x x=0 → K x x=1) ∧
    (∀ x y, x≠y → Q x x<0 → (K x y).toReal = -Q x y/Q x x) := by
  intro r K
  have diag (x : E) : Q x x≤0 := by
    by_contra! hx
    have hnon (y : E) : 0≤Q x y := by
      by_cases hy : x=y
      · subst y; exact hx.le
      · exact hoff x y hy
    have hle := (hrow x).summable.le_tsum x (fun j _ => hnon j)
    rw [(hrow x).tsum_eq] at hle
    linarith
  have hr (x : E) : 0<r x := by dsimp [r,generatorCandidateRate]; split <;> linarith
  have hk (x y : E) : 0≤generatorEmbeddedEntry Q x y := by
    by_cases h : y=x
    · subst y
      by_cases hq : Q x x<0
      · simp [generatorEmbeddedEntry,generatorCandidateRate,hq,ne_of_lt hq]
      · have he : Q x x=0 := le_antisymm (diag _) (not_lt.mp hq)
        simp [generatorEmbeddedEntry,he]
    · simpa [generatorEmbeddedEntry,h] using div_nonneg (hoff x y (Ne.symm h)) (hr x).le
  have hsum (x : E) : HasSum (generatorEmbeddedEntry Q x) 1 := by
    have hs := (hasSum_ite_eq x (1:ℝ)).add ((hrow x).div_const (r x))
    change HasSum (fun y => (if y=x then 1 else 0)+Q x y/r x) 1
    simpa only [zero_div,add_zero,Pi.add_apply] using hs
  refine ⟨hr,?_,?_,?_,?_,?_⟩
  · intro x
    rw [← ENNReal.ofReal_one,←(hsum x).tsum_eq,ENNReal.ofReal_tsum_of_nonneg (hk x) (hsum x).summable]
  · funext x y
    change r x * ((ENNReal.ofReal (generatorEmbeddedEntry Q x y)).toReal - _) = Q x y
    rw [ENNReal.toReal_ofReal (hk x y)]
    change r x * (((if y=x then 1 else 0)+Q x y/r x)-(if y=x then 1 else 0)) = _
    have hrx := (hr x).ne'
    field_simp
    <;> ring
  · intro x hx
    simp [K,generatorEmbeddedEntry,generatorCandidateRate,hx,ne_of_lt hx]
  · intro x hx
    simp [K,generatorEmbeddedEntry,hx]
  · intro x y hxy hx
    rw [show (K x y).toReal=generatorEmbeddedEntry Q x y from ENNReal.toReal_ofReal (hk x y)]
    simp [generatorEmbeddedEntry,Ne.symm hxy,generatorCandidateRate,hx,div_neg,neg_div]

/-- Independent realization of the embedded chain and of all exponential
candidate holding times on one explicit product space, for every conservative
generator and initial law. No existence contract is assumed. -/
theorem generator_construct_chain_and_waits
    {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]
    (Q : E → E → ℝ) (hoff : ∀ x y, x≠y → 0≤Q x y) (hrow : ∀ x, HasSum (Q x) 0)
    (ν : E → ℝ≥0∞) (hν : ∑' x, ν x=1) :
    let Ω := (ℕ → E) × (E × ℕ → ℝ)
    ∃ (S : SourceMarkovProcess Ω E) (A : E × ℕ → Ω → ℝ) (r : E → ℝ),
      S.initialLaw=ν ∧ sourceCtmcGenerator r S.transition=Q ∧
      (∀ x, 0<r x) ∧ (∀ q, Measurable (A q)) ∧
      (∀ q, HasLaw (A q) (expMeasure (r q.1)) S.measure) ∧
      iIndepFun A S.measure ∧ IndepFun S.trajectory (fun ω q => A q ω) S.measure ∧
      (∀ x, Q x x<0 → S.transition x x=0) ∧
      (∀ x, Q x x=0 → ∀ᵐ ω ∂S.measure, ∀ n k : ℕ, S.trajectory ω n=x → S.trajectory ω (n+k)=x) ∧
      r=generatorCandidateRate Q ∧ S.transition=(fun x y => ENNReal.ofReal (generatorEmbeddedEntry Q x y)) := by
  intro Ω
  obtain ⟨hr,hK,hQ,hmove,hstay,_⟩ := generator_embedded_rows Q hoff hrow
  let r := generatorCandidateRate Q
  let K := fun x y => ENNReal.ofReal (generatorEmbeddedEntry Q x y)
  have ne : Nonempty E := by
    by_contra he
    letI : IsEmpty E := not_nonempty_iff.mp he
    simpa using hν
  let L := canonicalSourceLaw ν hν K hK (Classical.choice ne)
  let M := Measure.infinitePi (fun q : E × ℕ => expMeasure (r q.1))
  haveI (q : E × ℕ) : IsProbabilityMeasure (expMeasure (r q.1)) := isProbabilityMeasure_expMeasure (hr q.1)
  haveI : IsProbabilityMeasure M := by dsimp [M]; infer_instance
  let P := L.measure.prod M
  haveI : IsProbabilityMeasure L.measure := L.probability
  haveI : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  let S := sourceMarkovProcess_of_trajectory_law P inferInstance Prod.fst measurable_fst L
    (show P.map Prod.fst=L.measure from measurePreserving_fst.map_eq)
  let A := fun (q : E × ℕ) (ω : Ω) => ω.2 q
  have hs : HasLaw Prod.snd M P := measurePreserving_snd.hasLaw
  have hA (q : E × ℕ) : HasLaw (A q) (expMeasure (r q.1)) P :=
    (measurePreserving_eval_infinitePi (fun q : E × ℕ => expMeasure (r q.1)) q).hasLaw.comp hs
  refine ⟨S,A,r,rfl,hQ,hr,fun q => (measurable_pi_apply q).comp measurable_snd,hA,?_,?_,hmove,?_,rfl,rfl⟩
  · exact (iIndepFun_iff_hasLaw_Pi_infinitePi hA measurable_snd.aemeasurable).mpr hs
  · exact indepFun_prod measurable_id measurable_id
  · intro x hx
    exact (source_closedSet_and_absorbingState_paths S).2 x (hstay x hx)

/-- The path has exactly one candidate-clock interval containing each
nonnegative time strictly before the lifetime, even if this lifetime is finite.
The value of the actual process on that interval is the constructed chain state. -/
theorem generator_path_before_lifetime
    {Ω E : Type*} [MeasurableSpace Ω] [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]
    (S : SourceMarkovProcess Ω E) (A : E × ℕ → Ω → ℝ) (ω : Ω)
    (hp : ∀ k, 0 < sourceCtmcWait (fun j ω => S.trajectory ω j) A k ω) :
    let w := fun k => sourceCtmcWait (fun j ω => S.trajectory ω j) A k ω
    let life := nonExplosionTotalTime (sourceCtmcHolding (fun j ω => S.trajectory ω j) A) ω
    ∀ t : ℝ≥0, (t:ℝ≥0∞)<life → ∃! n : ℕ,
      sourcePoissonArrival w n ≤ t ∧ (t:ℝ)<sourcePoissonArrival w (n+1) ∧
      sourceCtmcActualPath S A ω t = S.trajectory ω n := by
  intro w life t ht
  obtain ⟨j,hj⟩ := lt_iSup_iff.mp ht
  change (t:ℝ≥0∞)< ∑ k ∈ Finset.range (j+1), ENNReal.ofReal (w k) at hj
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => (hp k).le)] at hj
  have htj : (t:ℝ)<sourcePoissonArrival w (j+1) := by
    by_contra! he
    have hl := ENNReal.ofReal_le_ofReal he
    simpa [sourcePoissonArrival] using (not_le_of_gt hj (by simpa [sourcePoissonArrival] using hl))
  have hx : ∃ k, (t:ℝ)<sourcePoissonArrival w (k+1) := ⟨j,htj⟩
  let n := Nat.find hx
  have hc : sourcePoissonCount w t=n := by
    unfold sourcePoissonCount n
    apply Nat.find_congr'
    intro k
    change ((t:ℝ)<sourcePoissonArrival w (k+1) ∨
      k=0 ∧ ∀ l, ¬(t:ℝ)<sourcePoissonArrival w (l+1)) ↔ _
    exact ⟨fun h => h.elim id (fun h0 => False.elim (h0.2 j htj)),Or.inl⟩
  have hle : sourcePoissonArrival w n ≤ t := by
    cases hn : n with
    | zero => simpa [sourcePoissonArrival] using t.prop
    | succ k =>
      have hmin := Nat.find_min hx (show k<Nat.find hx by change k<n; omega)
      exact le_of_not_gt hmin
  have hlt : (t:ℝ)<sourcePoissonArrival w (n+1) := Nat.find_spec hx
  have hval : sourceCtmcActualPath S A ω t=S.trajectory ω n := congrArg (S.trajectory ω) hc
  refine ⟨n,⟨hle,hlt,hval⟩,?_⟩
  intro k hk
  have hm := (sourcePoissonArrival_strictMono w hp).monotone
  rcases lt_trichotomy k n with h | h | h
  · exact False.elim (not_lt_of_ge ((hm (Nat.succ_le_of_lt h)).trans hle) hk.2.1)
  · exact h
  · exact False.elim (not_lt_of_ge ((hm (Nat.succ_le_of_lt h)).trans hk.1) hlt)

/-- A prescribed Q and initial law construct the minimal jump-process
path up to its lifetime. If the constructed lifetime is almost surely
infinite, the very same chain and clocks give the full all-time source
construction. No nonexplosion condition is imposed to build the inputs. -/
theorem source_generator_ctmc_existence
    {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]
    (Q : E → E → ℝ) (hoff : ∀ x y, x≠y → 0≤Q x y) (hrow : ∀ x, HasSum (Q x) 0)
    (ν : E → ℝ≥0∞) (hν : ∑' x, ν x=1) :
    let Ω := (ℕ → E) × (E × ℕ → ℝ)
    ∃ (S : SourceMarkovProcess Ω E) (A : E × ℕ → Ω → ℝ) (r : E → ℝ),
      let w := fun ω k => sourceCtmcWait (fun j ω => S.trajectory ω j) A k ω
      let life := nonExplosionTotalTime (sourceCtmcHolding (fun j ω => S.trajectory ω j) A)
      S.initialLaw=ν ∧ sourceCtmcGenerator r S.transition=Q ∧ r=generatorCandidateRate Q ∧
      S.transition=(fun x y => ENNReal.ofReal (generatorEmbeddedEntry Q x y)) ∧
      (∀ q, HasLaw (A q) (expMeasure (r q.1)) S.measure) ∧
      iIndepFun A S.measure ∧ IndepFun S.trajectory (fun ω q => A q ω) S.measure ∧
      (∀ᵐ ω ∂S.measure, ∀ t : ℝ≥0, (t:ℝ≥0∞)<life ω → ∃! n : ℕ,
        sourcePoissonArrival (w ω) n ≤ t ∧ (t:ℝ)<sourcePoissonArrival (w ω) (n+1) ∧
        sourceCtmcActualPath S A ω t = S.trajectory ω n) ∧
      (∀ x, Q x x=0 → ∀ᵐ ω ∂S.measure, ∀ n k : ℕ, S.trajectory ω n=x → S.trajectory ω (n+k)=x) ∧
      (∀ x, Q x x=0 → ∀ᵐ ω ∂S.measure, ∀ t t' : ℝ≥0, t≤t' → (t':ℝ≥0∞)<life ω →
        sourceCtmcActualPath S A ω t=x → sourceCtmcActualPath S A ω t'=x) ∧
      ((∀ᵐ ω ∂S.measure, life ω=∞) →
        ∃ C : SourceCtmcOriginalConstruction Ω E, C.chain=S ∧ C.waits=A ∧ C.generator=Q ∧
        C.path=sourceCtmcActualPath S A) := by
  intro Ω
  obtain ⟨S,A,r,hν',hQ,hr,hA,hl,hi,hI,hmove,habs,hrEq,hKEq⟩ := generator_construct_chain_and_waits Q hoff hrow ν hν
  refine ⟨S,A,r,hν',hQ,hrEq,hKEq,hl,hi,hI,?_,habs,?_,?_⟩
  · letI := S.probability
    filter_upwards [sourceCtmc_waits_positive_ae S.measure (fun k ω => S.trajectory ω k) A r hr hl] with ω hp
    exact generator_path_before_lifetime S A ω hp
  · intro x hx
    letI := S.probability
    filter_upwards [sourceCtmc_waits_positive_ae S.measure (fun k ω => S.trajectory ω k) A r hr hl,
      habs x hx] with ω hp hz
    intro t t' hle ht' hstate
    have hb := generator_path_before_lifetime S A ω hp
    have ht := lt_of_le_of_lt (show (t:ℝ≥0∞) ≤ (t':ℝ≥0∞) from ENNReal.coe_le_coe.mpr hle) ht'
    obtain ⟨n,hn,_⟩ := hb t ht
    obtain ⟨k,hk,_⟩ := hb t' ht'
    have hnk : n≤k := by
      by_contra! h
      have ha := (sourcePoissonArrival_strictMono _ hp).monotone (Nat.succ_le_of_lt h)
      exact (not_lt_of_ge (ha.trans (hn.1.trans (show (t:ℝ)≤t' from hle)))) hk.2.1
    rw [hk.2.2]
    exact (Nat.add_sub_of_le hnk) ▸ hz n (k-n) (hn.2.2.symm.trans hstate)
  · intro hne
    exact ⟨⟨S,A,hA,r,hr,hl,hi,hI,hne⟩,rfl,rfl,hQ,rfl⟩

end ProSto.Poisson
