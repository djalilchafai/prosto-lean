import ProSto.Markov.BernoulliTransientClassesSource
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi

/-! Cumulative gains from the source's iid Bernoulli trials, on their
original probability space. The proof derives the transition on each
positive-mass finite history directly from independence of the next gain.
The index 0 in the gain sequence denotes the first trial. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
noncomputable section
namespace ProSto.Markov
variable {Ω : Type*}

def sourceBernoulliGains (ε : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) : ℕ :=
  ∑ j ∈ Finset.range n, ε j ω

theorem sourceBernoulliGains_zero (ε : ℕ → Ω → ℕ) (ω : Ω) :
    sourceBernoulliGains ε 0 ω = 0 := by simp [sourceBernoulliGains]

theorem sourceBernoulliGains_succ (ε : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    sourceBernoulliGains ε (n+1) ω = sourceBernoulliGains ε n ω + ε n ω :=
  Finset.sum_range_succ _ _

private theorem bernoulli_add_atom (p : unitInterval) (x y : ℕ) :
    Ber((1 : ℕ), 0, p) {b | x+b = y} = sourceBernoulliKernel p x y := by
  classical
  rw [bernoulliMeasure_apply p (Set.to_countable _).measurableSet, sourceBernoulliKernel_entries]
  have hp : (unitInterval.toNNReal p : ℝ≥0∞) = ENNReal.ofReal (p : ℝ) := by
    exact ENNReal.ofReal_coe_nnreal.symm
  have hq : (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) =
      ENNReal.ofReal (1 - (p : ℝ)) := ENNReal.ofReal_coe_nnreal.symm
  by_cases hy : y=x+1
  · subst y
    simp [hp]
  · by_cases he : y=x
    · subst y
      simp [hq]
    · simp [hy,he,Ne.symm hy,Ne.symm he]

private def blockSum (n : ℕ) (v : ↥(Finset.range n) → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, if h : i ∈ Finset.range n then v ⟨i,h⟩ else 0

private theorem blockSum_apply (ε : ℕ → Ω → ℕ) (n k : ℕ) (hk : k ≤ n) (ω : Ω) :
    blockSum n (fun j => ε j ω) k = sourceBernoulliGains ε k ω := by
  apply Finset.sum_congr rfl
  intro i hi
  simp [Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le hk)]

variable [MeasurableSpace Ω]

theorem sourceBernoulliGains_history_probability
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ε : ℕ → Ω → ℕ) (p : unitInterval)
    (hm : ∀ i, Measurable (ε i)) (hind : iIndepFun ε μ)
    (hlaw : ∀ i, HasLaw (ε i) (Ber(1,0,p)) μ)
    (n : ℕ) (a : Fin (n+1) → ℕ) (y : ℕ) :
    μ {ω | (∀ i : Fin (n+1), sourceBernoulliGains ε i.val ω = a i) ∧
      sourceBernoulliGains ε (n+1) ω = y} =
    μ {ω | ∀ i : Fin (n+1), sourceBernoulliGains ε i.val ω = a i} *
      sourceBernoulliKernel p (a (Fin.last n)) y := by
  classical
  let J : Finset ℕ := {n}
  let prev := fun (ω : Ω) (i : Finset.range n) => ε i ω
  let next := fun (ω : Ω) (i : J) => ε i ω
  let H : Set (Finset.range n → ℕ) := {v | ∀ i : Fin (n+1), blockSum n v i.val = a i}
  let D : Set ℕ := {b | a (Fin.last n)+b=y}
  let j : J := ⟨n,Finset.mem_singleton_self n⟩
  let G : Set (J → ℕ) := {v | v j ∈ D}
  have hI : IndepFun prev next μ :=
    hind.indepFun_finset _ _ (by simp [J]) hm
  have hprod := hI.measure_inter_preimage_eq_mul H G
    (Set.to_countable _).measurableSet (Set.to_countable _).measurableSet
  have hprev : prev ⁻¹' H = {ω | ∀ i : Fin (n+1), sourceBernoulliGains ε i.val ω = a i} := by
    ext ω
    change (∀ i : Fin (n+1), blockSum n (fun j => ε j ω) i.val = _) ↔ _
    apply forall_congr'
    intro i
    rw [blockSum_apply ε n i.val (by omega)]
  have hnext : next ⁻¹' G = ε n ⁻¹' D := rfl
  rw [hprev,hnext,← Measure.map_apply (hm n) (Set.to_countable D).measurableSet,
    (hlaw n).map_eq,show (Ber((1:ℕ),0,p)) D = _ from bernoulli_add_atom p _ y] at hprod
  rw [← hprod]
  congr 1
  ext ω
  change (_ ∧ sourceBernoulliGains ε (n+1) ω=y) ↔
    (_ ∧ a (Fin.last n) + ε n ω = y)
  constructor
  · rintro ⟨h,h'⟩
    have hh : sourceBernoulliGains ε n ω = a (Fin.last n) := h (Fin.last n)
    exact ⟨h, by simpa only [sourceBernoulliGains_succ,hh] using h'⟩
  · rintro ⟨h,h'⟩
    have hh : sourceBernoulliGains ε n ω = a (Fin.last n) := h (Fin.last n)
    exact ⟨h, by simpa only [sourceBernoulliGains_succ,hh] using h'⟩

/-- The actual sum on the original sample space, as a primitive source chain. -/
def sourceBernoulliGainsProcess
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ε : ℕ → Ω → ℕ) (p : unitInterval)
    (hm : ∀ i, Measurable (ε i)) (hind : iIndepFun ε μ)
    (hlaw : ∀ i, HasLaw (ε i) (Ber(1,0,p)) μ) : SourceMarkovProcess Ω ℕ :=
  sourceMarkovProcess_of_markov_condition (sourceBernoulliGains ε)
    (fun n => by unfold sourceBernoulliGains; fun_prop) μ inferInstance
    (fun z => if z=0 then 1 else 0) (by simp)
    (sourceBernoulliKernel p) (sourceBernoulliKernel_rows p p.2.1 p.2.2)
    (fun z => by by_cases hz : z=0 <;> simp [sourceBernoulliGains_zero,hz,eq_comm])
    (fun n a y hpos => by
      rw [sourceBernoulliGains_history_probability μ ε p hm hind hlaw, mul_comm,
        ENNReal.mul_div_cancel_right hpos (measure_ne_top _ _)])

/-- On the original probability space, the sum process has the printed initial
law and transition matrix. Its path is the additive walk on the naturals. -/
theorem sourceBernoulliGains_original_chain
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ε : ℕ → Ω → ℕ) (p : unitInterval)
    (hm : ∀ i, Measurable (ε i)) (hind : iIndepFun ε μ)
    (hlaw : ∀ i, HasLaw (ε i) (Ber(1,0,p)) μ) :
    ∃ S : SourceMarkovProcess Ω ℕ, S.measure = μ ∧
      (∀ ω n, S.trajectory ω n = ∑ j ∈ Finset.range n, ε j ω) ∧
      (∀ ω, S.trajectory ω 0 = 0) ∧
      (∀ n ω, S.trajectory ω (n+1) = S.trajectory ω n + ε n ω) ∧
      S.initialLaw = (fun z => if z=0 then 1 else 0) ∧
      (∀ x y, S.transition x y =
        if y=x+1 then ENNReal.ofReal p else if y=x then ENNReal.ofReal (1-(p : ℝ)) else 0) := by
  exact ⟨sourceBernoulliGainsProcess μ ε p hm hind hlaw,rfl,fun _ _ => rfl,
    sourceBernoulliGains_zero ε,sourceBernoulliGains_succ ε,rfl,sourceBernoulliKernel_entries p⟩

/-- Coordinate trials on the actual infinite product of Bernoulli laws witness
the model at every parameter, including the two deterministic endpoints. -/
theorem sourceBernoulliGains_iid_model (p : unitInterval) :
    let μ := Measure.infinitePi (fun _ : ℕ => Ber((1:ℕ),0,p))
    let ε := fun (i : ℕ) (ω : ℕ → ℕ) => ω i
    iIndepFun ε μ ∧ (∀ i, Measurable (ε i)) ∧
      ∀ i, HasLaw (ε i) (Ber(1,0,p)) μ := by
  refine ⟨iIndepFun_infinitePi (X := fun _ => (id : ℕ → ℕ)) (fun _ => measurable_id),
    fun i => measurable_pi_apply i,fun i => ?_⟩
  exact ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩

/-- Since the gains are zero or one almost surely, every partial sum counts
the actual successful trials on one common event of probability one. -/
theorem sourceBernoulliGains_counts_successes
    (μ : Measure Ω) (ε : ℕ → Ω → ℕ) (p : unitInterval)
    (hlaw : ∀ i, HasLaw (ε i) (Ber(1,0,p)) μ) :
    ∀ᵐ ω ∂μ, ∀ n, sourceBernoulliGains ε n ω =
      ((Finset.range n).filter (fun j => ε j ω = 1)).card := by
  have hs (i : ℕ) : ∀ᵐ ω ∂μ, ε i ω = 0 ∨ ε i ω = 1 := by
    apply ((hlaw i).ae_iff (p := fun b => b=0 ∨ b=1) (measurable_of_countable _)).mpr
    rw [bernoulliMeasure_def, ae_add_measure_iff]
    exact ⟨Measure.ae_smul_measure (by simp) _, Measure.ae_smul_measure (by simp) _⟩
  filter_upwards [ae_all_iff.mpr hs] with ω h
  intro n
  rw [sourceBernoulliGains,Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  rcases h i with hi|hi <;> simp [hi]

end ProSto.Markov
