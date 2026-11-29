import ProSto.Markov.SourceErgodicIidSpecialization
import ProSto.Markov.PeriodSourceGcd
import ProSto.Basics.UniformFairBitsModels
import Mathlib.Probability.BorelCantelli

/-! A stationary aperiodic two-state chain whose laws are constant while
almost every path has no limit, although its ergodic averages converge. -/
open Filter MeasureTheory ProbabilityTheory Set ProSto.Basics
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov

private lemma frequentBit (b : Fin 2) : ∀ᵐ ω ∂fairBitSequenceLaw, ∃ᶠ n in atTop, ω n = b := by
  let A := fun n : ℕ => {ω : FairBitSequence | ω n = b}
  have hm (n : ℕ) : MeasurableSet (A n) := (measurableSet_singleton b).preimage (measurable_pi_apply n)
  have hi : iIndepSet A fairBitSequenceLaw := (iIndepSet_iff_meas_biInter hm).mpr fun s =>
    fairBitSequenceLaw_independent.measure_inter_preimage_eq_mul s (sets := fun _ => {b})
      (fun _ _ => measurableSet_singleton _)
  have mass (n : ℕ) : fairBitSequenceLaw (A n) = fairBitLaw {b} :=
    (fairBitSequenceLaw_coordinate n).measure_eq (measurableSet_singleton b)
  have pos : fairBitLaw {b} ≠ 0 := by fin_cases b <;> norm_num [fairBitLaw]
  have hs : ∑' n, fairBitSequenceLaw (A n) = ⊤ := by
    simp_rw [mass]
    exact ENNReal.tsum_const_eq_top_of_ne_zero pos
  filter_upwards [(mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup hm)).mpr
    (measure_limsup_eq_one hm hi hs)] with ω hω
  have fr : ∃ᶠ n in atTop, ω ∈ A n := mem_limsup_iff_frequently_mem.mp hω
  exact fr

theorem source_doblin_law_without_path_limit :
    ∃ S : SourceMarkovProcess FairBitSequence (Fin 2),
      S.measure = fairBitSequenceLaw ∧
      S.transition = realKernelENN (fun _ _ : Fin 2 => (1/2 : ℝ)) ∧
      (∀ x y, sourceKernelLeads S.transition x y) ∧
      (∀ x, chapterPositiveRecurrent S.transition S.transition_row_sum x) ∧
      (∀ x, sourceKernelPeriod (fun _ _ : Fin 2 => (1/2 : ℝ)) x = 1) ∧
      chapterInvariantMeasure S.transition fairBitLaw ∧
      (∀ n, S.measure.map (fun ω => S.trajectory ω n) = fairBitLaw) ∧
      (∀ᵐ ω ∂S.measure, ¬∃ b : Fin 2, Tendsto (S.trajectory ω) atTop (𝓝 b)) ∧
      ∀ f : Fin 2 → ℝ, Integrable f fairBitLaw → ∀ᵐ ω ∂S.measure,
        Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, f (S.trajectory ω j))/(n:ℝ))
          atTop (𝓝 (∫ x, f x ∂fairBitLaw)) := by
  have atom (b : Fin 2) : fairBitLaw {b} = 1/2 := by fin_cases b <;> norm_num [fairBitLaw]
  obtain ⟨S,hp,hx,hk,ir,rec,inv,slln⟩ := ergodic_iid_common_law_specialization
    fairBitSequenceLaw fairBitLaw (fun n ω => ω n) measurable_pi_apply fairBitSequenceLaw_coordinate
    fairBitSequenceLaw_independent (fun b => by rw [atom]; norm_num)
  let K := fun _ _ : Fin 2 => (1/2 : ℝ)
  have rows (x : Fin 2) : ∑' y, K x y = 1 := by simp [K,tsum_fintype]
  have kn (x y : Fin 2) : 0 ≤ K x y := by norm_num [K]
  have kir : RealKernelIrreducible K := fun x y => ⟨1,by decide,by
    simp [realKernelPower,realKernelComp,K]⟩
  refine ⟨S,hp,?_,ir,rec,fun x => sourceKernelPeriod_one_of_self_loop K kn rows kir
    (x:=x) (by norm_num [K]) x,inv,?_,?_,?_⟩
  · rw [hk]; funext a b
    change fairBitLaw {b} = ENNReal.ofReal (1/2)
    rw [atom, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]; norm_num
  · intro n; rw [hp,hx]; exact (fairBitSequenceLaw_coordinate n).map_eq
  · rw [hp,hx]
    filter_upwards [frequentBit 0, frequentBit 1] with ω h0 h1
    rintro ⟨b,hb⟩
    have he := hb.eventually (isOpen_discrete ({b} : Set (Fin 2)) |>.mem_nhds (by simp))
    fin_cases b
    · obtain ⟨n,hn,heq⟩ := (h1.and_eventually he).exists
      change ω n = 0 at heq; simp [hn] at heq
    · obtain ⟨n,hn,heq⟩ := (h0.and_eventually he).exists
      change ω n = 1 at heq; simp [hn] at heq
  · intro f hf; rw [hp,hx]; exact (slln f hf).2.2

end ProSto.Markov
