import ProSto.Markov.SourceExam2526CourseQuestions
import ProSto.Markov.FiniteAndIidPositiveRecurrence
import ProSto.Markov.PeriodSourceCommunication
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Closure
import ProSto.Markov.SourceExam2526StrongStationaryTimes

/-!
# The "top to random shuffle" chain: kernel properties (exam 2025–2026, problem, part 4)

Source: `examen-prosto-2025-2026.tex`, lines 285–301 (questions 4(a), 4(b)) and
solution lines 603–616.

The deck has `d = n + 2 ≥ 2` cards, positions `Fin d` (position `j` stands for `j+1`).
`exam2526Cyc u` is the cycle `(u+1, u, …, 1)` (1-indexed), i.e. `(Fin.cycleRange u)⁻¹`.
The chain is `X_{k+1} = σ_k X_k` with `σ_k = exam2526Cyc U_k`, `U_k` uniform; its
transition kernel is the law of one step,
`P(g,h) = #{u : σ_u g = h}/d` (`exam2526ShuffleKernel`).
-/

open MeasureTheory ProbabilityTheory Equiv
open scoped ENNReal

noncomputable section
namespace ProSto.Markov

/-- The cycle `(u+1, u, …, 1)` (1-indexed): the top card goes to position `u+1`. -/
def exam2526Cyc {d : ℕ} (u : Fin d) : Perm (Fin d) := (Fin.cycleRange u)⁻¹

/-- Transition kernel of `X_{k+1} = σ_k X_k`: `P(g,h) = #{u : σ_u g = h}/d`. -/
def exam2526ShuffleKernel (d : ℕ) (g h : Perm (Fin d)) : ℝ≥0∞ :=
  ((Finset.univ.filter (fun u : Fin d => exam2526Cyc u * g = h)).card : ℝ≥0∞) * (d : ℝ≥0∞)⁻¹

/-- Discrete measurable structure on the symmetric group. -/
@[instance_reducible] def exam2526PermMeasurableSpace (d : ℕ) : MeasurableSpace (Perm (Fin d)) := ⊤

attribute [local instance] exam2526PermMeasurableSpace

instance exam2526PermMeasurableSingleton (d : ℕ) :
    @MeasurableSingletonClass (Perm (Fin d)) (exam2526PermMeasurableSpace d) :=
  @MeasurableSingletonClass.mk _ (exam2526PermMeasurableSpace d) (fun _ => trivial)

variable {n : ℕ}

theorem exam2526_shuffle_row_sum (g : Perm (Fin (n + 2))) :
    ∑' h, exam2526ShuffleKernel (n + 2) g h = 1 := by
  rw [tsum_fintype]
  unfold exam2526ShuffleKernel
  rw [← Finset.sum_mul, ← Nat.cast_sum,
    ← Finset.card_eq_sum_card_fiberwise (f := fun u => exam2526Cyc u * g)
      (fun _ _ => Finset.mem_univ _)]
  simp only [Finset.card_univ, Fintype.card_fin]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast (by omega : n + 2 ≠ 0)) (ENNReal.natCast_ne_top _)

/-- Solution of 4(b), lines 612–616: each column also has exactly `d` entries `1/d`
(doubly stochastic kernel). -/
theorem exam2526_shuffle_col_sum (h : Perm (Fin (n + 2))) :
    ∑' g, exam2526ShuffleKernel (n + 2) g h = 1 := by
  classical
  rw [tsum_fintype]
  unfold exam2526ShuffleKernel
  rw [← Finset.sum_mul, ← Nat.cast_sum]
  have : ∑ g : Perm (Fin (n + 2)), (Finset.univ.filter (fun u => exam2526Cyc u * g = h)).card =
      n + 2 := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have hu : ∀ u : Fin (n + 2), ∑ g : Perm (Fin (n + 2)),
        (if exam2526Cyc u * g = h then 1 else 0) = 1 := by
      intro u
      rw [Finset.sum_eq_single ((exam2526Cyc u)⁻¹ * h)]
      · simp
      · intro g _ hg
        rw [ite_eq_right]
        intro he; apply hg; rw [← he]; group
      · simp
    simp [hu]
  rw [this]
  push_cast
  exact ENNReal.mul_inv_cancel (by exact_mod_cast (by omega : n + 2 ≠ 0))
    (by exact_mod_cast ENNReal.natCast_ne_top (n + 2))

theorem exam2526_shuffle_pos_of_cyc (g : Perm (Fin (n + 2))) (u : Fin (n + 2)) :
    0 < exam2526ShuffleKernel (n + 2) g (exam2526Cyc u * g) := by
  unfold exam2526ShuffleKernel
  refine ENNReal.mul_pos ?_ (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
  have : 0 < (Finset.univ.filter (fun u' : Fin (n + 2) =>
      exam2526Cyc u' * g = exam2526Cyc u * g)).card := Finset.card_pos.mpr ⟨u, by simp⟩
  exact_mod_cast this.ne'

theorem exam2526_cyc_zero : exam2526Cyc (0 : Fin (n + 2)) = 1 := by
  simp [exam2526Cyc, Fin.cycleRange_zero]

theorem exam2526_shuffle_diag_pos (g : Perm (Fin (n + 2))) :
    0 < exam2526ShuffleKernel (n + 2) g g := by
  have := exam2526_shuffle_pos_of_cyc g 0
  rwa [exam2526_cyc_zero, one_mul] at this

theorem exam2526_cyc_last : exam2526Cyc (Fin.last (n + 1)) = (finRotate (n + 2))⁻¹ := by
  simp [exam2526Cyc, Fin.cycleRange_last]

theorem exam2526_cyc_one : exam2526Cyc (1 : Fin (n + 2)) = swap 1 0 := by
  have hc1 : Fin.cycleRange (1 : Fin (n + 2)) = swap 0 1 := by
    ext j
    by_cases h0 : j = 0
    · subst h0
      rw [Fin.cycleRange_of_le (Fin.zero_le _)]
      simp
    · by_cases h1 : j = 1
      · subst h1; rw [Fin.cycleRange_self]; simp
      · have hgt : (1 : Fin (n + 2)) < j := by
          rcases j with ⟨j, hj⟩
          simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one] at h0 h1
          exact Fin.mk_lt_mk.mpr (by simp; omega)
        rw [Fin.cycleRange_of_gt hgt, swap_apply_of_ne_of_ne h0 h1]
  simp [exam2526Cyc, hc1, swap_comm]

/-- Solution of 4(a), lines 604–605: `(2,1)` and `(d,…,1)` generate `Σ_d` (hence the set
`𝒯` of transpositions below). -/
theorem exam2526_pair_generate :
    Subgroup.closure {exam2526Cyc (1 : Fin (n + 2)), exam2526Cyc (Fin.last (n + 1))} = ⊤ := by
  set σ : Perm (Fin (n + 2)) := (finRotate (n + 2))⁻¹ with hσ
  have hσc : σ.IsCycle := isCycle_finRotate.inv
  have hσs : σ.support = Finset.univ := by rw [hσ, Perm.support_inv, support_finRotate]
  have hσ1 : σ 1 = 0 := by
    rw [hσ, Perm.inv_eq_iff_eq]; exact finRotate_apply_zero.symm
  have hcl := Equiv.Perm.closure_cycle_adjacent_swap hσc hσs 1
  rw [hσ1] at hcl
  rw [exam2526_cyc_one, exam2526_cyc_last, Set.pair_comm, ← hσ]
  exact hcl

/-- Solution of 4(a), lines 603–604: the transpositions
`𝒯 = {(d,d-1),…,(2,1)} ∪ {(d,1)}` generate `Σ_d`. -/
theorem exam2526_transpositions_generate :
    Subgroup.closure (Set.range (fun i : Fin (n + 1) => swap i.succ i.castSucc) ∪
      {swap (Fin.last (n + 1)) 0}) = ⊤ := by
  refine eq_top_iff.mpr (fun x _ => ?_)
  have hx : x ∈ Submonoid.closure (Set.range fun i : Fin (n + 1) => swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
  have hle : Submonoid.closure (Set.range fun i : Fin (n + 1) => swap i.castSucc i.succ) ≤
      (Subgroup.closure (Set.range (fun i : Fin (n + 1) => swap i.succ i.castSucc) ∪
        {swap (Fin.last (n + 1)) 0})).toSubmonoid := by
    rw [Submonoid.closure_le]
    rintro _ ⟨i, rfl⟩
    exact Subgroup.subset_closure (Or.inl ⟨i, swap_comm _ _⟩)
  exact hle hx

/-- Solution of 4(a), lines 606–607: the cycles `(k,…,1)`, `1 ≤ k ≤ d`, generate `Σ_d`. -/
theorem exam2526_cyc_closure :
    Subgroup.closure (Set.range (exam2526Cyc (d := n + 2))) = ⊤ := by
  refine eq_top_iff.mpr (exam2526_pair_generate ▸ Subgroup.closure_mono ?_)
  rintro τ (rfl | rfl)
  · exact ⟨1, rfl⟩
  · exact ⟨Fin.last (n + 1), rfl⟩

theorem exam2526_closure_submonoid {x : Perm (Fin (n + 2))}
    (hx : x ∈ Subgroup.closure (Set.range (exam2526Cyc (d := n + 2)))) :
    x ∈ Submonoid.closure (Set.range (exam2526Cyc (d := n + 2))) := by
  induction hx using Subgroup.closure_induction with
  | mem y hy => exact Submonoid.subset_closure hy
  | one => exact one_mem _
  | mul a b _ _ ha hb => exact mul_mem ha hb
  | inv a _ ha =>
    have h1 : a⁻¹ ∈ Submonoid.powers a := (mem_powers_iff_mem_zpowers).mpr (inv_mem
      (Subgroup.mem_zpowers a))
    exact (Submonoid.powers_le.mpr ha) h1

theorem exam2526_shuffle_reach {x : Perm (Fin (n + 2))}
    (hx : x ∈ Submonoid.closure (Set.range (exam2526Cyc (d := n + 2)))) :
    ∀ g, ∃ m, 0 < countableKernelPower (exam2526ShuffleKernel (n + 2)) m g (x * g) := by
  induction hx using Submonoid.closure_induction with
  | mem y hy =>
    intro g
    obtain ⟨u, rfl⟩ := hy
    refine ⟨1, ?_⟩
    rw [countableKernelPower_one]
    exact exam2526_shuffle_pos_of_cyc g u
  | one => intro g; exact ⟨0, by simp [countableKernelPower]⟩
  | mul a b _ _ ha hb =>
    intro g
    obtain ⟨m1, h1⟩ := hb g
    obtain ⟨m2, h2⟩ := ha (b * g)
    refine ⟨m1 + m2, ?_⟩
    rw [mul_assoc]
    exact countableKernelPower_pos_concat _ m1 m2 g (b * g) (a * (b * g)) h1 h2

/-- Question 4(a) (lines 299–300) and solution (lines 603–611): the chain is irreducible,
(positive) recurrent and aperiodic (the identity cycle `U = 1` has probability `1/d`). -/
theorem source_exam2526_shuffle_irreducible_positive_aperiodic :
    SourceCycleIrreducible (exam2526ShuffleKernel (n + 2)) ∧
      (∀ g, chapterPositiveRecurrent (exam2526ShuffleKernel (n + 2)) exam2526_shuffle_row_sum g) ∧
      (∀ g, 0 < exam2526ShuffleKernel (n + 2) g g ∧
        sourceKernelPeriod (fun a b => (exam2526ShuffleKernel (n + 2) a b).toReal) g = 1) := by
  have hirr : SourceCycleIrreducible (exam2526ShuffleKernel (n + 2)) := by
    refine ⟨⟨1⟩, fun g h => ?_⟩
    have hx : h * g⁻¹ ∈ Submonoid.closure (Set.range (exam2526Cyc (d := n + 2))) :=
      exam2526_closure_submonoid (by rw [exam2526_cyc_closure]; trivial)
    obtain ⟨m, hm⟩ := exam2526_shuffle_reach hx g
    rw [inv_mul_cancel_right] at hm
    refine ⟨1 + m, by omega, ?_⟩
    have h1 : 0 < countableKernelPower (exam2526ShuffleKernel (n + 2)) 1 g g := by
      rw [countableKernelPower_one]; exact exam2526_shuffle_diag_pos g
    exact countableKernelPower_pos_concat _ 1 m g g h h1 hm
  have hpr := finite_irreducible_positiveRecurrent (exam2526ShuffleKernel (n + 2))
    exam2526_shuffle_row_sum hirr.2 1
  refine ⟨hirr, fun g => ⟨(sourceStateRecurrent_iff_actual_return _ _ g).mpr (hpr.1 g),
    hpr.2.1 g⟩, fun g => ⟨exam2526_shuffle_diag_pos g, ?_⟩⟩
  set K := fun a b : Perm (Fin (n + 2)) => (exam2526ShuffleKernel (n + 2) a b).toReal
  have hfin : exam2526ShuffleKernel (n + 2) g g ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (exam2526_shuffle_row_sum g ▸ ENNReal.le_tsum g)
  have hKx : 0 < K g g := ENNReal.toReal_pos (exam2526_shuffle_diag_pos g).ne' hfin
  have loop : 1 ∈ PositiveRealReturnTime K g :=
    ⟨by decide, by simpa [realKernelPower, realKernelComp] using hKx⟩
  exact Nat.eq_one_of_dvd_one
    ((sourceKernelPeriod_gcd_of_nonempty K g ⟨1, loop⟩ _).mpr dvd_rfl _ loop)

/-- Question 4(b) (line 301) and solution (lines 612–616): the kernel is doubly
stochastic, so the uniform law on `Σ_d` is invariant, and it is the invariant law. -/
theorem source_exam2526_shuffle_uniform_invariant :
    (∀ h, ∑' g, exam2526ShuffleKernel (n + 2) g h = 1) ∧
      InvariantENNWeight (exam2526ShuffleKernel (n + 2))
        (fun _ => ((Fintype.card (Perm (Fin (n + 2))) : ℝ≥0∞))⁻¹) ∧
      ∑' _g : Perm (Fin (n + 2)), ((Fintype.card (Perm (Fin (n + 2))) : ℝ≥0∞))⁻¹ = 1 ∧
      (∀ ν : Perm (Fin (n + 2)) → ℝ≥0∞, InvariantENNWeight (exam2526ShuffleKernel (n + 2)) ν →
        ∑' g, ν g = 1 → ν = fun _ => ((Fintype.card (Perm (Fin (n + 2))) : ℝ≥0∞))⁻¹) := by
  have hinv : InvariantENNWeight (exam2526ShuffleKernel (n + 2))
      (fun _ => ((Fintype.card (Perm (Fin (n + 2))) : ℝ≥0∞))⁻¹) := by
    intro h
    rw [ENNReal.tsum_mul_right, exam2526_shuffle_col_sum, one_mul]
  have hsum : ∑' _g : Perm (Fin (n + 2)), ((Fintype.card (Perm (Fin (n + 2))) : ℝ≥0∞))⁻¹ = 1 := by
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)
  refine ⟨exam2526_shuffle_col_sum, hinv, hsum, fun ν hν hνs => ?_⟩
  exact (source_exam2526_q1a_invariant_law _ exam2526_shuffle_row_sum
    source_exam2526_shuffle_irreducible_positive_aperiodic.1 _ hinv hsum).2.1 ν hν hνs

theorem exam2526_cyc_injective : Function.Injective (exam2526Cyc (d := n + 2)) := by
  intro u v h
  have := congrArg (fun σ : Perm (Fin (n + 2)) => σ 0) h
  simpa [exam2526Cyc, Perm.inv_def, Fin.cycleRange_symm_zero] using this

/-- Solution of 4(b), lines 612–615: exactly `d` states lead to each state, and the
nonzero entries of each column are all equal to `1/d`. -/
theorem exam2526_shuffle_column_entries (h : Perm (Fin (n + 2))) :
    (Finset.univ.filter (fun g => exam2526ShuffleKernel (n + 2) g h ≠ 0)).card = n + 2 ∧
      ∀ g, exam2526ShuffleKernel (n + 2) g h ≠ 0 →
        exam2526ShuffleKernel (n + 2) g h = ((n + 2 : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  have hcard : ∀ g, (Finset.univ.filter (fun u : Fin (n + 2) => exam2526Cyc u * g = h)).card ≤ 1 := by
    intro g
    refine Finset.card_le_one.mpr (fun u hu v hv => exam2526_cyc_injective ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    exact mul_right_cancel (hu.trans hv.symm)
  have hne : ∀ g, exam2526ShuffleKernel (n + 2) g h ≠ 0 ↔
      ∃ u, exam2526Cyc u * g = h := by
    intro g
    unfold exam2526ShuffleKernel
    rw [ne_eq, mul_eq_zero, not_or, Nat.cast_eq_zero, Finset.card_eq_zero]
    simp only [ENNReal.inv_eq_zero, ENNReal.natCast_ne_top, not_false_eq_true, and_true]
    rw [← ne_eq, ← Finset.nonempty_iff_ne_empty]
    simp [Finset.filter_nonempty_iff]
  refine ⟨?_, fun g hg => ?_⟩
  · have : Finset.univ.filter (fun g => exam2526ShuffleKernel (n + 2) g h ≠ 0) =
        Finset.univ.image (fun u : Fin (n + 2) => (exam2526Cyc u)⁻¹ * h) := by
      ext g
      rw [Finset.mem_filter, hne, Finset.mem_image]
      simp only [Finset.mem_univ, true_and]
      constructor
      · rintro ⟨u, hu⟩; exact ⟨u, by rw [← hu]; group⟩
      · rintro ⟨u, rfl⟩; exact ⟨u, by group⟩
    rw [this, Finset.card_image_of_injective]
    · simp
    · intro u v huv
      exact exam2526_cyc_injective (inv_injective (mul_right_cancel huv))
  · have h1 : (Finset.univ.filter (fun u : Fin (n + 2) => exam2526Cyc u * g = h)).card = 1 := by
      obtain ⟨u, hu⟩ := (hne g).mp hg
      exact le_antisymm (hcard g) (Finset.card_pos.mpr ⟨u, by simp [hu]⟩)
    unfold exam2526ShuffleKernel
    rw [h1, Nat.cast_one, one_mul]

/-- The model of part 4 (lines 287–297): `(U_k)_{k ∈ ℕ}` i.i.d. uniform on `{1,…,d}`
(values `Fin d`), independent of `X_0`, and `X_{k+1} = σ_k X_k`, `σ_k = (U_k,…,1)`. -/
structure Exam2526ShuffleModel (Ω : Type*) [MeasurableSpace Ω] (n : ℕ) where
  P : Measure Ω
  prob : IsProbabilityMeasure P
  X0 : Ω → Perm (Fin (n + 2))
  U : ℕ → Ω → Fin (n + 2)
  mX0 : Measurable X0
  mU : ∀ k, Measurable (U k)
  indU : iIndepFun U P
  unifU : ∀ k u, P (U k ⁻¹' {u}) = ((n + 2 : ℕ) : ℝ≥0∞)⁻¹
  ind0 : IndepFun X0 (fun ω k => U k ω) P

namespace Exam2526ShuffleModel

variable {Ω : Type*} [MeasurableSpace Ω] (M : Exam2526ShuffleModel Ω n)

/-- The chain `X_{k+1} = σ_k X_k`. -/
def X (M : Exam2526ShuffleModel Ω n) : ℕ → Ω → Perm (Fin (n + 2))
  | 0 => M.X0
  | k + 1 => fun ω => exam2526Cyc (M.U k ω) * X M k ω

/-- Observed drivers `(X_0, U_0, …, U_{k-1})`. -/
def pre (k : ℕ) (ω : Ω) : Perm (Fin (n + 2)) × (Fin k → Fin (n + 2)) :=
  (M.X0 ω, fun j => M.U j ω)

theorem measurable_pre (k : ℕ) : Measurable (M.pre k) :=
  M.mX0.prodMk (measurable_pi_iff.mpr (fun j : Fin k => M.mU j))

/-- Deterministic map from drivers to `X_k`. -/
def G : (k : ℕ) → Perm (Fin (n + 2)) × (Fin k → Fin (n + 2)) → Perm (Fin (n + 2))
  | 0, p => p.1
  | k + 1, p => exam2526Cyc (p.2 (Fin.last k)) * G k (p.1, Fin.init p.2)

theorem X_eq_G (k : ℕ) (ω : Ω) : M.X k ω = G k (M.pre k ω) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change exam2526Cyc (M.U k ω) * M.X k ω = _
    rw [ih]; rfl

/-- The natural filtration of the drivers `σ(X_0, U_0, …, U_{k-1})`. -/
def filtration : Filtration ℕ ‹MeasurableSpace Ω› where
  seq k := MeasurableSpace.comap (M.pre k) inferInstance
  mono' := by
    intro k m hkm s hs
    rw [MeasurableSpace.measurableSet_comap] at hs ⊢
    obtain ⟨S, -, rfl⟩ := hs
    let r : Perm (Fin (n + 2)) × (Fin m → Fin (n + 2)) → Perm (Fin (n + 2)) × (Fin k → Fin (n + 2)) :=
      fun p => (p.1, fun j => p.2 (Fin.castLE hkm j))
    exact ⟨r ⁻¹' S, measurable_of_countable r MeasurableSet.of_discrete, rfl⟩
  le' k := by
    intro s hs
    rw [MeasurableSpace.measurableSet_comap] at hs
    obtain ⟨S, -, rfl⟩ := hs
    exact M.measurable_pre k MeasurableSet.of_discrete

theorem cyl_U (k : ℕ) (υ : Fin k → Fin (n + 2)) :
    M.P {ω | ∀ j : Fin k, M.U j ω = υ j} = (((n + 2 : ℕ) : ℝ≥0∞)⁻¹) ^ k := by
  let sets : ℕ → Set (Fin (n + 2)) := fun j => if h : j < k then {υ ⟨j, h⟩} else Set.univ
  have hset : {ω | ∀ j : Fin k, M.U j ω = υ j} = ⋂ j ∈ Finset.range k, M.U j ⁻¹' sets j := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range, Set.mem_preimage, sets]
    constructor
    · intro h j hj; rw [dite_eq_left hj]; exact h ⟨j, hj⟩
    · intro h j; have := h j.val j.isLt; rw [dite_eq_left j.isLt] at this; exact this
  rw [hset, M.indU.measure_inter_preimage_eq_mul (Finset.range k)
    (fun j _ => MeasurableSet.of_discrete)]
  rw [Finset.prod_congr rfl (g := fun _ => ((n + 2 : ℕ) : ℝ≥0∞)⁻¹)]
  · simp
  · intro j hj
    simp only [sets, dite_eq_left (Finset.mem_range.mp hj)]
    exact M.unifU j _

theorem atom (k : ℕ) (p : Perm (Fin (n + 2)) × (Fin k → Fin (n + 2))) :
    M.P (M.pre k ⁻¹' {p}) = M.P (M.X0 ⁻¹' {p.1}) * (((n + 2 : ℕ) : ℝ≥0∞)⁻¹) ^ k := by
  obtain ⟨x0, υ⟩ := p
  have hC : MeasurableSet {s : ℕ → Fin (n + 2) | ∀ j : Fin k, s j = υ j} := by
    have : {s : ℕ → Fin (n + 2) | ∀ j : Fin k, s j = υ j} =
        ⋂ j : Fin k, (fun s => s j) ⁻¹' {υ j} := by ext s; simp
    rw [this]; exact MeasurableSet.iInter (fun j => measurable_pi_apply _ MeasurableSet.of_discrete)
  have hset : M.pre k ⁻¹' {(x0, υ)} = M.X0 ⁻¹' {x0} ∩
      (fun ω j => M.U j ω) ⁻¹' {s | ∀ j : Fin k, s j = υ j} := by
    ext ω
    simp only [pre, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_inter_iff,
      Set.mem_ofPred_eq, funext_iff]
  rw [hset, M.ind0.measure_inter_preimage_eq_mul _ _ MeasurableSet.of_discrete hC]
  change _ * M.P {ω | ∀ j : Fin k, M.U j ω = υ j} = _
  rw [M.cyl_U]

theorem atom_succ (k : ℕ) (p : Perm (Fin (n + 2)) × (Fin k → Fin (n + 2))) (u : Fin (n + 2)) :
    M.P (M.pre k ⁻¹' {p} ∩ {ω | M.U k ω = u}) =
      M.P (M.pre k ⁻¹' {p}) * ((n + 2 : ℕ) : ℝ≥0∞)⁻¹ := by
  have hset : M.pre k ⁻¹' {p} ∩ {ω | M.U k ω = u} = M.pre (k + 1) ⁻¹' {(p.1, Fin.snoc p.2 u)} := by
    ext ω
    simp only [pre, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      Prod.ext_iff, funext_iff, Fin.forall_fin_succ', Fin.snoc_castSucc, Fin.snoc_last]
    simp only [Fin.val_castSucc, Fin.val_last]
    tauto
  rw [hset, M.atom, M.atom, pow_succ, mul_assoc]

theorem past_next (k : ℕ) (S : Set (Perm (Fin (n + 2)) × (Fin k → Fin (n + 2))))
    (V : Finset (Fin (n + 2))) :
    M.P (M.pre k ⁻¹' S ∩ {ω | M.U k ω ∈ V}) =
      M.P (M.pre k ⁻¹' S) * ((V.card : ℝ≥0∞) * ((n + 2 : ℕ) : ℝ≥0∞)⁻¹) := by
  classical
  let f : Ω → (Perm (Fin (n + 2)) × (Fin k → Fin (n + 2))) × Fin (n + 2) :=
    fun ω => (M.pre k ω, M.U k ω)
  have hfm : Measurable f := (M.measurable_pre k).prodMk (M.mU k)
  have h1 : M.pre k ⁻¹' S ∩ {ω | M.U k ω ∈ V} = f ⁻¹' ↑(S.toFinset ×ˢ V) := by
    ext ω; simp [f]
  have h2 : M.pre k ⁻¹' S = M.pre k ⁻¹' ↑S.toFinset := by simp
  rw [h1, ← sum_measure_preimage_singleton _ (fun _ _ => hfm MeasurableSet.of_discrete), h2,
    ← sum_measure_preimage_singleton _ (fun _ _ => M.measurable_pre k MeasurableSet.of_discrete),
    Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  have : ∀ u ∈ V, M.P (f ⁻¹' {(p, u)}) = M.P (M.pre k ⁻¹' {p}) * ((n + 2 : ℕ) : ℝ≥0∞)⁻¹ := by
    intro u _
    rw [← M.atom_succ k p u]
    congr 1; ext ω; simp [f, Prod.ext_iff]
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
  ring

/-- Lines 287–297, "ce qui donne une CM": `X` is a Markov chain for the driver
filtration, with kernel `P(g,h) = #{u : σ_u g = h}/d`. -/
theorem filteredMarkov :
    Exam2526FilteredMarkov M.P M.filtration M.X (exam2526ShuffleKernel (n + 2)) := by
  classical
  refine ⟨fun k y => ?_, fun k A hA y z => ?_⟩
  · have : {ω | M.X k ω = y} = M.pre k ⁻¹' {p | G k p = y} := by
      ext ω; simp [X_eq_G]
    rw [this]; exact ⟨_, MeasurableSet.of_discrete, rfl⟩
  · obtain ⟨S, -, rfl⟩ := (MeasurableSpace.measurableSet_comap).mp hA
    have hA' : M.pre k ⁻¹' S ∩ {ω | M.X k ω = y} = M.pre k ⁻¹' (S ∩ {p | G k p = y}) := by
      ext ω; simp [X_eq_G]
    have hset : M.pre k ⁻¹' S ∩ {ω | M.X k ω = y} ∩ {ω | M.X (k + 1) ω = z} =
        M.pre k ⁻¹' (S ∩ {p | G k p = y}) ∩ {ω | M.U k ω ∈
          Finset.univ.filter (fun u : Fin (n + 2) => exam2526Cyc u * y = z)} := by
      rw [← hA']
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ,
        true_and, X]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2⟩, by rw [← h2]; exact h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2⟩, by rw [h2]; exact h3⟩
    rw [hset, M.past_next, hA']
    unfold exam2526ShuffleKernel
    ring

end Exam2526ShuffleModel

end ProSto.Markov
