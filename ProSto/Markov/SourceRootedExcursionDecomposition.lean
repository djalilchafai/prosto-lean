import Mathlib.Data.Nat.Nth
import ProSto.Markov.SourceWeakMarkovComplete

/-! The pathwise excursion decomposition of `ch-markov.tex`, lines 667–669. -/

open MeasureTheory Set
namespace ProSto.Markov

variable {E Ω : Type*}

/-- The segment of w from a through b is a completed excursion rooted at x. -/
def isRootedExcursion (w : ℕ → E) (x : E) (a b : ℕ) : Prop :=
  a < b ∧ w a = x ∧ w b = x ∧ ∀ t, a < t → t < b → w t ≠ x

/-- The complete list of cuts starts at time zero. In the finite case, after
the final cut the remaining infinite segment never reaches the root again. -/
def hasRootedExcursionDecomposition (w : ℕ → E) (x : E) : Prop :=
  (∃ cut : ℕ → ℕ, StrictMono cut ∧ cut 0 = 0 ∧ Set.range cut = {t | w t = x} ∧
    ∀ i, isRootedExcursion w x (cut i) (cut (i+1))) ∨
  (∃ (k : ℕ) (cut : Fin (k+1) → ℕ), StrictMono cut ∧ cut 0 = 0 ∧
    Set.range cut = {t | w t = x} ∧
    (∀ i : Fin k, isRootedExcursion w x (cut i.castSucc) (cut i.succ)) ∧
    (w (cut (Fin.last k)) = x ∧ ∀ t, cut (Fin.last k) < t → w t ≠ x))

private theorem excursion_between_cuts {ι : Type*} [LinearOrder ι] {w : ℕ → E} {x : E}
    {cut : ι → ℕ} (order : StrictMono cut) (covers : Set.range cut = {t | w t = x})
    {i j : ι} (hij : i < j) (neighbors : ∀ h, i < h → h < j → False) :
    isRootedExcursion w x (cut i) (cut j) := by
  have visits (h : ι) : w (cut h) = x := covers.le (Set.mem_range_self h)
  refine ⟨order hij, visits i, visits j, ?_⟩
  intro t h₁ h₂ ht
  obtain ⟨h, rfl⟩ : t ∈ Set.range cut := covers.symm ▸ ht
  exact neighbors h (order.lt_iff_lt.mp h₁) (order.lt_iff_lt.mp h₂)

/-- Every trajectory starting at x admits the stated decomposition, including
zero completed excursions and infinitely many one-step excursions. -/
theorem rootedExcursion_path_decomposition (w : ℕ → E) (x : E) (h0 : w 0 = x) :
    hasRootedExcursionDecomposition w x := by
  classical
  let visits := {t | w t = x}
  have zeroMem : 0 ∈ visits := h0
  by_cases hf : visits.Finite
  · right
    let s := hf.toFinset
    have hc : 0 < s.card := Finset.card_pos.mpr ⟨0, hf.mem_toFinset.mpr zeroMem⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
    let cut := s.orderEmbOfFin hk
    have covers : Set.range cut = visits := (Finset.range_orderEmbOfFin s hk).trans hf.coe_toFinset
    obtain ⟨j, hj⟩ : 0 ∈ Set.range cut := covers.symm ▸ zeroMem
    have start : cut 0 = 0 := Nat.eq_zero_of_le_zero ((cut.monotone (Fin.zero_le j)).trans hj.le)
    refine ⟨k, cut, cut.strictMono, start, covers, ?_, ?_, ?_⟩
    · intro i
      apply excursion_between_cuts cut.strictMono covers Fin.castSucc_lt_succ
      intro h ha hb
      change i.val < h.val at ha
      change h.val < i.val + 1 at hb
      omega
    · exact covers.le (Set.mem_range_self (Fin.last k))
    · intro t ht hx
      obtain ⟨i, rfl⟩ : t ∈ Set.range cut := covers.symm ▸ hx
      exact (not_lt_of_ge (cut.monotone (Fin.le_last i))) ht
  · left
    let cut := Nat.nth (fun t => w t = x)
    have order : StrictMono cut := Nat.nth_strictMono hf
    have covers : Set.range cut = visits := Nat.range_nth_of_infinite hf
    obtain ⟨j, hj⟩ : 0 ∈ Set.range cut := covers.symm ▸ zeroMem
    have start : cut 0 = 0 := Nat.eq_zero_of_le_zero ((order.monotone (Nat.zero_le j)).trans hj.le)
    refine ⟨cut, order, start, covers, ?_⟩
    intro i
    apply excursion_between_cuts order covers (Nat.lt_succ_self i)
    omega

/-- Each time belongs to the excursion starting at the most recent visit to x.
The subsequent boundary is either a genuine return after t or an infinite
tail with no further visit. This convention puts a shared endpoint into
the excursion that begins there. -/
theorem rootedExcursion_unique_cover (w : ℕ → E) (x : E) (h0 : w 0 = x) (t : ℕ) :
    ∃! a : ℕ, a ≤ t ∧ w a = x ∧ (∀ j, a < j → j ≤ t → w j ≠ x) ∧
      ((∃ b, t < b ∧ isRootedExcursion w x a b) ∨ (∀ j, a < j → w j ≠ x)) := by
  classical
  let a := Nat.findGreatest (fun i => w i = x) t
  have ha : a ≤ t := Nat.findGreatest_le _
  have hx : w a = x := Nat.findGreatest_spec (P := fun i => w i = x) (Nat.zero_le t) h0
  have gap : ∀ j, a < j → j ≤ t → w j ≠ x :=
    fun _ hj ht => Nat.findGreatest_is_greatest hj ht
  refine ⟨a, ⟨ha, hx, gap, ?_⟩, ?_⟩
  · by_cases future : ∃ j, a < j ∧ w j = x
    · let b := Nat.find future
      have hb : a < b ∧ w b = x := Nat.find_spec future
      refine Or.inl ⟨b, lt_of_not_ge (fun h => gap b hb.1 h hb.2), hb.1, hx, hb.2, ?_⟩
      intro i hi hib hiw
      exact Nat.find_min future hib ⟨hi, hiw⟩
    · exact Or.inr (fun j hj hw => future ⟨j, hj, hw⟩)
  · rintro b ⟨hbt, hbx, hgap, _⟩
    exact Nat.le_antisymm (Nat.le_findGreatest hbt hbx)
      (le_of_not_gt (fun h => hgap a h ha hx))

/-- The original sample-space process with initial law δₓ has this path
decomposition almost surely. -/
theorem markov_rootedExcursion_decomposition [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSingletonClass E] (S : SourceMarkovProcess Ω E) (x : E)
    (hstart : S.initialLaw = constructCmPointInitialLaw x) :
    ∀ᵐ ω ∂S.measure, hasRootedExcursionDecomposition (S.trajectory ω) x := by
  have := S.probability
  have h : ∀ᵐ ω ∂S.measure, S.trajectory ω 0 = x := by
    apply (mem_ae_iff_prob_eq_one ((measurableSet_singleton x).preimage
      ((measurable_pi_apply 0).comp S.measurable_trajectory))).mpr
    change S.measure {ω | S.trajectory ω 0 = x} = 1
    simp [S.initial_atom, hstart, constructCmPointInitialLaw]
  filter_upwards [h] with ω hω
  exact rootedExcursion_path_decomposition (S.trajectory ω) x hω

end ProSto.Markov
