import Mathlib

/-!
# Local oscillations exclude monotone intervals

Source: `ch-brownien.tex`, proof of `bmprop` (v), lines 710–714. The source
combines two-sided oscillation on every right-neighborhood of every
nonnegative rational time with the intermediate increment structure, and
concludes that no non-singleton interval is monotone. This file formalizes
that final deterministic implication. The probabilistic derivation of the
local oscillations is not part of this module.
-/

open scoped NNReal

namespace ProSto.Brownian

/-- Interpret a nonnegative rational time as a nonnegative real time. -/
private def ratTime (q : ℚ) (hq : 0 ≤ (q : ℝ)) : ℝ≥0 := ⟨q, hq⟩

/-- Local two-sided oscillation, stated in the same infimum/supremum form as
the source: every positive right-neighborhood of each nonnegative rational
time contains values strictly below and above the value at that time. -/
def HasRationalRightOscillation (f : ℝ≥0 → ℝ) : Prop :=
  ∀ (q : ℚ) (hq : 0 ≤ (q : ℝ)) (ε : ℝ≥0), 0 < ε →
    let qn := ratTime q hq
    sInf (f '' Set.Icc qn (qn + ε)) < f qn ∧
      f qn < sSup (f '' Set.Icc qn (qn + ε))

/-- A path with the source's rational-time local oscillations cannot be
monotone on any non-singleton closed interval. -/
theorem no_monotoneOn_nontrivial_interval
    (f : ℝ≥0 → ℝ) (hf : Continuous f)
    (hosc : HasRationalRightOscillation f)
    (a b : ℝ≥0) (hab : a < b) : ¬ MonotoneOn f (Set.Icc a b) := by
  intro hmono
  obtain ⟨q, haq, hqb⟩ := exists_rat_btwn (show (a : ℝ) < b by exact_mod_cast hab)
  have hq0 : 0 ≤ (q : ℝ) := by
    have ha0 : 0 ≤ (a : ℝ) := by positivity
    linarith
  let qn : ℝ≥0 := ratTime q hq0
  have haq' : a < qn := by
    change (a : ℝ) < (q : ℝ)
    exact haq
  have hqb' : qn < b := by
    change (q : ℝ) < (b : ℝ)
    exact hqb
  let ε : ℝ≥0 := ⟨(b : ℝ) - qn, sub_nonneg.mpr (le_of_lt hqb')⟩
  have hε : 0 < ε := by
    apply NNReal.coe_pos.mp
    change 0 < (b : ℝ) - qn
    exact sub_pos.mpr hqb'
  have hright : qn + ε = b := by
    apply NNReal.coe_injective
    change (qn : ℝ) + ((b : ℝ) - qn) = b
    exact add_sub_cancel (qn : ℝ) (b : ℝ)
  obtain ⟨hInf, _hSup⟩ := hosc q hq0 ε hε
  have hcompact : IsCompact (f '' Set.Icc qn (qn + ε)) :=
    isCompact_Icc.image hf
  have hIcc : (Set.Icc qn (qn + ε)).Nonempty :=
    ⟨qn, ⟨le_rfl, le_add_of_nonneg_right (le_of_lt hε)⟩⟩
  have himage : (f '' Set.Icc qn (qn + ε)).Nonempty :=
    Set.image_nonempty.mpr hIcc
  obtain ⟨v, hv, hvs⟩ :=
    (csInf_lt_iff hcompact.bddBelow himage).mp hInf
  rcases hv with ⟨s, hs, rfl⟩
  have hsa : a ≤ s := le_trans (le_of_lt haq') hs.1
  have hsb : s ≤ b := by simpa [hright] using hs.2
  have hqa : a ≤ qn := le_of_lt haq'
  have hqb'' : qn ≤ b := le_of_lt hqb'
  have hmono' := hmono ⟨hqa, hqb''⟩ ⟨hsa, hsb⟩ hs.1
  exact (not_le_of_gt hvs) hmono'

/-- A path with the source's rational-time local oscillations cannot be
antitone on any non-singleton closed interval. -/
theorem no_antitoneOn_nontrivial_interval
    (f : ℝ≥0 → ℝ) (hf : Continuous f)
    (hosc : HasRationalRightOscillation f)
    (a b : ℝ≥0) (hab : a < b) : ¬ AntitoneOn f (Set.Icc a b) := by
  intro hanti
  obtain ⟨q, haq, hqb⟩ := exists_rat_btwn (show (a : ℝ) < b by exact_mod_cast hab)
  have hq0 : 0 ≤ (q : ℝ) := by
    have ha0 : 0 ≤ (a : ℝ) := by positivity
    linarith
  let qn : ℝ≥0 := ratTime q hq0
  have haq' : a < qn := by
    change (a : ℝ) < (q : ℝ)
    exact haq
  have hqb' : qn < b := by
    change (q : ℝ) < (b : ℝ)
    exact hqb
  let ε : ℝ≥0 := ⟨(b : ℝ) - qn, sub_nonneg.mpr (le_of_lt hqb')⟩
  have hε : 0 < ε := by
    apply NNReal.coe_pos.mp
    change 0 < (b : ℝ) - qn
    exact sub_pos.mpr hqb'
  have hright : qn + ε = b := by
    apply NNReal.coe_injective
    change (qn : ℝ) + ((b : ℝ) - qn) = b
    exact add_sub_cancel (qn : ℝ) (b : ℝ)
  obtain ⟨_hInf, hSup⟩ := hosc q hq0 ε hε
  have hcompact : IsCompact (f '' Set.Icc qn (qn + ε)) :=
    isCompact_Icc.image hf
  have hIcc : (Set.Icc qn (qn + ε)).Nonempty :=
    ⟨qn, ⟨le_rfl, le_add_of_nonneg_right (le_of_lt hε)⟩⟩
  have himage : (f '' Set.Icc qn (qn + ε)).Nonempty :=
    Set.image_nonempty.mpr hIcc
  obtain ⟨v, hv, htv⟩ :=
    (lt_csSup_iff hcompact.bddAbove himage).mp hSup
  rcases hv with ⟨t, ht, rfl⟩
  have hta : a ≤ t := le_trans (le_of_lt haq') ht.1
  have htb : t ≤ b := by simpa [hright] using ht.2
  have hqa : a ≤ qn := le_of_lt haq'
  have hqb'' : qn ≤ b := le_of_lt hqb'
  have hanti' := hanti ⟨hqa, hqb''⟩ ⟨hta, htb⟩ ht.1
  exact (not_le_of_gt htv) hanti'

/-- Source-facing conclusion: neither monotonicity direction can hold on a
non-singleton interval. -/
theorem no_monotone_or_antitoneOn_nontrivial_interval
    (f : ℝ≥0 → ℝ) (hf : Continuous f)
    (hosc : HasRationalRightOscillation f)
    (a b : ℝ≥0) (hab : a < b) :
    ¬ MonotoneOn f (Set.Icc a b) ∧ ¬ AntitoneOn f (Set.Icc a b) :=
  ⟨no_monotoneOn_nontrivial_interval f hf hosc a b hab,
    no_antitoneOn_nontrivial_interval f hf hosc a b hab⟩

end ProSto.Brownian
