import ProSto.Martingales.SourcePartiel2425ConvergenceIffBracket

/-!
# Partiel 2024–2025, question 2(a): the full printed jump chain (corrected source v2)

Source: `partiel-prosto-2024-2025.tex` (corrected source v2), solution of question 2(a),
lines 555–561:

  on `{1 ≤ S_a < ∞}`,
  `|M²_{S_a} - M²_{S_a-1}| ≤ (ΔM)²_{S_a} + 2√a |(ΔM)_{S_a}| ≤ 2 sup_n (ΔM)²_n + a`.

The first link and the outer bound were already formalized in
`ProSto.Martingales.source_partiel2425_jump_integrable` /
`ProSto.Martingales.partiel2425_jumpInd_le`; this module adds the missing middle link
`(ΔM)²_{S_a} + 2√a|(ΔM)_{S_a}| ≤ 2 sup_n (ΔM)²_n + a` and packages the whole chain, on the
same objects: `S_a = partiel2425S M a`, `|M²_{S_a} - M²_{S_a-1}| = partiel2425Jump M S_a`,
`(ΔM)_{S_a} = M_{S_a} - M_{S_a-1}` (evaluated through `untopA`, meaningful on
`{1 ≤ S_a < ∞}`), and `sup_n (ΔM)²_n = partiel2425SupJump M = ⨆ n, ofReal ((M_{n+1}-M_n)²)`
(in `ℝ≥0∞`, since the supremum may be infinite). No hypothesis on `a` is needed for these
pointwise inequalities (the source has `a > 0`; for `a > 0` they are exactly the printed ones).
-/

open MeasureTheory
open scoped ENNReal

namespace ProSto.Martingales

variable {Ω : Type*}

/-- Real algebra behind the middle link: `x² + 2√a|x| ≤ 2x² + a` (from `2√a|x| ≤ x² + a`). -/
theorem source_v2_partiel2425_middle_alg (x a : ℝ) (ha : 0 ≤ a) :
    x ^ 2 + 2 * Real.sqrt a * |x| ≤ 2 * x ^ 2 + a := by
  have hs : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
  have hx : |x| ^ 2 = x ^ 2 := sq_abs x
  nlinarith [sq_nonneg (|x| - Real.sqrt a)]

/-- Middle link in `ℝ≥0∞`, for an arbitrary increment index (any real `a`). -/
theorem source_v2_partiel2425_middle_le_sup (M : ℕ → Ω → ℝ) (a : ℝ) (ω : Ω) (m : ℕ) :
    ENNReal.ofReal ((M (m + 1) ω - M m ω) ^ 2 +
        2 * Real.sqrt a * |M (m + 1) ω - M m ω|) ≤
      2 * partiel2425SupJump M ω + ENNReal.ofReal a := by
  set x := M (m + 1) ω - M m ω
  have halg : x ^ 2 + 2 * Real.sqrt a * |x| ≤ 2 * x ^ 2 + max a 0 := by
    rcases le_total 0 a with ha | ha
    · rw [max_eq_left ha]; exact source_v2_partiel2425_middle_alg x a ha
    · rw [max_eq_right ha, Real.sqrt_eq_zero'.mpr ha]; nlinarith [sq_nonneg x]
  calc ENNReal.ofReal (x ^ 2 + 2 * Real.sqrt a * |x|)
      ≤ ENNReal.ofReal (2 * x ^ 2 + max a 0) := ENNReal.ofReal_le_ofReal halg
    _ = ENNReal.ofReal (2 * x ^ 2) + ENNReal.ofReal (max a 0) :=
        ENNReal.ofReal_add (by positivity) (le_max_right _ _)
    _ = 2 * ENNReal.ofReal (x ^ 2) + ENNReal.ofReal a := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_max,
          ENNReal.ofReal_zero, max_eq_left zero_le]
    _ ≤ 2 * partiel2425SupJump M ω + ENNReal.ofReal a := by
        have hsup : ENNReal.ofReal (x ^ 2) ≤ partiel2425SupJump M ω :=
          le_iSup (fun n => ENNReal.ofReal ((M (n + 1) ω - M n ω) ^ 2)) m
        gcongr

/-- **Missing middle link** (lines 558–560), suggested statement of the packet: on
`{S_a = m+1}`, `(ΔM)²_{S_a} + 2√a|(ΔM)_{S_a}| ≤ 2 sup_n (ΔM)²_n + a`. -/
theorem source_partiel2425_jump_middle_le (M : ℕ → Ω → ℝ) (a : ℝ) (ha : 0 < a) :
    ∀ ω (m : ℕ), partiel2425S M a ω = ((m + 1 : ℕ) : WithTop ℕ) →
      ENNReal.ofReal ((M (m + 1) ω - M m ω) ^ 2 +
          2 * Real.sqrt a * |M (m + 1) ω - M m ω|) ≤
        2 * (⨆ n, ENNReal.ofReal ((M (n + 1) ω - M n ω) ^ 2)) + ENNReal.ofReal a := by
  have _ := ha
  intro ω m _
  exact source_v2_partiel2425_middle_le_sup M a ω m

/-- **Full printed chain** of the corrected source v2 (lines 555–561): for every `ω` in
`{1 ≤ S_a < ∞}`, writing `(ΔM)_{S_a} = M_{S_a} - M_{S_a-1}`,
`|M_{S_a-1}| ≤ √a`,
`|M²_{S_a}-M²_{S_a-1}| ≤ (ΔM)²_{S_a} + 2√a|(ΔM)_{S_a}|` and
`(ΔM)²_{S_a} + 2√a|(ΔM)_{S_a}| ≤ 2 sup_n (ΔM)²_n + a` (the last one in `ℝ≥0∞`, the sup
being possibly infinite), whence also `|M²_{S_a}-M²_{S_a-1}| ≤ 2 sup_n (ΔM)²_n + a`. -/
theorem source_v2_partiel2425_jump_chain (M : ℕ → Ω → ℝ) (a : ℝ) (ha : 0 < a) (ω : Ω)
    (hS : 1 ≤ partiel2425S M a ω ∧ partiel2425S M a ω < ⊤) :
    |M ((partiel2425S M a ω).untopA - 1) ω| ≤ Real.sqrt a ∧
    partiel2425Jump M (partiel2425S M a) ω ≤
      (M (partiel2425S M a ω).untopA ω - M ((partiel2425S M a ω).untopA - 1) ω) ^ 2 +
        2 * Real.sqrt a *
          |M (partiel2425S M a ω).untopA ω - M ((partiel2425S M a ω).untopA - 1) ω| ∧
    ENNReal.ofReal
        ((M (partiel2425S M a ω).untopA ω - M ((partiel2425S M a ω).untopA - 1) ω) ^ 2 +
          2 * Real.sqrt a *
            |M (partiel2425S M a ω).untopA ω - M ((partiel2425S M a ω).untopA - 1) ω|) ≤
      2 * (⨆ n, ENNReal.ofReal ((M (n + 1) ω - M n ω) ^ 2)) + ENNReal.ofReal a ∧
    ENNReal.ofReal (partiel2425Jump M (partiel2425S M a) ω) ≤
      2 * (⨆ n, ENNReal.ofReal ((M (n + 1) ω - M n ω) ^ 2)) + ENNReal.ofReal a := by
  have _ := ha
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : WithTop ℕ) = partiel2425S M a ω := by
    rcases partiel2425_withTop_cases (partiel2425S M a ω) with h | ⟨j, h⟩
    · exact absurd h hS.2.ne
    · exact ⟨j, h.symm⟩
  have hj1 : 1 ≤ j := by
    have := hS.1; rw [← hj] at this; exact_mod_cast this
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  have hm : (m : WithTop ℕ) < partiel2425S M a ω := by
    rw [← hj]; exact_mod_cast Nat.lt_succ_self m
  have hy := partiel2425_before_S M a ω m hm
  obtain ⟨h1, h2, -⟩ := partiel2425_jump_alg (M (m + 1) ω) (M m ω) a hy
  have hJ : partiel2425Jump M (partiel2425S M a) ω = |M (m + 1) ω ^ 2 - M m ω ^ 2| := by
    simp only [partiel2425Jump, ← hj, partiel2425_untopA_coe, Nat.add_sub_cancel]
  have hU : (partiel2425S M a ω).untopA = m + 1 := by
    rw [← hj]; rfl
  rw [hU, Nat.add_sub_cancel, hJ]
  have hmid := source_v2_partiel2425_middle_le_sup M a ω m
  refine ⟨Real.abs_le_sqrt hy, h1.trans h2, hmid, ?_⟩
  exact (ENNReal.ofReal_le_ofReal (h1.trans h2)).trans hmid

end ProSto.Martingales
