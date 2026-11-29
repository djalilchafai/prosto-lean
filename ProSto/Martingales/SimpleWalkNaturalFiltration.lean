import ProSto.Martingales.SimpleWalkIncrementFiltration

/-!
# The walk's natural filtration is its increment-history filtration

Source: `ch-martingales.tex:martrepr`, equality of the two canonical pasts.
The proof recovers every increment by a difference and every position by a
finite sum, without adding a filtration equality as a premise.
-/
open MeasureTheory
noncomputable section
namespace ProSto.Martingales
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

omit mΩ in
def simpleWalkPath (Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n, Z k ω

omit mΩ in
@[simp] theorem simpleWalkPath_zero (Z : ℕ → Ω → ℝ) : simpleWalkPath Z 0 = 0 := by
  funext ω
  simp [simpleWalkPath]

omit mΩ in
theorem simpleWalkPath_increment (Z : ℕ → Ω → ℝ) (n : ℕ) :
    (fun ω => simpleWalkPath Z (n + 1) ω - simpleWalkPath Z n ω) = Z n := by
  funext ω
  simp [simpleWalkPath, Finset.sum_range_succ]

theorem simpleWalkPath_measurable
    (Z : ℕ → Ω → ℝ) (hZ : ∀ n, Measurable (Z n)) (n : ℕ) :
    Measurable (simpleWalkPath Z n) :=
  Finset.measurable_sum _ (fun k _ => hZ k)

theorem simpleWalkPath_stronglyAdapted
    (Z : ℕ → Ω → ℝ) (hZ : ∀ n, Measurable (Z n)) :
    StronglyAdapted (simpleWalkIncrementFiltration Z hZ) (simpleWalkPath Z) := by
  intro n
  let : MeasurableSpace Ω := simpleWalkIncrementFiltration Z hZ n
  have hm : Measurable (simpleWalkIncrementHistory Z n) := by
    change Measurable[simpleWalkPastSigma (simpleWalkIncrementHistory Z n)] _
    rw [simpleWalkPastSigma_eq_comap]
    exact comap_measurable _
  have hs := Finset.stronglyMeasurable_sum (Finset.range n) (fun k hk =>
    ((measurable_pi_apply (⟨k, Finset.mem_range.mp hk⟩ : Fin n)).comp hm).stronglyMeasurable)
  convert hs using 1
  funext ω
  simp [simpleWalkPath]

/-- The exact canonical filtration of the walk, not an assumed replacement. -/
theorem simpleWalk_naturalFiltration_eq_incrementFiltration
    (Z : ℕ → Ω → ℝ) (hZ : ∀ n, Measurable (Z n)) :
    Filtration.natural (simpleWalkPath Z)
      (fun n => (simpleWalkPath_measurable Z hZ n).stronglyMeasurable) =
      simpleWalkIncrementFiltration Z hZ := by
  let ℱ := simpleWalkIncrementFiltration Z hZ
  let 𝒢 := Filtration.natural (simpleWalkPath Z)
    (fun n => (simpleWalkPath_measurable Z hZ n).stronglyMeasurable)
  have hXa := simpleWalkPath_stronglyAdapted Z hZ
  have hXn := Filtration.stronglyAdapted_natural
    (fun n => (simpleWalkPath_measurable Z hZ n).stronglyMeasurable)
  apply Filtration.ext
  funext n
  apply le_antisymm
  · change (⨆ j ≤ n, MeasurableSpace.comap (simpleWalkPath Z j) inferInstance) ≤ ℱ n
    apply iSup₂_le
    intro j hj
    exact ((hXa j).mono (ℱ.mono hj)).measurable.comap_le
  · have hzPast : Measurable[𝒢 n] (simpleWalkIncrementHistory Z n) := by
      let : MeasurableSpace Ω := 𝒢 n
      apply measurable_pi_iff.mpr
      intro i
      have hi : i.val + 1 ≤ n := i.isLt
      have ha := ((hXn (i.val + 1)).mono (𝒢.mono hi)).measurable
      have hb := ((hXn i.val).mono (𝒢.mono (Nat.le_of_lt i.isLt))).measurable
      have hd := ha.sub hb
      change Measurable (fun ω => simpleWalkPath Z (i.val + 1) ω -
        simpleWalkPath Z i.val ω) at hd
      rw [simpleWalkPath_increment] at hd
      exact hd
    change simpleWalkPastSigma (simpleWalkIncrementHistory Z n) ≤ 𝒢 n
    rw [simpleWalkPastSigma_eq_comap]
    exact hzPast.comap_le

end ProSto.Martingales
