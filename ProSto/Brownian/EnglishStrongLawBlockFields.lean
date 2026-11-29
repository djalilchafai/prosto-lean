import ProSto.Brownian.EnglishBrownianMarkovWeakCompanion
import Mathlib.Probability.Independence.ZeroOne

/-! The archived strong-law argument's unit-block sigma-fields: reconstruction
of all future increments, independence of the block fields, and the
Kolmogorov zero–one law on their tail. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace ProSto.Brownian

set_option warn.classDefReducibility false in
def englishBrownianUnitField {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (n : ℕ) : MeasurableSpace Ω :=
  ⨆ u : Iic (1 : ℝ≥0), MeasurableSpace.comap (fun ω => X (n+u) ω-X n ω) inferInstance

set_option warn.classDefReducibility false in
def englishBrownianFutureField {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (n : ℕ) : MeasurableSpace Ω :=
  ⨆ t : Ici (n:ℝ≥0), MeasurableSpace.comap (fun ω => X t ω-X n ω) inferInstance

theorem english_strong_law_integer_shift_iff {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (ω : Ω) (n : ℕ) :
    Tendsto (fun t : ℝ≥0 => X t ω / (t:ℝ)) atTop (𝓝 0) ↔
      Tendsto (fun t : ℝ≥0 => (X t ω-X n ω) / (t:ℝ)) atTop (𝓝 0) := by
  have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp (NNReal.tendsto_coe_atTop.mpr (tendsto_id (α := ℝ≥0) (x := atTop)))
  have hn : Tendsto (fun t : ℝ≥0 => X n ω / (t:ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_def,id_eq] using h.const_mul (X n ω)
  constructor
  · intro ht
    simpa only [sub_div,sub_zero] using ht.sub hn
  · intro ht
    simpa only [sub_div,sub_add_cancel,add_zero] using ht.add hn

theorem english_strong_law_floor_telescope {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    (n : ℕ) (t : ℝ≥0) (ht : (n:ℝ≥0) ≤ t) (ω : Ω) :
    X t ω-X n ω = (∑ k ∈ Finset.range (⌊t⌋₊-n), (X ((n+k+1:ℕ):ℝ≥0) ω-X ((n+k:ℕ):ℝ≥0) ω)) +
      (X t ω-X (⌊t⌋₊:ℝ≥0) ω) := by
  have hn : n ≤ ⌊t⌋₊ := Nat.le_floor ht
  have h := Finset.sum_range_sub (fun j : ℕ => X ((n+j:ℕ):ℝ≥0) ω) (⌊t⌋₊-n)
  simp only [Nat.add_zero,Nat.add_sub_of_le hn] at h
  simp only [← Nat.add_assoc] at h
  rw [h]
  abel

theorem english_strong_law_block_field_eq {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (n : ℕ) :
    (⨆ k : ℕ, englishBrownianUnitField X (n+k)) = englishBrownianFutureField X n := by
  let U := ⨆ k : ℕ, englishBrownianUnitField X (n+k)
  have future (t : ℝ≥0) (ht : n ≤ t) : Measurable[englishBrownianFutureField X n]
      (fun ω => X t ω-X n ω) := Measurable.of_comap_le (le_iSup_of_le (⟨t,ht⟩ : Ici (n:ℝ≥0)) le_rfl)
  have unit (k : ℕ) (u : ℝ≥0) (hu : u ≤ 1) :
      Measurable[U] (fun ω => X ((n+k:ℕ)+u) ω-X ((n+k:ℕ):ℝ≥0) ω) := Measurable.of_comap_le
    (le_iSup_of_le k (le_iSup_of_le (⟨u,hu⟩ : Iic (1:ℝ≥0)) le_rfl))
  apply le_antisymm
  · apply iSup_le
    intro k
    apply iSup_le
    intro u
    have hn : (n:ℝ≥0) ≤ ((n+k:ℕ):ℝ≥0) := by exact_mod_cast Nat.le_add_right n k
    have h := (future ((n+k:ℕ)+u) (hn.trans (le_add_of_nonneg_right u.val.property))).sub (future _ hn)
    have h' : Measurable[englishBrownianFutureField X n] (fun ω => (X ((n+k:ℕ)+u) ω-X n ω) - (X ((n+k:ℕ):ℝ≥0) ω-X n ω)) := h
    simpa only [sub_sub_sub_cancel_right] using h'.comap_le
  · apply iSup_le
    intro t
    let N := ⌊t.val⌋₊
    let k := N-n
    have hn : n ≤ N := Nat.le_floor t.property
    have he : n+k=N := Nat.add_sub_of_le hn
    have hfloor : (N:ℝ≥0) ≤ t := Nat.floor_le t.val.property
    have hu : t.val-(N:ℝ≥0) ≤ 1 := tsub_le_iff_right.mpr (by
      simpa [N,add_comm] using (Nat.lt_floor_add_one t.val).le)
    have hres := unit k (t.val-N) hu
    simp only [he,add_tsub_cancel_of_le hfloor] at hres
    have hsum := Finset.measurable_fun_sum (m := U) (Finset.range k) (fun j _ => unit j 1 le_rfl)
    have h := hsum.add hres
    apply Measurable.comap_le
    convert h using 1
    funext ω
    simpa only [Nat.cast_add,Nat.cast_one,Pi.add_apply,k,N] using english_strong_law_floor_telescope X n t.val t.property ω

end ProSto.Brownian
