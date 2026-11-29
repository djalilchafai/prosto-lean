import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.MeasureTheory.MeasurableSpace.Card
import Mathlib.Topology.Instances.CantorSet
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.SetTheory.Cardinal.Continuum
import ProSto.Conditioning.SourceCountablyGeneratedCardinalBound

/-! Source occurrence `ch-conditionnement.tex:claim-669-129`, lines 669–712.

This file establishes the Lebesgue-null Cantor set used in the source's
completion argument. -/

namespace ProSto.Conditioning
open MeasureTheory Filter Topology
open Cardinal

private theorem source_preCantorSet_isCompact (n : ℕ) :
    IsCompact (preCantorSet n) := by
  induction n with
  | zero => simpa [preCantorSet] using isCompact_Icc
  | succ n ih =>
      rw [preCantorSet_succ]
      exact (ih.image (by fun_prop)).union (ih.image (by fun_prop))

/-- The volume of the order-`n` pre-Cantor set is bounded by `(2/3)^n`. -/
theorem source_preCantorSet_volume_le (n : ℕ) :
    volume (preCantorSet n) ≤ ENNReal.ofReal ((2 / 3 : ℝ) ^ n) := by
  induction n with
  | zero => simp [preCantorSet]
  | succ n ih =>
      rw [preCantorSet_succ]
      let f : ℝ →L[ℝ] ℝ := (1 / 3 : ℝ) • ContinuousLinearMap.id ℝ ℝ
      let c : ℝ := 2 / 3
      have hleft : (fun x : ℝ => x / 3) '' preCantorSet n = f '' preCantorSet n := by
        congr 1
        ext x
        simp [f, div_eq_mul_inv]
        ring
      have hright : (fun x : ℝ => (2 + x) / 3) '' preCantorSet n =
          (fun x : ℝ => c + x) '' (f '' preCantorSet n) := by
        ext y
        simp only [Set.mem_image]
        constructor
        · rintro ⟨x, hx, rfl⟩
          refine ⟨x / 3, ?_, ?_⟩
          · exact ⟨x, hx, by simp [f, div_eq_mul_inv]; ring⟩
          · simp [c, div_eq_mul_inv]
            ring
        · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
          exact ⟨x, hx, by simp [c, f, div_eq_mul_inv]; ring⟩
      rw [hleft, hright]
      have htransImage :
          volume ((fun x : ℝ => c + x) '' (f '' preCantorSet n)) =
            volume (f '' preCantorSet n) := by
        have htrans := Measure.IsAddLeftInvariant.map_add_left_eq_self (μ := volume) c
        have hcompact := (source_preCantorSet_isCompact n).image f.continuous
        have hmeas := hcompact.measurableSet
        have hcontAdd : Continuous (fun x : ℝ => c + x) := continuous_const.add continuous_id
        have hmeasTrans := hcompact.image hcontAdd |>.measurableSet
        have hmeasAdd : Measurable (fun x : ℝ => c + x) :=
          measurable_const.add measurable_id
        calc
          volume ((fun x : ℝ => c + x) '' (f '' preCantorSet n))
              = (Measure.map (fun x : ℝ => c + x) volume)
                  ((fun x : ℝ => c + x) '' (f '' preCantorSet n)) := by
                    exact congrArg (fun μ : Measure ℝ => μ
                      ((fun x : ℝ => c + x) '' (f '' preCantorSet n))) htrans.symm
          _ = volume (f '' preCantorSet n) := by
            rw [Measure.map_apply hmeasAdd hmeasTrans]
            simp
      calc
        volume (f '' preCantorSet n ∪
            (fun x : ℝ => c + x) '' (f '' preCantorSet n))
            ≤ volume (f '' preCantorSet n) +
                volume ((fun x : ℝ => c + x) '' (f '' preCantorSet n)) := measure_union_le _ _
        _ = 2 * volume (f '' preCantorSet n) := by
          rw [htransImage]
          ring
        _ = ENNReal.ofReal (2 / 3 : ℝ) * volume (preCantorSet n) := by
          rw [Measure.addHaar_image_continuousLinearMap volume f]
          simp [f]
          calc
            2 * ((3 : ENNReal)⁻¹ * volume (preCantorSet n)) =
                ((3 : ENNReal)⁻¹ * 2) * volume (preCantorSet n) := by ring
            _ = ENNReal.ofReal (2 / 3 : ℝ) * volume (preCantorSet n) := by
              rw [show ((3 : ENNReal)⁻¹ * 2) = ENNReal.ofReal (2 / 3 : ℝ) by
                rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 3)]
                rw [div_eq_mul_inv]
                norm_num
                ring]
        _ ≤ ENNReal.ofReal (2 / 3 : ℝ) * ENNReal.ofReal ((2 / 3 : ℝ) ^ n) := by
          gcongr
        _ = ENNReal.ofReal ((2 / 3 : ℝ) ^ (n + 1)) := by
          rw [pow_succ]
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1 <;> ring
/-- The ternary Cantor set has Lebesgue measure zero. -/
theorem source_cantorSet_volume_eq_zero : volume cantorSet = 0 := by
  apply le_antisymm
  · have hle (n : ℕ) : volume cantorSet ≤ ENNReal.ofReal ((2 / 3 : ℝ) ^ n) :=
      (measure_mono (Set.iInter_subset _ n)).trans (source_preCantorSet_volume_le n)
    have hpow : Tendsto (fun n : ℕ => ((2 / 3 : ℝ) ^ n)) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num : |(2 / 3 : ℝ)| < 1)
    have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal ((2 / 3 : ℝ) ^ n)) atTop (𝓝 0) :=
      by simpa using ENNReal.tendsto_ofReal hpow
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim
      (Filter.Eventually.of_forall hle)
  · exact bot_le

/-- The power set of the Cantor set has cardinal strictly larger than the
continuum, by Cantor's theorem. This makes the cardinal comparison in the
source completion argument explicit. -/
theorem source_cantorSet_powerSet_cardinal_gt_continuum :
    #(Set {x : ℝ // x ∈ cantorSet}) > Cardinal.continuum.{0} := by
  let C := {x : ℝ // x ∈ cantorSet}
  have hC : #C = Cardinal.continuum.{0} := by
    calc
      #C = #(ℕ → Bool) := Cardinal.mk_congr cantorSetHomeomorphNatToBool.toEquiv
      _ = Cardinal.continuum.{0} := by simp [Cardinal.mk_pi, Cardinal.mk_bool]
  change #(Set C) > Cardinal.continuum.{0}
  rw [Cardinal.mk_set, hC]
  exact Cardinal.cantor Cardinal.continuum.{0}

/-- The Lebesgue completion on the real line is not countably generated. -/
theorem source_realLebesgueCompletion_not_countablyGenerated :
    ¬ MeasurableSpace.CountablyGenerated (NullMeasurableSpace ℝ volume) := by
  intro hgen
  letI : MeasurableSpace.CountablyGenerated (NullMeasurableSpace ℝ volume) := hgen
  let C := {x : ℝ // x ∈ cantorSet}
  have hC : #C = 𝔠 := by
    calc
      #C = #(ℕ → Bool) := Cardinal.mk_congr cantorSetHomeomorphNatToBool.toEquiv
      _ = 𝔠 := by simp [Cardinal.mk_pi, Cardinal.mk_bool]
  let encode : Set C →
      {s : Set (NullMeasurableSpace ℝ volume) // MeasurableSet s} := fun s =>
    ⟨Subtype.val '' s, by
      apply NullMeasurableSet.of_null
      apply measure_mono_null ?_ source_cantorSet_volume_eq_zero
      rintro x ⟨y, hy, rfl⟩
      exact y.property⟩
  have hencode : Function.Injective encode := by
    intro s t h
    have himg : Subtype.val '' s = Subtype.val '' t := congrArg Subtype.val h
    exact (Set.image_injective.mpr Subtype.val_injective) himg
  have hlower : 2 ^ 𝔠 ≤
      #{s : Set (NullMeasurableSpace ℝ volume) // MeasurableSet s} := by
    calc
      2 ^ 𝔠 = #(Set C) := by rw [Cardinal.mk_set, hC]
      _ ≤ #{s : Set (NullMeasurableSpace ℝ volume) // MeasurableSet s} :=
        Cardinal.mk_le_of_injective hencode
  have hupper :
      #{s : Set (NullMeasurableSpace ℝ volume) // MeasurableSet s} ≤ 𝔠 :=
    source_countablyGenerated_measurableSets_cardinal_le_continuum
      (NullMeasurableSpace ℝ volume)
  exact (not_le_of_gt (Cardinal.cantor 𝔠)) (hlower.trans hupper)

private theorem source_cantorSet_subset_unitInterval :
    cantorSet ⊆ Set.Icc (0 : ℝ) 1 := by
  intro x hx
  have hx0 : x ∈ preCantorSet 0 := Set.iInter_subset _ 0 hx
  rw [preCantorSet_zero] at hx0
  exact hx0

/-- The trace on `[0,1]` of the completed real Lebesgue sigma algebra. -/
private def source_intervalEmbedding (x : Set.Icc (0 : ℝ) 1) :
    NullMeasurableSpace ℝ volume := x.1

noncomputable def source_unitIntervalLebesgueCompletion : MeasurableSpace (Set.Icc (0 : ℝ) 1) :=
  MeasurableSpace.comap source_intervalEmbedding
    (inferInstance : MeasurableSpace (NullMeasurableSpace ℝ volume))

/-- The source Lebesgue completion on `[0,1]` is not countably generated. -/
theorem source_unitIntervalLebesgueCompletion_not_countablyGenerated :
    ¬ @MeasurableSpace.CountablyGenerated (Set.Icc (0 : ℝ) 1)
      source_unitIntervalLebesgueCompletion := by
  let I : Type := Set.Icc (0 : ℝ) 1
  letI : MeasurableSpace I := source_unitIntervalLebesgueCompletion
  intro hgen
  letI : MeasurableSpace.CountablyGenerated I := hgen
  let C : Type := {x : I // (x : ℝ) ∈ cantorSet}
  let Cℝ : Type := {x : ℝ // x ∈ cantorSet}
  have hEquiv : C ≃ Cℝ :=
    { toFun := fun x => ⟨(x : I), x.property⟩
      invFun := fun x => ⟨⟨(x : ℝ), source_cantorSet_subset_unitInterval x.property⟩,
        x.property⟩
      left_inv := by intro x; cases x; rfl
      right_inv := by intro x; cases x; rfl }
  have hC : #C = 𝔠 := by
    calc
      #C = #Cℝ := Cardinal.mk_congr hEquiv
      _ = #(ℕ → Bool) := Cardinal.mk_congr cantorSetHomeomorphNatToBool.toEquiv
      _ = 𝔠 := by simp [Cardinal.mk_pi]
  let encode : Set C → {s : Set I // MeasurableSet s} := fun s =>
    ⟨Subtype.val '' s, by
      change @MeasurableSet I
        (MeasurableSpace.comap source_intervalEmbedding
          (inferInstance : MeasurableSpace (NullMeasurableSpace ℝ volume))) _
      rw [MeasurableSpace.measurableSet_comap]
      refine ⟨source_intervalEmbedding '' (Subtype.val '' s), ?_, ?_⟩
      · apply NullMeasurableSet.of_null
        apply measure_mono_null ?_ source_cantorSet_volume_eq_zero
        rintro x ⟨y, hy, rfl⟩
        rcases hy with ⟨z, hz, rfl⟩
        exact z.property
      · ext x
        constructor
        · rintro ⟨a, ha, hax⟩
          rcases ha with ⟨z, hz, hza⟩
          have hval : (a : I) = x := by
            apply Subtype.ext
            exact congrArg (fun z : NullMeasurableSpace ℝ volume => (z : ℝ)) hax
          refine ⟨z, hz, ?_⟩
          rw [hza, hval]
        · rintro ⟨z, hz, hzx⟩
          refine ⟨Subtype.val z, ⟨z, hz, rfl⟩, ?_⟩
          exact congrArg source_intervalEmbedding hzx⟩
  have hencode : Function.Injective encode := by
    intro s t h
    have himg : Subtype.val '' s = Subtype.val '' t := congrArg Subtype.val h
    exact (Set.image_injective.mpr Subtype.val_injective) himg
  have hlower : 2 ^ 𝔠 ≤ #{s : Set I // MeasurableSet s} := by
    calc
      2 ^ 𝔠 = #(Set C) := by rw [Cardinal.mk_set, hC]
      _ ≤ #{s : Set I // MeasurableSet s} := Cardinal.mk_le_of_injective hencode
  have hupper : #{s : Set I // MeasurableSet s} ≤ 𝔠 :=
    source_countablyGenerated_measurableSets_cardinal_le_continuum I
  exact (not_le_of_gt (Cardinal.cantor 𝔠)) (hlower.trans hupper)


/-- The full power-set σ-algebra on `[0,1]` is not countably generated.
Its measurable-set cardinality is at least the power set of the Cantor set,
which has cardinality strictly larger than the continuum. -/
theorem source_unitIntervalPowerSet_not_countablyGenerated :
    ¬ @MeasurableSpace.CountablyGenerated (Set.Icc (0 : ℝ) 1) ⊤ := by
  let I : Type := Set.Icc (0 : ℝ) 1
  letI : MeasurableSpace I := ⊤
  intro hgen
  letI : MeasurableSpace.CountablyGenerated I := hgen
  let C : Type := {x : I // (x : ℝ) ∈ cantorSet}
  let Cℝ : Type := {x : ℝ // x ∈ cantorSet}
  have hEquiv : C ≃ Cℝ :=
    { toFun := fun x => ⟨(x : I), x.property⟩
      invFun := fun x => ⟨⟨(x : ℝ), source_cantorSet_subset_unitInterval x.property⟩,
        x.property⟩
      left_inv := by intro x; cases x; rfl
      right_inv := by intro x; cases x; rfl }
  have hC : #C = 𝔠 := by
    calc
      #C = #Cℝ := Cardinal.mk_congr hEquiv
      _ = #(ℕ → Bool) := Cardinal.mk_congr cantorSetHomeomorphNatToBool.toEquiv
      _ = 𝔠 := by simp [Cardinal.mk_pi]
  let encodeLower : Set C → Set I := fun s => Subtype.val '' s
  have hencodeLower : Function.Injective encodeLower := by
    intro s t h
    exact Set.image_injective.mpr Subtype.val_injective h
  have hlower : 2 ^ 𝔠 ≤ #(Set I) := by
    calc
      2 ^ 𝔠 = #(Set C) := by rw [Cardinal.mk_set, hC]
      _ ≤ #(Set I) := Cardinal.mk_le_of_injective hencodeLower
  let encodeUpper : Set I → {s : Set I // MeasurableSet s} := fun s =>
    ⟨s, by simp⟩
  have hencodeUpper : Function.Injective encodeUpper := by
    intro s t h
    exact congrArg Subtype.val h
  have hupper : #(Set I) ≤ 𝔠 := by
    calc
      #(Set I) ≤ #{s : Set I // MeasurableSet s} :=
        Cardinal.mk_le_of_injective hencodeUpper
      _ ≤ 𝔠 :=
        source_countablyGenerated_measurableSets_cardinal_le_continuum I
  exact (not_le_of_gt (Cardinal.cantor 𝔠)) (hlower.trans hupper)

end ProSto.Conditioning
