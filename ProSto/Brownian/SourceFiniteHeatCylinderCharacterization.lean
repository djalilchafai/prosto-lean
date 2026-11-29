import ProSto.Brownian.EnglishPathLawAndFourierPastTest
import ProSto.Brownian.WienerSourceSpecification
import ProSto.Brownian.WienerSourcePathRepresentative
import ProSto.Brownian.EnglishBrownianNaturalZeroStartCompanion

/-! The finite-product heat-kernel criterion for an original continuous
Euclidean process started at any deterministic x. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}

private theorem heat_cylinders_zero_iff (hm : ∀ t, Measurable (B t))
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω)) (hz : ∀ᵐ ω ∂P,B 0 ω=0) :
    IsEnglishSourceBrownian d P B ↔ ∀ n : ℕ, 0<n → ∀ u : Fin n → ℝ≥0, StrictMono u →
      (∀ i, 0<u i) → ∀ D : Fin n → Set (Fin d → ℝ), (∀ i,MeasurableSet (D i)) →
      P.real {ω | ∀ i, B (u i) ω ∈ D i} = ∫ z in Set.univ.pi D, sourceWienerCylinderPDFReal u z := by
  constructor
  · intro h n _ u hu hp D hD
    exact sourceBrownian_heat_cylinder_probability P _ B (h.natural_filtered_of_zero hz) u hu hp D hD
  · intro rect
    obtain ⟨W,hmW,he⟩ := source_continuous_path_representative P B hm hc
    letI : IsProbabilityMeasure (P.map W) := (Measure.isProbabilityMeasure_map_iff hmW.aemeasurable).mpr inferInstance
    have hW : P.map W=sourceWienerMeasure d := by
      apply sourceWienerMeasure_unique
      intro n hn u hu hp D hD
      have hE : MeasurableSet {w : SourceWienerPath d | ∀ i,w (u i) ∈ D i} :=
        by
          rw [Set.setOf_forall]
          apply MeasurableSet.iInter
          intro i
          exact (hD i).preimage (ContinuousMap.measurable_eval (u i))
      rw [map_measureReal_apply hmW hE]
      refine Eq.trans ?_ (rect n hn u hu hp D hD)
      apply congrArg ENNReal.toReal
      apply measure_congr
      filter_upwards [he] with ω hω
      simp only [Set.mem_preimage,Set.mem_setOf_eq,hω]
    have law : IdentDistrib W (id : SourceWienerPath d → SourceWienerPath d) P (sourceWienerMeasure d) :=
      ⟨hmW.aemeasurable,aemeasurable_id,by simpa using hW⟩
    have hb := (englishBrownian_iff_of_continuous_path_law W id hmW measurable_id law).mpr
      (sourceWiener_canonical_Brownian d).isEnglishSourceBrownian
    refine ⟨hm,hc,fun n u h0 hu => (hb.independent n u h0 hu).congr (fun i => ?_),fun s t hst =>
      (hb.increment_law s t hst).congr ?_⟩
    · filter_upwards [he] with ω hω
      simp only [hω]
    · filter_upwards [he] with ω hω
      simp only [hω]

def sourcePointStartCylinderPDF {n : ℕ} (a : Fin d → ℝ) (u : Fin n → ℝ≥0)
    (z : Fin n → Fin d → ℝ) : ℝ :=
  ∏ i : Fin n, sourceWienerHeatKernel d
    (sourceWienerAugmentedTimes u i.succ-sourceWienerAugmentedTimes u i.castSucc)
    (z i-Fin.cases a z i.castSucc)

theorem sourcePointStartCylinderPDF_translate {n : ℕ} (a : Fin d → ℝ) (u : Fin n → ℝ≥0)
    (z : Fin n → Fin d → ℝ) :
    sourcePointStartCylinderPDF a u (fun i => z i+a)=sourceWienerCylinderPDFReal u z := by
  have hh (j : Fin (n+1)) : Fin.cases a (fun i => z i+a) j=sourceWienerAugmentedPositions z j+a := by
    cases j using Fin.cases <;> simp [sourceWienerAugmentedPositions]
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  rw [hh];change z i+a-(sourceWienerAugmentedPositions z i.castSucc+a)=z i-sourceWienerAugmentedPositions z i.castSucc
  abel

private theorem translated_box_integral {n : ℕ} (a : Fin d → ℝ) (u : Fin n → ℝ≥0)
    (D : Fin n → Set (Fin d → ℝ)) :
    (∫ z in Set.univ.pi (fun i => (· + a) ⁻¹' D i), sourceWienerCylinderPDFReal u z) =
      ∫ z in Set.univ.pi D, sourcePointStartCylinderPDF a u z := by
  let b : Fin n → Fin d → ℝ := fun _ => a
  have mp := measurePreserving_add_right (volume : Measure (Fin n → Fin d → ℝ)) b
  have he := mp.setIntegral_preimage_emb (MeasurableEquiv.addRight b).measurableEmbedding
    (sourcePointStartCylinderPDF a u) (Set.univ.pi D)
  have hset : (· + b) ⁻¹' Set.univ.pi D = Set.univ.pi (fun i => (· + a) ⁻¹' D i) := by ext z;simp [b]
  rw [hset] at he
  have hf (z : Fin n → Fin d → ℝ) : sourcePointStartCylinderPDF a u (z+b)=sourceWienerCylinderPDFReal u z := sourcePointStartCylinderPDF_translate a u z
  simpa only [hf] using he

theorem source_point_start_heat_cylinder_characterization (a : Fin d → ℝ)
    (hm : ∀ t, Measurable (B t)) (hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω))
    (h0 : ∀ᵐ ω ∂P, B 0 ω=a) :
    IsEnglishSourceBrownian d P B ↔ ∀ n : ℕ, 0<n → ∀ u : Fin n → ℝ≥0, StrictMono u →
      (∀ i, 0<u i) → ∀ D : Fin n → Set (Fin d → ℝ), (∀ i,MeasurableSet (D i)) →
      P.real {ω | ∀ i,B (u i) ω∈D i}=∫ z in Set.univ.pi D, sourcePointStartCylinderPDF a u z := by
  let Y := fun t ω => B t ω-a
  have hmY (t) : Measurable (Y t) := (hm t).sub measurable_const
  have hcY := hc.mono fun ω h => h.sub (continuous_const (y:=a))
  have hY0 : ∀ᵐ ω ∂P, Y 0 ω=0 := h0.mono fun ω h => by simp [Y,h]
  have hy := heat_cylinders_zero_iff hmY hcY hY0
  have heB : IsEnglishSourceBrownian d P B ↔ IsEnglishSourceBrownian d P Y :=
    ⟨fun h => by simpa only [Y,sub_eq_add_neg] using h.add_random_start (fun _ => -a) measurable_const,
     fun h => by simpa only [Y,sub_add_cancel] using h.add_random_start (fun _ => a) measurable_const⟩
  rw [heB,hy]
  constructor
  · intro h n hn u hu hp D hD
    have hh := h n hn u hu hp (fun i => (· + a) ⁻¹' D i) (fun i => (hD i).preimage (measurable_id.add_const a))
    simpa only [Y,Set.mem_preimage,sub_add_cancel] using hh.trans (translated_box_integral a u D)
  · intro h n hn u hu hp D hD
    let E := fun i => (· - a) ⁻¹' D i
    have hh := h n hn u hu hp E (fun i => (hD i).preimage (measurable_id.sub_const a))
    have he := hh.trans (translated_box_integral a u E).symm
    have hset (i) : (· + a) ⁻¹' E i = D i := by ext z;simp [E]
    simpa only [hset,E,Y,Set.mem_preimage] using he

theorem french_point_start_heat_cylinder_characterization (a : Fin d → ℝ)
    (hm : ∀ t, Measurable (B t)) (hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω))
    (h0 : ∀ᵐ ω ∂P, B 0 ω=a) :
    IsFrenchSourceBrownian d P B ↔ ∀ n : ℕ, 0<n → ∀ u : Fin n → ℝ≥0, StrictMono u →
      (∀ i, 0<u i) → ∀ D : Fin n → Set (Fin d → ℝ), (∀ i,MeasurableSet (D i)) →
      P.real {ω | ∀ i,B (u i) ω∈D i}=∫ z in Set.univ.pi D, sourcePointStartCylinderPDF a u z :=
  (show IsFrenchSourceBrownian d P B ↔ IsEnglishSourceBrownian d P B from
    ⟨fun h => h.toIsEnglishSourceBrownian,fun h => h.isFrench_of_deterministic_initial a h0⟩).trans
      (source_point_start_heat_cylinder_characterization a hm hc h0)

end ProSto.Brownian
