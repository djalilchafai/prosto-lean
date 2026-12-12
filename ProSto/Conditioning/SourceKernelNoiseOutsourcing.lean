import Mathlib.Probability.Kernel.Representation
import Mathlib.Probability.Independence.Basic
import ProSto.Conditioning.ConditionalLawSourceTheorem

/-! Source occurrence `ch-conditionnement.tex:claim-908-153`, the noise
outsourcing footnote in `ch-conditionnement.tex:908–940`. A Markov kernel with
standard Borel target can be sampled measurably from an independent uniform
coordinate. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval

namespace ProSto.Conditioning

/-- A measurable randomization of a Markov kernel by a uniform variable
reproduces the joint law of the state and the kernel sample. -/
theorem sourceKernel_randomization_jointLaw
    {F E : Type*} [MeasurableSpace F] [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E]
    (ν : Measure F) [IsProbabilityMeasure ν]
    (K : Kernel F E) [IsMarkovKernel K]
    (ψ : F × I → E) (hψ : Measurable ψ)
    (hRep : ∀ y, volume.map (fun u => ψ (y, u)) = K y) :
    (ν.prod volume).map (fun p : F × I => (p.1, ψ p)) =
      ν ⊗ₘ K := by
  let T : F × I → F × E := fun p => (p.1, ψ p)
  have hT : Measurable T := measurable_fst.prodMk hψ
  classical
  have hRect : ∀ (B : Set F) (A : Set E), MeasurableSet B → MeasurableSet A →
      ((ν.prod volume).map T) (B ×ˢ A) = (ν ⊗ₘ K) (B ×ˢ A) := by
    intro B A hB hA
    rw [Measure.map_apply hT (hB.prod hA)]
    rw [Measure.prod_apply (by
      exact MeasurableSet.preimage (hB.prod hA) hT)]
    have hSection : ∀ y,
        volume ((fun u : I => (y, ψ (y, u))) ⁻¹' (B ×ˢ A)) =
          if y ∈ B then K y A else 0 := by
      intro y
      by_cases hy : y ∈ B
      · rw [ite_eq_left hy]
        have hpre : (fun u : I => (y, ψ (y, u))) ⁻¹' (B ×ˢ A) =
            (fun u => ψ (y, u)) ⁻¹' A := by
          ext u
          simp [hy]
        rw [hpre]
        calc
          volume ((fun u => ψ (y, u)) ⁻¹' A) =
              (volume.map (fun u => ψ (y, u))) A :=
            (Measure.map_apply (hψ.comp measurable_prodMk_left) hA).symm
          _ = K y A := congrArg (fun m : Measure E => m A) (hRep y)
      · rw [ite_eq_right hy]
        have hpre : (fun u : I => (y, ψ (y, u))) ⁻¹' (B ×ˢ A) = ∅ := by
          ext u
          simp [hy]
        rw [hpre, measure_empty]
    have hIntegrand : ∀ y,
        volume (Prod.mk y ⁻¹' T ⁻¹' (B ×ˢ A)) =
          Set.indicator B (fun y => K y A) y := by
      intro y
      change volume ((fun u : I => (y, ψ (y, u))) ⁻¹' (B ×ˢ A)) = _
      rw [hSection y]
      by_cases hy : y ∈ B <;> simp [hy]
    simp_rw [hIntegrand]
    rw [Measure.compProd_apply_prod hB hA]
    rw [lintegral_indicator hB]

  have hUniv : ((ν.prod volume).map T) Set.univ = (ν ⊗ₘ K) Set.univ := by
    simpa using hRect Set.univ Set.univ MeasurableSet.univ MeasurableSet.univ
  have hBasic : ∀ s ∈ image2 (· ×ˢ ·)
      {B : Set F | MeasurableSet B} {A : Set E | MeasurableSet A},
      ((ν.prod volume).map T) s = (ν ⊗ₘ K) s := by
    intro s hs
    rcases Set.mem_image2.mp hs with ⟨B, hB, A, hA, rfl⟩
    exact hRect B A hB hA
  have : IsFiniteMeasure (ν ⊗ₘ K) := by
    refine ⟨?_⟩
    rw [Measure.compProd_apply_univ]
    simp
  have : IsFiniteMeasure ((ν.prod volume).map T) := by
    refine ⟨?_⟩
    rw [hUniv]
    exact measure_lt_top _ _
  exact MeasureTheory.ext_of_generate_finite (image2 (· ×ˢ ·)
    {B : Set F | MeasurableSet B} {A : Set E | MeasurableSet A})
    generateFrom_prod.symm isPiSystem_prod hBasic hUniv

/-- Noise outsourcing for a measurable pair: after extending the probability
space by an independent uniform coordinate, the pair has the same law as a
measurable function of `(Y,U)` and `Y`. -/
theorem sourceNoiseOutsourcing
    {Ω F E : Type*} [MeasurableSpace Ω] [MeasurableSpace F] [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → E) (Y : Ω → F) (hX : Measurable X) (hY : Measurable Y) :
    ∃ ψ : F × I → E, Measurable ψ ∧
      IndepFun (Prod.fst : F × I → F) (Prod.snd : F × I → I)
        ((P.map Y).prod volume) ∧
      ((P.map Y).prod (MeasureTheory.volume : Measure I)).map
        (Prod.snd : F × I → I) = (MeasureTheory.volume : Measure I) ∧
      P.map (fun ω => (X ω, Y ω)) =
        ((P.map Y).prod volume).map (fun p => (ψ p, p.1)) := by
  obtain ⟨K, hK, hJoint, _, _, _, _⟩ :=
    conditionalLaw_source_theorem P X Y hX hY
  let : IsMarkovKernel K := hK
  obtain ⟨g, hg, hRep⟩ :=
    ProbabilityTheory.Kernel.exists_measurable_map_eq_unitInterval K
  let ψ : F × I → E := fun p => g p.1 p.2
  have hψ : Measurable ψ := hg
  have hSample := sourceKernel_randomization_jointLaw (P.map Y) K ψ hψ hRep
  have hIndependent : IndepFun (Prod.fst : F × I → F) (Prod.snd : F × I → I)
      ((P.map Y).prod volume) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map
      measurable_fst.aemeasurable measurable_snd.aemeasurable]
    simp
  have hUniform : ((P.map Y).prod (MeasureTheory.volume : Measure I)).map
      (Prod.snd : F × I → I) = (MeasureTheory.volume : Measure I) := by simp
  refine ⟨ψ, hψ, hIndependent, hUniform, ?_⟩
  calc
    P.map (fun ω => (X ω, Y ω)) =
        (P.map (fun ω => (Y ω, X ω))).map Prod.swap := by
          rw [Measure.map_map measurable_swap (hY.prodMk hX)]
          rfl
    _ = ((P.map Y) ⊗ₘ K).map Prod.swap := congrArg (fun μ => μ.map Prod.swap) hJoint
    _ = (((P.map Y).prod volume).map (fun p => (p.1, ψ p))).map Prod.swap := by
          rw [hSample]
    _ = ((P.map Y).prod volume).map (fun p => (ψ p, p.1)) := by
          rw [Measure.map_map measurable_swap (measurable_fst.prodMk hψ)]
          rfl

end ProSto.Conditioning
