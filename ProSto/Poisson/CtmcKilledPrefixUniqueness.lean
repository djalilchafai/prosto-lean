import ProSto.Poisson.CtmcActualGeneratorPrefixLaw
import Mathlib.MeasureTheory.Constructions.Projective

/-! An elementary uniqueness argument for a jump sequence with a cemetery
mark: its finite live-prefix subprobability laws determine its whole law.
This is proved here, not supplied as a target path-law premise. -/
open MeasureTheory ProbabilityTheory Set Classical
open scoped ENNReal
set_option autoImplicit false
noncomputable section
namespace ProSto.Poisson

theorem sourceCtmc_measure_split_last {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
    (P : Measure Ω) [IsFiniteMeasure P] (F G : Ω → M) (hF : Measurable F) (hG : Measurable G)
    (A : Set Ω) (hA : MeasurableSet A) (he : ∀ ω,ω ∉ A → F ω = G ω)
    (D : Set M) (hD : MeasurableSet D) :
    (P.map F) D = ((P.restrict A).map F) D + ((P.map G) D - ((P.restrict A).map G) D) := by
  rw [Measure.map_apply hF hD,Measure.map_apply hF hD,Measure.map_apply hG hD,Measure.map_apply hG hD,
    Measure.restrict_apply (hD.preimage hF),Measure.restrict_apply (hD.preimage hG)]
  have hdead : F ⁻¹' D \ A = G ⁻¹' D \ A := by
    ext ω
    constructor
    · rintro ⟨hd,ha⟩
      exact ⟨by simpa only [Set.mem_preimage,he ω ha] using hd,ha⟩
    · rintro ⟨hd,ha⟩
      exact ⟨by simpa only [Set.mem_preimage,he ω ha] using hd,ha⟩
  have hdiff : P (G ⁻¹' D \ A) = P (G ⁻¹' D) - P (G ⁻¹' D ∩ A) := by
    have hs : G ⁻¹' D \ A = G ⁻¹' D \ (G ⁻¹' D ∩ A) := by ext ω; simp
    rw [hs]
    exact measure_sdiff Set.inter_subset_left ((hD.preimage hG).inter hA).nullMeasurableSet (measure_ne_top _ _)
  calc
    P (F ⁻¹' D) = P (F ⁻¹' D ∩ A) + P (F ⁻¹' D \ A) := (measure_inter_add_sdiff _ hA).symm
    _ = _ := by rw [hdead,hdiff]

variable {M : Type*} [MeasurableSpace M]

def sourceCtmcKilledPrefix (n : ℕ) (z : ℕ → M ⊕ Unit) : Fin (n+1) → M ⊕ Unit :=
  fun j => z j.val

def sourceCtmcKilledAlive (n : ℕ) : Set (ℕ → M ⊕ Unit) :=
  {z | z n ∈ Set.range Sum.inl}

def sourceCtmcKilledPad (n : ℕ) (v : Fin (n+1) → M ⊕ Unit) : Fin (n+2) → M ⊕ Unit :=
  Fin.snoc v (Sum.inr ())

theorem sourceCtmcKilledPrefix_measurable (n : ℕ) : Measurable (sourceCtmcKilledPrefix (M := M) n) :=
  measurable_pi_iff.mpr (fun j => measurable_pi_apply j.val)

theorem sourceCtmcKilledAlive_measurable (n : ℕ) : MeasurableSet (sourceCtmcKilledAlive (M := M) n) :=
  measurableSet_range_inl.preimage (measurable_pi_apply n)

theorem sourceCtmcKilledPad_measurable (n : ℕ) : Measurable (sourceCtmcKilledPad (M := M) n) := by
  apply measurable_pi_iff.mpr
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [sourceCtmcKilledPad]
  · simpa [sourceCtmcKilledPad] using (measurable_pi_apply i : Measurable (fun v : Fin (n+1) → M ⊕ Unit => v i))

def sourceCtmcKilledReplaceLast (n : ℕ) (v : Fin (n+2) → M ⊕ Unit) : Fin (n+2) → M ⊕ Unit :=
  sourceCtmcKilledPad n (fun j => v j.castSucc)

theorem sourceCtmcKilledReplaceLast_measurable (n : ℕ) : Measurable (sourceCtmcKilledReplaceLast (M := M) n) :=
  (sourceCtmcKilledPad_measurable n).comp (measurable_pi_iff.mpr (fun j => measurable_pi_apply j.castSucc))

/-- All live-prefix subprobability measures determine every full prefix,
including prefixes already at the cemetery. -/
theorem sourceCtmc_killed_prefix_law_unique
    (μ ν : Measure (ℕ → M ⊕ Unit)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ z ∂μ,z ∈ sourceCtmcKilledAlive 0) (hν : ∀ᵐ z ∂ν,z ∈ sourceCtmcKilledAlive 0)
    (hlive : ∀ n,(μ.restrict (sourceCtmcKilledAlive n)).map (sourceCtmcKilledPrefix n) =
      (ν.restrict (sourceCtmcKilledAlive n)).map (sourceCtmcKilledPrefix n)) :
    ∀ n, μ.map (sourceCtmcKilledPrefix n) = ν.map (sourceCtmcKilledPrefix n) := by
  intro n
  induction n with
  | zero =>
    have hm := Measure.restrict_eq_self_of_ae_mem hμ
    have hn := Measure.restrict_eq_self_of_ae_mem hν
    simpa only [hm,hn] using hlive 0
  | succ n ih =>
    let F := sourceCtmcKilledPrefix (M := M) (n+1)
    let G := sourceCtmcKilledPad n ∘ sourceCtmcKilledPrefix (M := M) n
    let A := sourceCtmcKilledAlive (M := M) (n+1)
    have hF : Measurable F := sourceCtmcKilledPrefix_measurable (n+1)
    have hG : Measurable G := (sourceCtmcKilledPad_measurable n).comp (sourceCtmcKilledPrefix_measurable n)
    have hA : MeasurableSet A := sourceCtmcKilledAlive_measurable (n+1)
    have he : ∀ z,z ∉ A → F z = G z := by
      intro z hz
      have hlast : z (n+1) = Sum.inr () := by
        cases he : z (n+1) with
        | inl v => exact (hz ⟨v,he.symm⟩).elim
        | inr u => cases u; rfl
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa [F,G,sourceCtmcKilledPrefix,sourceCtmcKilledPad] using hlast
      · simp [F,G,sourceCtmcKilledPrefix,sourceCtmcKilledPad]
    have hGtotal : μ.map G = ν.map G := by
      rw [← Measure.map_map (sourceCtmcKilledPad_measurable n) (sourceCtmcKilledPrefix_measurable n),
        ih,Measure.map_map (sourceCtmcKilledPad_measurable n) (sourceCtmcKilledPrefix_measurable n)]
    have hGalive : (μ.restrict A).map G = (ν.restrict A).map G := by
      have hg : G = sourceCtmcKilledReplaceLast n ∘ F := rfl
      rw [hg,← Measure.map_map (sourceCtmcKilledReplaceLast_measurable n) hF,
        hlive (n+1),Measure.map_map (sourceCtmcKilledReplaceLast_measurable n) hF]
    apply Measure.ext
    intro D hD
    rw [sourceCtmc_measure_split_last μ F G hF hG A hA he D hD,
      sourceCtmc_measure_split_last ν F G hF hG A hA he D hD,
      hlive (n+1),hGtotal,hGalive]

/-- Finite-prefix equality determines the entire countable marked sequence. -/
theorem sourceCtmc_measure_eq_of_prefix {V : Type*} [MeasurableSpace V]
    (μ ν : Measure (ℕ → V)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ n,μ.map (fun z => fun j : Fin (n+1) => z j.val) =
      ν.map (fun z => fun j : Fin (n+1) => z j.val)) : μ = ν := by
  apply IsProjectiveLimit.unique (P := fun I : Finset ℕ => μ.map I.restrict) (fun _ => rfl)
  intro I
  let n := I.sup id
  let f : (Fin (n+1) → V) → (I → V) :=
    fun v i => v ⟨i.val,Nat.lt_succ_of_le (Finset.le_sup (f := id) i.prop)⟩
  have hf : Measurable f := measurable_pi_iff.mpr (fun _ => measurable_pi_apply _)
  have hp : Measurable (fun z : ℕ → V => fun j : Fin (n+1) => z j.val) :=
    measurable_pi_iff.mpr (fun _ => measurable_pi_apply _)
  calc
    ν.map I.restrict = (ν.map (fun z => fun j : Fin (n+1) => z j.val)).map f := by rw [Measure.map_map hf hp]; rfl
    _ = (μ.map (fun z => fun j : Fin (n+1) => z j.val)).map f := by rw [h n]
    _ = μ.map I.restrict := by rw [Measure.map_map hf hp]; rfl

theorem sourceCtmc_killed_whole_law_unique
    (μ ν : Measure (ℕ → M ⊕ Unit)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ z ∂μ,z ∈ sourceCtmcKilledAlive 0) (hν : ∀ᵐ z ∂ν,z ∈ sourceCtmcKilledAlive 0)
    (hlive : ∀ n,(μ.restrict (sourceCtmcKilledAlive n)).map (sourceCtmcKilledPrefix n) =
      (ν.restrict (sourceCtmcKilledAlive n)).map (sourceCtmcKilledPrefix n)) : μ = ν :=
  sourceCtmc_measure_eq_of_prefix μ ν (sourceCtmc_killed_prefix_law_unique μ ν hμ hν hlive)

end ProSto.Poisson
