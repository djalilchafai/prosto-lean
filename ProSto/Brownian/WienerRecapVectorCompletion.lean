import ProSto.Brownian.WienerRecapVectorIntegral

/-! Definition independence and completed L2 semantics for the vector reading.
All coordinates use the same accepted scalar completion and the same original
Brownian motion. No independent coordinate Brownian motions are introduced. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal InnerProductSpace BigOperators Topology
noncomputable section
namespace ProSto.Brownian
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) {d : ℕ}

def wienerRecapVectorOfCoordinates (f : Fin d → SourceWienerHilbert) :
    ℝ → EuclideanSpace ℝ (Fin d) := fun t => WithLp.toLp 2 (fun i => f i t)

lemma wienerRecapVectorOfCoordinates_memLp (f : Fin d → SourceWienerHilbert) :
    MemLp (wienerRecapVectorOfCoordinates f) 2 sourceWienerTimeMeasure :=
  MemLp.of_eval_piLp (fun i => Lp.memLp (f i))

lemma wienerRecapVectorOfCoordinates_coordinate (f : Fin d → SourceWienerHilbert) (i : Fin d) :
    wienerRecapCoordinate (wienerRecapVectorOfCoordinates_memLp f) i = f i := by
  exact Lp.toLp_coeFn (f i) _

lemma wienerRecapVectorIntegral_congr {g h : ℝ → EuclideanSpace ℝ (Fin d)}
    (hg : MemLp g 2 sourceWienerTimeMeasure) (hh : MemLp h 2 sourceWienerTimeMeasure)
    (he : g =ᵐ[sourceWienerTimeMeasure] h) :
    wienerRecapVectorIntegral P B hB hg = wienerRecapVectorIntegral P B hB hh := by
  have hc (i : Fin d) : wienerRecapCoordinate hg i = wienerRecapCoordinate hh i :=
    MemLp.toLp_congr _ _ (he.fun_comp (fun v => v i))
  funext ω
  apply PiLp.ext
  intro i
  exact congrArg (fun f => sourceWienerVariable P B hB f ω) (hc i)

lemma wienerRecapCoordinate_sub {g h : ℝ → EuclideanSpace ℝ (Fin d)}
    (hg : MemLp g 2 sourceWienerTimeMeasure) (hh : MemLp h 2 sourceWienerTimeMeasure) (i : Fin d) :
    wienerRecapCoordinate (hg.sub hh) i = wienerRecapCoordinate hg i-wienerRecapCoordinate hh i := by
  exact MemLp.toLp_sub (hg.eval_piLp i) (hh.eval_piLp i)

lemma wienerRecapVectorIntegral_sub {g h : ℝ → EuclideanSpace ℝ (Fin d)}
    (hg : MemLp g 2 sourceWienerTimeMeasure) (hh : MemLp h 2 sourceWienerTimeMeasure) :
    wienerRecapVectorIntegral P B hB (hg.sub hh) =ᵐ[P]
      fun ω => wienerRecapVectorIntegral P B hB hg ω-wienerRecapVectorIntegral P B hB hh ω := by
  have he (i : Fin d) :
      sourceWienerVariable P B hB (wienerRecapCoordinate (hg.sub hh) i) =ᵐ[P]
        fun ω => sourceWienerVariable P B hB (wienerRecapCoordinate hg i) ω-
          sourceWienerVariable P B hB (wienerRecapCoordinate hh i) ω := by
    rw [wienerRecapCoordinate_sub]
    change ((sourceWienerIntegral P B hB (_-_): Lp ℝ 2 P): Ω → ℝ) =ᵐ[P] _
    rw [map_sub]
    exact Lp.coeFn_sub _ _
  filter_upwards [ae_all_iff.mpr he] with ω hω
  apply PiLp.ext
  intro i
  exact hω i

lemma wienerRecapVectorIntegral_add {g h : ℝ → EuclideanSpace ℝ (Fin d)}
    (hg : MemLp g 2 sourceWienerTimeMeasure) (hh : MemLp h 2 sourceWienerTimeMeasure) :
    wienerRecapVectorIntegral P B hB (hg.add hh) =ᵐ[P]
      fun ω => wienerRecapVectorIntegral P B hB hg ω+wienerRecapVectorIntegral P B hB hh ω := by
  have he (i : Fin d) :
      sourceWienerVariable P B hB (wienerRecapCoordinate (hg.add hh) i) =ᵐ[P]
        fun ω => sourceWienerVariable P B hB (wienerRecapCoordinate hg i) ω+
          sourceWienerVariable P B hB (wienerRecapCoordinate hh i) ω := by
    have hc : wienerRecapCoordinate (hg.add hh) i =
        wienerRecapCoordinate hg i+wienerRecapCoordinate hh i :=
      MemLp.toLp_add (hg.eval_piLp i) (hh.eval_piLp i)
    rw [hc]
    change ((sourceWienerIntegral P B hB (_+_): Lp ℝ 2 P): Ω → ℝ) =ᵐ[P] _
    rw [map_add]
    exact Lp.coeFn_add _ _
  filter_upwards [ae_all_iff.mpr he] with ω hω
  exact PiLp.ext hω

lemma wienerRecapVectorIntegral_smul {g : ℝ → EuclideanSpace ℝ (Fin d)}
    (hg : MemLp g 2 sourceWienerTimeMeasure) (c : ℝ) :
    wienerRecapVectorIntegral P B hB (hg.const_smul c) =ᵐ[P]
      fun ω => c • wienerRecapVectorIntegral P B hB hg ω := by
  have he (i : Fin d) :
      sourceWienerVariable P B hB (wienerRecapCoordinate (hg.const_smul c) i) =ᵐ[P]
        fun ω => c • sourceWienerVariable P B hB (wienerRecapCoordinate hg i) ω := by
    have hc : wienerRecapCoordinate (hg.const_smul c) i = c • wienerRecapCoordinate hg i := rfl
    rw [hc]
    change ((sourceWienerIntegral P B hB (c • _): Lp ℝ 2 P): Ω → ℝ) =ᵐ[P] _
    rw [map_smul]
    exact Lp.coeFn_smul _ _
  filter_upwards [ae_all_iff.mpr he] with ω hω
  exact PiLp.ext hω

/-- The actual vector integral preserves the L2 squared distance, hence is a
completed integral independently of any chosen step approximation. -/
lemma wienerRecapVectorIntegral_difference_energy {g h : ℝ → EuclideanSpace ℝ (Fin d)}
    (hg : MemLp g 2 sourceWienerTimeMeasure) (hh : MemLp h 2 sourceWienerTimeMeasure) :
    (∫ ω, ‖wienerRecapVectorIntegral P B hB hg ω-wienerRecapVectorIntegral P B hB hh ω‖^2 ∂P) =
      ∫ t, ‖g t-h t‖^2 ∂sourceWienerTimeMeasure := by
  change _ = ∫ t, ‖(g-h) t‖^2 ∂sourceWienerTimeMeasure
  rw [← wienerRecapVectorIntegral_energy P B hB (hg.sub hh)]
  exact integral_congr_ae ((wienerRecapVectorIntegral_sub P B hB hg hh).fun_comp (fun v => ‖v‖^2)).symm

/-- Each coordinate is the L2 limit of actual Brownian step sums, derived
from the input's MemLp premise and scalar dense completion. -/
lemma wienerRecapVectorIntegral_actual_completion {g : ℝ → EuclideanSpace ℝ (Fin d)}
    (hg : MemLp g 2 sourceWienerTimeMeasure) (i : Fin d) :
    ∃ a : ℕ → SourceWienerStepCoefficients,
      Tendsto (fun n => sourceWienerStepIntegrand (a n)) atTop (𝓝 (wienerRecapCoordinate hg i)) ∧
      Tendsto (fun n => sourceWienerStepIntegralRaw P B hB (a n)) atTop
        (𝓝 (sourceWienerIntegral P B hB (wienerRecapCoordinate hg i))) := by
  obtain ⟨a,ha⟩ := sourceWienerStep_approximation_exists (wienerRecapCoordinate hg i)
  exact ⟨a,ha,sourceWienerIntegral_tendsto_of_step_approximation P B hB _ a ha⟩

end ProSto.Brownian
