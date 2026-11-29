import ProSto.Poisson.CtmcActualIndependentArrayShift
import ProSto.Poisson.CtmcActualJumpTimesSourcePartOne

/-! The actual chain observed at U_n and the actual global-offset waiting
row have a product law under the original finite-endpoint conditioning.
Both factors are derived, by strong Markov and the index-partition identity. -/
open MeasureTheory ProbabilityTheory Set Classical
open scoped ENNReal
set_option autoImplicit false
noncomputable section
namespace ProSto.Poisson
open ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

theorem sourceCtmcEmbeddedIndex_path_measurable (n : ℕ) :
    Measurable (fun z : ℕ → E => sourceCtmcEmbeddedIndex z n) := by
  apply measurable_of_Iic
  intro b
  cases b with
  | top => simp
  | coe m =>
    convert measurableSet_le measurable_const (sourceCtmcChangeCount_measurable (E := E) m) using 1
    ext z
    exact sourceCtmcEmbeddedIndex_le_iff z n m

def sourceCtmcEmbeddedEndpointSet (n : ℕ) (x : E) : Set (ℕ → E) :=
  ⋃ u : ℕ, {z | sourceCtmcEmbeddedIndex z n = (u : WithTop ℕ) ∧ z u = x}

theorem sourceCtmcEmbeddedEndpointSet_measurable (n : ℕ) (x : E) :
    MeasurableSet (sourceCtmcEmbeddedEndpointSet n x) := by
  apply MeasurableSet.iUnion
  intro u
  exact ((measurableSet_singleton (u : WithTop ℕ)).preimage (sourceCtmcEmbeddedIndex_path_measurable n)).inter
    ((measurableSet_singleton x).preimage (measurable_pi_apply u))

def sourceCtmcEmbeddedShift (n : ℕ) (x : E) (z : ℕ → E) : ℕ → E :=
  match sourceCtmcEmbeddedIndex z n with
  | ⊤ => fun _ => x
  | (u : ℕ) => fun i => z (u+i)

theorem sourceCtmcEmbeddedShift_measurable (n : ℕ) (x : E) :
    Measurable (sourceCtmcEmbeddedShift n x) := by
  have he : Measurable (fun p : (ℕ → E) × WithTop ℕ =>
      match p.2 with
      | ⊤ => fun _ : ℕ => x
      | (u : ℕ) => fun i => p.1 (u+i)) := by
    apply measurable_from_prod_countable_left
    intro u
    cases u with
    | top => exact measurable_const
    | coe u => exact measurable_pi_iff.mpr (fun i => measurable_pi_apply (u+i))
  exact he.comp (measurable_id.prodMk (sourceCtmcEmbeddedIndex_path_measurable n))

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Strong Markov at the actual U_n jointly with the original shifted row. -/
theorem sourceCtmc_actual_embedded_restart_law (S : SourceMarkovProcess Ω E)
    (A : E × ℕ → Ω → ℝ) (hA : ∀ q, Measurable (A q)) (rate : E → ℝ)
    (hr : ∀ x, 0 < rate x)
    (hlaw : ∀ q, HasLaw (A q) (expMeasure (rate q.1)) S.measure)
    (hi : iIndepFun A S.measure)
    (hZA : IndepFun S.trajectory (fun ω q => A q ω) S.measure)
    (n : ℕ) (x : E)
    (hpos : S.measure (sourceMarkovEndpointEvent S
      (fun ω => sourceCtmcEmbeddedIndex (S.trajectory ω) n) x) ≠ 0) :
    HasLaw (fun ω => (sourceCtmcEmbeddedShift n x (S.trajectory ω),
      fun i => A (x,(sourceCtmcEmbeddedIndex (S.trajectory ω) n).untopD 0+i) ω))
      (((canonicalSourceLawFrom S.transition S.transition_row_sum x).measure).prod
        (Measure.infinitePi (fun _ : ℕ => expMeasure (rate x))))
      (sourceMarkovConditionedMeasure S
        (fun ω => sourceCtmcEmbeddedIndex (S.trajectory ω) n) x) := by
  letI := S.probability
  letI := isProbabilityMeasure_expMeasure (hr x)
  let T : Ω → WithTop ℕ := fun ω => sourceCtmcEmbeddedIndex (S.trajectory ω) n
  let H := sourceMarkovEndpointEvent S T x
  have hH : H = S.trajectory ⁻¹' sourceCtmcEmbeddedEndpointSet n x := by
    ext ω
    simp [H, sourceMarkovEndpointEvent, generalPathStoppedAtEndpoint,
      generalPathFiniteStoppedEndpoint, sourceCtmcEmbeddedEndpointSet, T]
  have hN := (sourceCtmcEmbeddedIndex_path_measurable (E := E) n).untopD 0
  have hB := sourceCtmc_random_row_shift_measurable S.trajectory S.measurable_trajectory
    (fun z => (sourceCtmcEmbeddedIndex z n).untopD 0) hN A hA x
  have hF := sourceCtmcEmbeddedShift_measurable (E := E) n x
  have hpair : Measurable (fun ω => (sourceCtmcEmbeddedShift n x (S.trajectory ω),
      fun i => A (x,(sourceCtmcEmbeddedIndex (S.trajectory ω) n).untopD 0+i) ω)) :=
    (hF.comp S.measurable_trajectory).prodMk hB
  have hraw := sourceCtmc_random_row_shift_restricted_joint S.measure S.trajectory S.measurable_trajectory
    (fun z => (sourceCtmcEmbeddedIndex z n).untopD 0) hN A hA rate hlaw hi hZA x (hr x)
    (sourceCtmcEmbeddedEndpointSet n x) (sourceCtmcEmbeddedEndpointSet_measurable n x)
    (sourceCtmcEmbeddedShift n x) hF
  rw [← hH] at hraw
  have hshift : sourceCtmcEmbeddedShift n x ∘ S.trajectory = sourceMarkovStoppedShift S T x := by
    funext ω i
    unfold sourceCtmcEmbeddedShift sourceMarkovStoppedShift generalPathRandomTimeShift
    change (match sourceCtmcEmbeddedIndex (S.trajectory ω) n with
      | ⊤ => fun _ => x
      | (u : ℕ) => fun j => S.trajectory ω (u+j)) i = _
    dsimp only [T]
    cases sourceCtmcEmbeddedIndex (S.trajectory ω) n <;> rfl
  have hnorm := sourceMarkovConditionedMeasure_shift_law S T
    (sourceCtmcEmbeddedIndex_isStoppingTime S n) x hpos
  refine ⟨hpair.aemeasurable, ?_⟩
  change Measure.map _ ((S.measure H)⁻¹ • S.measure.restrict H) = _
  rw [Measure.map_smul _ hpair.aemeasurable, hraw]
  rw [← Measure.prod_smul_left]
  rw [← Measure.map_smul _ (hF.comp S.measurable_trajectory).aemeasurable]
  change (Measure.map (sourceCtmcEmbeddedShift n x ∘ S.trajectory)
    (sourceMarkovConditionedMeasure S T x)).prod _ = _
  rw [hshift, hnorm]

end ProSto.Poisson
