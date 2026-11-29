import ProSto.Basics.StableLevyRealVectorFourierIntegral
import ProSto.Basics.StableLevyFiniteObservationSchedule
import ProSto.Basics.StableLevyFiniteCumulativeVectors

/-! Finite observation law uniqueness from actual joint increment Fourier
identities and actual zero starts. This technical uniqueness theorem is
applied only after the component Fourier identities have been derived. -/
open MeasureTheory ProbabilityTheory Real Set Filter WithLp
open scoped Topology ENNReal NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevy_increment_law_eq_of_joint_fourier {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ξ) [IsProbabilityMeasure Q]
    (X : ℝ≥0 → Ω → ℝ) (Y : ℝ≥0 → Ξ → ℝ) (hX : ∀ t,Measurable (X t)) (hY : ∀ t,Measurable (Y t))
    {k : ℕ} (u : Fin (k+1) → ℝ≥0)
    (h : ∀ θ : Fin k → ℝ,
      (∫ ω,∏ j : Fin k,Complex.exp ((((X (u j.succ) ω-X (u j.castSucc) ω)*θ j : ℝ) : ℂ)*Complex.I) ∂P) =
      (∫ ξ,∏ j : Fin k,Complex.exp ((((Y (u j.succ) ξ-Y (u j.castSucc) ξ)*θ j : ℝ) : ℂ)*Complex.I) ∂Q)) :
    P.map (fun ω => fun j : Fin k => X (u j.succ) ω-X (u j.castSucc) ω) =
      Q.map (fun ξ => fun j : Fin k => Y (u j.succ) ξ-Y (u j.castSucc) ξ) := by
  let A : Fin k → Ω → ℝ := fun j ω => X (u j.succ) ω-X (u j.castSucc) ω
  let B : Fin k → Ξ → ℝ := fun j ξ => Y (u j.succ) ξ-Y (u j.castSucc) ξ
  have hA (j : Fin k) : Measurable (A j) := (hX _).sub (hX _)
  have hB (j : Fin k) : Measurable (B j) := (hY _).sub (hY _)
  have hAv : Measurable (fun ω => fun j => A j ω) := measurable_pi_iff.mpr hA
  have hBv : Measurable (fun ξ => fun j => B j ξ) := measurable_pi_iff.mpr hB
  have hto := (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)).measurable
  have hfrom := (PiLp.continuous_ofLp 2 (fun _ : Fin k => ℝ)).measurable
  have he : (P.map (fun ω => fun j => A j ω)).map (toLp 2) = (Q.map (fun ξ => fun j => B j ξ)).map (toLp 2) := by
    apply Measure.ext_of_charFun
    funext θ
    rw [Measure.map_map hto hAv,Measure.map_map hto hBv]
    change charFun (P.map (fun ω => toLp 2 (fun j => A j ω))) θ = charFun (Q.map (fun ξ => toLp 2 (fun j => B j ξ))) θ
    rw [stableLevy_real_vector_fourier_integral P A hA θ,stableLevy_real_vector_fourier_integral Q B hB θ]
    exact h (fun j => θ j)
  have hb := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin k)) => ν.map (fun z => z.ofLp)) he
  rw [Measure.map_map hfrom hto,Measure.map_map hfrom hto] at hb
  have hid : (fun z : EuclideanSpace ℝ (Fin k) => z.ofLp) ∘ (toLp 2) = id := by funext z;rfl
  rw [hid,Measure.map_id,Measure.map_id] at hb
  exact hb

theorem stableLevy_ordered_value_law_eq_of_increment_law {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ξ) [IsProbabilityMeasure Q]
    (X : ℝ≥0 → Ω → ℝ) (Y : ℝ≥0 → Ξ → ℝ) (hX : ∀ t,Measurable (X t)) (hY : ∀ t,Measurable (Y t))
    (hX0 : ∀ ω,X 0 ω = 0) (hY0 : ∀ ξ,Y 0 ξ = 0)
    {k : ℕ} (u : Fin (k+1) → ℝ≥0) (hu0 : u 0 = 0)
    (h : P.map (fun ω => fun j : Fin k => X (u j.succ) ω-X (u j.castSucc) ω) =
      Q.map (fun ξ => fun j : Fin k => Y (u j.succ) ξ-Y (u j.castSucc) ξ)) :
    P.map (fun ω => fun j : Fin (k+1) => X (u j) ω) = Q.map (fun ξ => fun j : Fin (k+1) => Y (u j) ξ) := by
  have hAv : Measurable (fun ω => fun j : Fin k => X (u j.succ) ω-X (u j.castSucc) ω) :=
    measurable_pi_iff.mpr (fun j => (hX _).sub (hX _))
  have hBv : Measurable (fun ξ => fun j : Fin k => Y (u j.succ) ξ-Y (u j.castSucc) ξ) :=
    measurable_pi_iff.mpr (fun j => (hY _).sub (hY _))
  have he := congrArg (fun ν : Measure (Fin k → ℝ) => ν.map stableLevyCumulativeVector) h
  rw [Measure.map_map (stableLevyCumulativeVector_continuous k).measurable hAv,
    Measure.map_map (stableLevyCumulativeVector_continuous k).measurable hBv] at he
  have hx : stableLevyCumulativeVector ∘ (fun ω => fun j : Fin k => X (u j.succ) ω-X (u j.castSucc) ω) =
      fun ω => fun j : Fin (k+1) => X (u j) ω := by
    funext ω j
    change stableLevyCumulativeVector (fun i => X (u i.succ) ω-X (u i.castSucc) ω) j = _
    rw [stableLevyCumulativeVector_telescope (fun j => X (u j) ω) j,hu0,hX0,sub_zero]
  have hy : stableLevyCumulativeVector ∘ (fun ξ => fun j : Fin k => Y (u j.succ) ξ-Y (u j.castSucc) ξ) =
      fun ξ => fun j : Fin (k+1) => Y (u j) ξ := by
    funext ξ j
    change stableLevyCumulativeVector (fun i => Y (u i.succ) ξ-Y (u i.castSucc) ξ) j = _
    rw [stableLevyCumulativeVector_telescope (fun j => Y (u j) ξ) j,hu0,hY0,sub_zero]
  rwa [hx,hy] at he

theorem stableLevy_finite_observation_law_eq_of_joint_fourier {Ω Ξ ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] [DecidableEq ι]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ξ) [IsProbabilityMeasure Q]
    (X : ℝ≥0 → Ω → ℝ) (Y : ℝ≥0 → Ξ → ℝ) (hX : ∀ t,Measurable (X t)) (hY : ∀ t,Measurable (Y t))
    (hX0 : ∀ ω,X 0 ω = 0) (hY0 : ∀ ξ,Y 0 ξ = 0)
    (h : ∀ k : ℕ,∀ u : Fin (k+1) → ℝ≥0,Monotone u → ∀ θ : Fin k → ℝ,
      (∫ ω,∏ j : Fin k,Complex.exp ((((X (u j.succ) ω-X (u j.castSucc) ω)*θ j : ℝ) : ℂ)*Complex.I) ∂P) =
      (∫ ξ,∏ j : Fin k,Complex.exp ((((Y (u j.succ) ξ-Y (u j.castSucc) ξ)*θ j : ℝ) : ℂ)*Complex.I) ∂Q))
    (v : ι → ℝ≥0) (I : Finset ι) :
    P.map (fun ω => fun j : I => X (v j.val) ω) = Q.map (fun ξ => fun j : I => Y (v j.val) ξ) := by
  let k := stableLevyObservationCount I v
  let u := stableLevyObservationSchedule I v
  have hu := stableLevyObservationSchedule_mono I v
  have hInc := stableLevy_increment_law_eq_of_joint_fourier P Q X Y hX hY u (h k u hu)
  have hValues := stableLevy_ordered_value_law_eq_of_increment_law P Q X Y hX hY hX0 hY0 u (stableLevyObservationSchedule_zero I v) hInc
  let q := fun x : Fin (k+1) → ℝ => fun j : I => x (stableLevyObservationPosition I v j)
  have hq : Measurable q := by fun_prop
  have he := congrArg (fun ν : Measure (Fin (k+1) → ℝ) => ν.map q) hValues
  rw [Measure.map_map hq (measurable_pi_iff.mpr (fun j => hX _)),
    Measure.map_map hq (measurable_pi_iff.mpr (fun j => hY _))] at he
  have hx : q ∘ (fun ω => fun j : Fin (k+1) => X (u j) ω) = fun ω => fun j : I => X (v j.val) ω := by
    funext ω j
    change X (stableLevyObservationSchedule I v (stableLevyObservationPosition I v j)) ω = _
    rw [stableLevyObservationPosition_time]
  have hy : q ∘ (fun ξ => fun j : Fin (k+1) => Y (u j) ξ) = fun ξ => fun j : I => Y (v j.val) ξ := by
    funext ξ j
    change Y (stableLevyObservationSchedule I v (stableLevyObservationPosition I v j)) ξ = _
    rw [stableLevyObservationPosition_time]
  rwa [hx,hy] at he

end ProSto.Basics
